use std::cmp::Reverse;
use std::fmt::Display;
use std::iter;
use std::ops::{ControlFlow, Range};

use antlr_rust::token::{CommonToken, TOKEN_EOF, Token};
use antlr_rust::{InputStream, TokenSource};
use interavl::IntervalTree;
use libsl::diag::{Diag, DummyDiagCtx};
use libsl::file::FileLoader;
use libsl::grammar::lexer::LibSLLexer;
use libsl::loc::Loc;
use libsl::sema::{ImportCtx, Sema};
use libsl::visit::{Visitor, Walkable};
use libsl::{AnnotationId, DeclId, ExprId, FileId, LibSl, PredId, StmtId, TyExprId, ast};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct FilePos(usize);

type FileSpan = Range<FilePos>;

#[derive(Debug, Clone)]
#[allow(unused)]
enum Node {
    Header(FileId),
    Decl(DeclId),
    TyExpr(TyExprId),
    Expr(ExprId),
    Stmt(StmtId),
    Pred(PredId),
    Annotation(AnnotationId),
    Name,
}

trait FileSpanned {
    fn file_span(&self) -> FileSpan;
}

impl FileSpanned for Loc {
    fn file_span(&self) -> FileSpan {
        match self {
            Loc::Synthetic => {
                let pos = FilePos(usize::MAX);

                pos..pos
            }

            Loc::Span(span) => {
                let start = FilePos(span.start);
                let end = FilePos(span.start + span.len);

                start..end
            }
        }
    }
}

impl FileSpanned for CommonToken<'_> {
    fn file_span(&self) -> FileSpan {
        let start = FilePos(self.get_start() as usize);
        let end = usize::try_from(self.get_stop())
            .map(FilePos)
            .unwrap_or(start);

        start..end
    }
}

#[derive(Default, Debug, Clone)]
pub(crate) struct Spans(IntervalTree<FilePos, Vec<Node>>);

impl Spans {
    fn iter_contains<'a>(&'a self, span: &'a FileSpan) -> Vec<(&'a FileSpan, &'a Node)> {
        // spawning a vec each call is a bit wasteful, but that's the only way to ensure the correct
        // ordering...
        //
        // FIXME: optimize?
        let mut result = self
            .0
            .iter_contains(span)
            .flat_map(|(span, nodes)| nodes.iter().map(move |node| (span, node)))
            .collect::<Vec<_>>();

        result.sort_by_key(|(span, _)| (span.start, Reverse(span.end)));
        result.reverse();

        result
    }
}

struct SpanVisitor<'ast> {
    libsl: &'ast LibSl,
    spans: Spans,
}

impl<'ast> SpanVisitor<'ast> {
    fn new(libsl: &'ast LibSl) -> Self {
        Self {
            libsl,
            spans: Default::default(),
        }
    }

    fn visit(mut self, file_id: FileId) -> Spans {
        let file = self.libsl.file_by_id(file_id);

        if let Some(header) = &file.header {
            self.visit_header(file_id, header);
        }

        for decl_id in &file.decls {
            if decl_id.walk_self(&mut self, ()).is_break() {
                break;
            }
        }

        self.spans
    }

    fn insert(&mut self, span: FileSpan, node: Node) {
        self.spans.0.entry(span).or_default().push(node);
    }

    fn visit_header(&mut self, file_id: FileId, header: &ast::Header) {
        self.insert(header.loc.file_span(), Node::Header(file_id));
    }
}

impl<'ast> Visitor<'ast> for SpanVisitor<'ast> {
    fn libsl(&self) -> &'ast LibSl {
        self.libsl
    }

    fn visit_decl(&mut self, ctx: (), decl: &'ast ast::Decl) -> ControlFlow<()> {
        self.insert(decl.loc.file_span(), Node::Decl(decl.id));
        decl.walk(self, ctx)
    }

    fn visit_ty_expr(&mut self, ctx: (), ty_expr: &'ast ast::TyExpr) -> ControlFlow<()> {
        self.insert(ty_expr.loc.file_span(), Node::TyExpr(ty_expr.id));
        ty_expr.walk(self, ctx)
    }

    fn visit_expr(&mut self, ctx: (), expr: &'ast ast::Expr) -> ControlFlow<()> {
        self.insert(expr.loc.file_span(), Node::Expr(expr.id));
        expr.walk(self, ctx)
    }

    fn visit_stmt(&mut self, ctx: (), stmt: &'ast ast::Stmt) -> ControlFlow<()> {
        self.insert(stmt.loc.file_span(), Node::Stmt(stmt.id));
        stmt.walk(self, ctx)
    }

    fn visit_pred(&mut self, ctx: (), pred: &'ast ast::Pred) -> ControlFlow<()> {
        self.insert(pred.loc.file_span(), Node::Pred(pred.id));
        pred.walk(self, ctx)
    }

    fn visit_annotation(&mut self, ctx: (), annotation: &'ast ast::Annotation) -> ControlFlow<()> {
        self.insert(annotation.loc.file_span(), Node::Annotation(annotation.id));
        annotation.walk(self, ctx)
    }

    fn visit_name(&mut self, ctx: (), name: &'ast ast::Name) -> ControlFlow<()> {
        self.insert(name.loc.file_span(), Node::Name);
        name.walk(self, ctx)
    }
}

fn make_span_map(libsl: &LibSl, file_id: FileId) -> Spans {
    SpanVisitor::new(libsl).visit(file_id)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameClass {
    Generic,
    Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenClass {
    Punctuation,
    Bracket,
    Operator,
    Keyword,
    Name(NameClass),
    Path,
    StringLit,
    CharLit,
    IntLit,
    FloatLit,
    NullLit,
    At,
    Whitespace,
    LineComment,
    BlockComment,
    Unknown,
    Invalid,
}

pub enum Source<'ast> {
    Found,
    Parsed(FileId, &'ast LibSl),
    Loaded(FileId, Sema<'ast>),
    Analyzed(FileId, Sema<'ast>),
}

impl<'ast> Source<'ast> {
    pub fn root_file_id(&self) -> Option<FileId> {
        match *self {
            Self::Found => None,

            Self::Parsed(file_id, ..) | Self::Loaded(file_id, ..) | Self::Analyzed(file_id, ..) => {
                Some(file_id)
            }
        }
    }

    pub fn libsl(&self) -> Option<&'ast LibSl> {
        match self {
            Self::Found => None,
            Self::Parsed(_, libsl) => Some(libsl),
            Self::Loaded(_, sema) | Self::Analyzed(_, sema) => Some(sema.libsl),
        }
    }

    #[allow(unused)]
    pub fn sema(&self) -> Option<&Sema<'ast>> {
        match self {
            Self::Found | Self::Parsed(..) => None,

            Self::Loaded(_, sema) | Self::Analyzed(_, sema) => Some(sema),
        }
    }
}

pub(crate) fn get_token_class(
    source: &Source<'_>,
    spans: Option<&Spans>,
    token: &CommonToken<'_>,
) -> TokenClass {
    use libsl::grammar::lexer;

    let span = token.file_span();

    let mut class = match token.get_token_type() {
        lexer::L_BRACE
        | lexer::R_BRACE
        | lexer::L_PAREN
        | lexer::R_PAREN
        | lexer::L_BRACKET
        | lexer::R_BRACKET => TokenClass::Bracket,

        lexer::SEMICOLON | lexer::DOT | lexer::COLON | lexer::COMMA | lexer::BACKTICK => {
            TokenClass::Punctuation
        }

        lexer::L_ANGLE | lexer::R_ANGLE => {
            if let Some(libsl) = source.libsl()
                && let Some(spans) = spans
            {
                match spans.iter_contains(&span).first() {
                    Some(&(_, &Node::Expr(expr_id)))
                        if matches!(libsl.exprs[expr_id].kind, ast::ExprKind::Binary(_)) =>
                    {
                        // comparison or bit shift
                        TokenClass::Operator
                    }

                    _ => TokenClass::Bracket,
                }
            } else {
                TokenClass::Operator
            }
        }

        lexer::EQ
        | lexer::EQ_EQ
        | lexer::ARROW
        | lexer::ASTERISK
        | lexer::SLASH
        | lexer::PERCENT
        | lexer::PLUS
        | lexer::MINUS
        | lexer::PLUS_EQ
        | lexer::MINUS_EQ
        | lexer::ASTERISK_EQ
        | lexer::SLASH_EQ
        | lexer::PERCENT_EQ
        | lexer::BANG
        | lexer::BANG_EQ
        | lexer::L_ANGLE_EQ
        | lexer::R_ANGLE_EQ
        | lexer::AMP
        | lexer::AMP_AMP
        | lexer::PIPE
        | lexer::PIPE_PIPE
        | lexer::CARET
        | lexer::TILDE
        | lexer::AMP_EQ
        | lexer::PIPE_EQ
        | lexer::CARET_EQ
        | lexer::R_ANGLE_R_ANGLE_EQ
        | lexer::L_ANGLE_L_ANGLE_EQ
        | lexer::QUOTE
        | lexer::QUESTION => TokenClass::Operator,

        lexer::NULL => TokenClass::NullLit,

        lexer::IMPORT
        | lexer::INCLUDE
        | lexer::LIBSL
        | lexer::LIBRARY
        | lexer::VERSION
        | lexer::LANGUAGE
        | lexer::URL
        | lexer::TYPEALIAS
        | lexer::TYPE
        | lexer::TYPES
        | lexer::ENUM
        | lexer::ANNOTATION
        | lexer::AUTOMATON
        | lexer::CONCEPT
        | lexer::VAR
        | lexer::VAL
        | lexer::INITSTATE
        | lexer::STATE
        | lexer::FINISHSTATE
        | lexer::SHIFT
        | lexer::NEW
        | lexer::FUN
        | lexer::CONSTRUCTOR
        | lexer::DESTRUCTOR
        | lexer::PROC
        | lexer::PRED
        | lexer::ACTION
        | lexer::REQUIRES
        | lexer::ENSURES
        | lexer::ASSIGNS
        | lexer::TRUE
        | lexer::FALSE
        | lexer::DEFINE
        | lexer::IF
        | lexer::ELSE
        | lexer::BY
        | lexer::IS
        | lexer::AS
        | lexer::IN
        | lexer::OUT
        | lexer::WHERE
        | lexer::FOR
        | lexer::EXISTS
        | lexer::HAS
        | lexer::CANCEL => TokenClass::Keyword,

        lexer::STATIC | lexer::IMPLEMENTS | lexer::PURE | lexer::ANY | lexer::SELF => {
            if let Some(spans) = spans {
                match spans.iter_contains(&span).first() {
                    Some((_, Node::Name)) => TokenClass::Name(NameClass::Generic),
                    _ => TokenClass::Keyword,
                }
            } else {
                TokenClass::Keyword
            }
        }

        lexer::AT => TokenClass::At,
        lexer::IntegerLit => TokenClass::IntLit,
        lexer::FloatLit => TokenClass::FloatLit,

        lexer::Identifier => TokenClass::Name(NameClass::Generic),
        lexer::StringLit => TokenClass::StringLit,
        lexer::CharacterLit => TokenClass::CharLit,
        lexer::BlockComment => TokenClass::BlockComment,
        lexer::LineComment => TokenClass::LineComment,
        lexer::Whitespace => TokenClass::Whitespace,
        lexer::BarePath => TokenClass::Path,

        lexer::INVALID => TokenClass::Invalid,

        _ => TokenClass::Unknown,
    };

    'name_class: {
        if let Some(spans) = spans
            && let Some(libsl) = source.libsl()
            && let TokenClass::Name(name_class) = &mut class
        {
            let enclosing = spans.iter_contains(&span);

            let mut enclosing = enclosing.iter();

            if !matches!(enclosing.next(), Some((_, Node::Name))) {
                break 'name_class;
            }

            match enclosing.next() {
                Some(&(_, &Node::TyExpr(ty_expr_id)))
                    if matches!(libsl.ty_exprs[ty_expr_id].kind, ast::TyExprKind::Name(_)) =>
                {
                    *name_class = NameClass::Type;
                }

                _ => {}
            }
        }
    }

    class
}

pub fn load_file<'ast, L: FileLoader>(
    loader: &mut L,
    libsl: &'ast mut LibSl,
    path: &str,
) -> Result<(L::CanonicalName, Source<'ast>), Box<Diag>>
where
    L::Error: Display,
{
    let mut import_ctx = ImportCtx::new(libsl, loader);

    // grab the canonical name in case it has syntax errors.
    let root_canonical_name = import_ctx
        .loader()
        .load(path)
        .ok()
        .map(|file| file.canonical_name);

    let load_result = import_ctx.load(path);

    match load_result {
        Ok((file_id, canonical_name)) => {
            let mut sema = import_ctx.into_sema();

            Ok((
                canonical_name,
                if sema.analyze(&mut DummyDiagCtx).is_ok() {
                    Source::Loaded(file_id, sema)
                } else {
                    Source::Analyzed(file_id, sema)
                },
            ))
        }

        Err(e) => match root_canonical_name {
            None => {
                // could not find the root file, so bail out.
                let sema = import_ctx.into_sema();
                Err(Box::new(e.to_diag(loader, &sema)))
            }

            Some(root_canonical_name) => {
                let Some(file_id) = import_ctx.file_id(&root_canonical_name) else {
                    // the root file exists but could not be parsed.
                    return Ok((root_canonical_name, Source::Found));
                };

                // the root file has been parsed, but an import could not be resolved.
                let source = Source::Parsed(file_id, import_ctx.into_libsl());

                Ok((root_canonical_name, source))
            }
        },
    }
}

pub fn classify<'a, L: FileLoader>(
    loader: &'a L,
    source: &Source<'_>,
    name: &L::CanonicalName,
) -> impl Iterator<Item = (CommonToken<'a>, TokenClass)> {
    let spans = source
        .libsl()
        .zip(source.root_file_id())
        .map(|(libsl, file_id)| make_span_map(libsl, file_id));

    let contents = loader.get(name);

    let mut lexer = LibSLLexer::new(InputStream::new(contents));
    lexer.remove_error_listeners();

    iter::from_fn(move || {
        let token = lexer.next_token();

        (token.get_token_type() != TOKEN_EOF).then(|| {
            let class = get_token_class(source, spans.as_ref(), &token);

            (*token, class)
        })
    })
    .fuse()
}
