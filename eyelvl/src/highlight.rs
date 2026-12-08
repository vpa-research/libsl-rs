use std::env::current_dir;
use std::fmt::{self, Display};
use std::ops::{ControlFlow, Range};
use std::path::PathBuf;
use std::process::ExitCode;

use antlr_rust::token::{CommonToken, TOKEN_EOF, Token};
use antlr_rust::{InputStream, TokenSource};
use color_eyre::eyre::{Context, Result};
use interavl::IntervalTree;
use libsl::diag::{DiagCtx, PlainDiagCtx};
use libsl::file::{FileLoader, FsFileLoader};
use libsl::grammar::lexer::LibSLLexer;
use libsl::loc::Loc;
use libsl::sema::{ImportCtx, Sema};
use libsl::visit::{Visitor, Walkable};
use libsl::{AnnotationId, DeclId, ExprId, FileId, LibSl, PredId, StmtId, TyExprId, ast};
use yansi::Paint;

use crate::args::HighlightOutputFormat;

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
struct Spans(IntervalTree<FilePos, Vec<Node>>);

impl Spans {
    fn iter_contains<'a>(
        &'a self,
        span: &'a FileSpan,
    ) -> impl Iterator<Item = (&'a FileSpan, &'a Node)> + 'a {
        self.0
            .iter_contains(span)
            .flat_map(|(span, nodes)| nodes.iter().map(move |node| (span, node)))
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

enum TokenClass {
    Punctuation,
    Bracket,
    Operator,
    Keyword,
    Name,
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
}

fn get_token_class(sema: &Sema<'_>, spans: &Spans, token: &CommonToken<'_>) -> TokenClass {
    use libsl::grammar::lexer;

    let span = token.file_span();

    match token.get_token_type() {
        lexer::L_BRACE
        | lexer::R_BRACE
        | lexer::L_PAREN
        | lexer::R_PAREN
        | lexer::L_BRACKET
        | lexer::R_BRACKET => TokenClass::Bracket,

        lexer::SEMICOLON | lexer::DOT | lexer::COLON | lexer::COMMA | lexer::BACKTICK => {
            TokenClass::Punctuation
        }

        lexer::L_ANGLE | lexer::R_ANGLE => match spans.iter_contains(&span).next() {
            Some((_, &Node::Expr(expr_id)))
                if matches!(sema.libsl.exprs[expr_id].kind, ast::ExprKind::Binary(_)) =>
            {
                // comparison or bit shift
                TokenClass::Operator
            }

            _ => TokenClass::Bracket,
        },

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
            match spans.iter_contains(&span).next() {
                Some((_, Node::Name)) => TokenClass::Name,
                _ => TokenClass::Keyword,
            }
        }

        lexer::AT => TokenClass::At,
        lexer::IntegerLit => TokenClass::IntLit,
        lexer::FloatLit => TokenClass::FloatLit,

        lexer::Identifier => TokenClass::Name,
        lexer::StringLit => TokenClass::StringLit,
        lexer::CharacterLit => TokenClass::CharLit,
        lexer::BlockComment => TokenClass::BlockComment,
        lexer::LineComment => TokenClass::LineComment,
        lexer::Whitespace => TokenClass::Whitespace,
        lexer::BarePath => TokenClass::Path,

        _ => TokenClass::Unknown,
    }
}

fn format_token_ansi(class: TokenClass, token: &CommonToken<'_>) -> impl Display {
    fmt::from_fn(move |f| {
        let s = token.get_text();

        match class {
            TokenClass::Punctuation => write!(f, "{s}"),
            TokenClass::Bracket => write!(f, "{s}"),
            TokenClass::Operator => write!(f, "{}", s.bright_yellow()),
            TokenClass::Keyword => write!(f, "{}", s.bright_magenta().bold()),
            TokenClass::Name => write!(f, "{s}"),
            TokenClass::Path => write!(f, "{s}"),
            TokenClass::StringLit => write!(f, "{}", s.green().bold()),
            TokenClass::CharLit => write!(f, "{}", s.bright_green()),
            TokenClass::IntLit => write!(f, "{}", s.bright_cyan()),
            TokenClass::FloatLit => write!(f, "{}", s.bright_cyan()),
            TokenClass::NullLit => write!(f, "{}", s.magenta()),
            TokenClass::At => write!(f, "{}", s.bright_magenta()),
            TokenClass::Whitespace => write!(f, "{s}"),
            TokenClass::LineComment => write!(f, "{}", s.white()),
            TokenClass::BlockComment => write!(f, "{}", s.white()),
            TokenClass::Unknown => write!(f, "{s}"),
        }
    })
}

fn format_token_html(class: TokenClass, token: &CommonToken<'_>) -> impl Display {
    fn colored(inner: impl Display, color: &str) -> impl Display {
        fmt::from_fn(move |f| {
            write!(f, "<span style=\"color: {color};\">{inner}</span>")
        })
    }

    fn bold(inner: impl Display) -> impl Display {
        fmt::from_fn(move |f| {
            write!(f, "<span style=\"font-weight: bold;\">{inner}</span>")
        })
    }

    fmt::from_fn(move |f| {
        let s = html_escape::encode_text(token.get_text());

        match class {
            TokenClass::Punctuation => write!(f, "{s}"),
            TokenClass::Bracket => write!(f, "{s}"),
            TokenClass::Operator => write!(f, "{}", colored(s, "#809020")),
            TokenClass::Keyword => write!(f, "{}", bold(colored(s, "#b040ff"))),
            TokenClass::Name => write!(f, "{s}"),
            TokenClass::Path => write!(f, "{s}"),
            TokenClass::StringLit => write!(f, "{}", bold(colored(s, "#40af60"))),
            TokenClass::CharLit => write!(f, "{}", colored(s, "#80bfa0")),
            TokenClass::IntLit => write!(f, "{}", colored(s, "#408fa8")),
            TokenClass::FloatLit => write!(f, "{}", colored(s, "#408fa8")),
            TokenClass::NullLit => write!(f, "{}", colored(s, "#a030d0")),
            TokenClass::At => write!(f, "{}", colored(s, "#b040ff")),
            TokenClass::Whitespace => write!(f, "{s}"),
            TokenClass::LineComment => write!(f, "{}", colored(s, "#444")),
            TokenClass::BlockComment => write!(f, "{}", colored(s, "#444")),
            TokenClass::Unknown => write!(f, "{s}"),
        }
    })
}

pub fn highlight(
    path: PathBuf,
    base_dir: Option<PathBuf>,
    format: HighlightOutputFormat,
) -> Result<ExitCode> {
    let base_dir = match base_dir {
        Some(base_dir) => base_dir,

        None => current_dir().wrap_err("could not retrieve the current directory")?,
    };

    let mut libsl = LibSl::new();
    let mut loader = FsFileLoader::new(base_dir.clone()).wrap_err_with(|| {
        format!(
            "could not initialize a file loader with the base directory `{}`",
            base_dir.display(),
        )
    })?;

    let mut import_ctx = ImportCtx::new(&mut libsl, &mut loader);
    let load_result = import_ctx.load(&path.to_string_lossy());
    let mut sema = import_ctx.into_sema();
    let mut diag = PlainDiagCtx::new(sema.libsl);

    let (file_id, canonical_name) = match load_result {
        Ok(file_id) => file_id,

        Err(e) => {
            diag.emit(e.to_diag(&loader, &sema));

            return Ok(ExitCode::FAILURE);
        }
    };

    if sema.analyze(&mut diag).is_err() {
        return Ok(ExitCode::FAILURE);
    }

    let spans = make_span_map(sema.libsl, file_id);
    let contents = loader.get(&canonical_name);
    let mut lexer = LibSLLexer::new(InputStream::new(contents));

    if matches!(format, HighlightOutputFormat::Html) {
        print!("<pre>");
    }

    while let token = lexer.next_token()
        && token.get_token_type() != TOKEN_EOF
    {
        let class = get_token_class(&sema, &spans, &token);
        match format {
            HighlightOutputFormat::Ansi => print!("{}", format_token_ansi(class, &token)),
            HighlightOutputFormat::Html => print!("{}", format_token_html(class, &token)),
        }
    }

    if matches!(format, HighlightOutputFormat::Html) {
        print!("</pre>");
    }

    Ok(ExitCode::SUCCESS)
}
