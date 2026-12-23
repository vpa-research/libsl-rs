use eyelvl::classify::{NameClass, TokenClass, classify, load_file};
use libsl::LibSl;
use libsl::diag::PlainDiagCtx;
use libsl::file::{CanonicalName, FileLoader, LoadedFile};
use std::fmt::{self, Display};
use wasm_minimal_protocol::{initiate_protocol, wasm_func};

initiate_protocol!();

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct UnitCanonicalName;

impl UnitCanonicalName {
    const NAME: &str = "spec.lsl";
}

impl Display for UnitCanonicalName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", Self::NAME)
    }
}

impl CanonicalName for UnitCanonicalName {}

struct SingleFileLoader<'a> {
    contents: &'a str,
}

impl<'a> FileLoader for SingleFileLoader<'a> {
    type CanonicalName = UnitCanonicalName;

    type Error = &'static str;

    fn load<'s>(
        &'s mut self,
        path: &str,
    ) -> Result<LoadedFile<'s, Self::CanonicalName>, Self::Error> {
        if path == UnitCanonicalName::NAME {
            Ok(LoadedFile {
                canonical_name: UnitCanonicalName,
                contents: self.contents,
            })
        } else {
            Err("file not found")
        }
    }

    fn get<'s>(&'s self, #[allow(unused)] name: &Self::CanonicalName) -> &'s str {
        self.contents
    }
}

#[derive(serde::Serialize)]
struct Token {
    text: String,
    class: &'static str,
}

fn map_token_class(class: TokenClass) -> &'static str {
    match class {
        TokenClass::Punctuation => "punctuation",
        TokenClass::Bracket => "bracket",
        TokenClass::Operator => "operator",
        TokenClass::Keyword => "keyword",
        TokenClass::Name(name_class) => match name_class {
            NameClass::Generic => "name/generic",
            NameClass::Type => "name/type",
        },
        TokenClass::Path => "path",
        TokenClass::StringLit => "string-lit",
        TokenClass::CharLit => "char-lit",
        TokenClass::IntLit => "int-lit",
        TokenClass::FloatLit => "float-lit",
        TokenClass::NullLit => "null-lit",
        TokenClass::At => "at",
        TokenClass::Whitespace => "whitespace",
        TokenClass::LineComment => "line-comment",
        TokenClass::BlockComment => "block-comment",
        TokenClass::Unknown => "unknown",
        TokenClass::Invalid => "invalid",
    }
}

#[wasm_func]
pub fn highlight(input: &[u8]) -> Result<Vec<u8>, String> {
    let contents =
        str::from_utf8(input).map_err(|e| format!("could not parse the input as UTF-8: {e}"))?;

    let mut libsl = LibSl::new();
    let mut loader = SingleFileLoader { contents };

    let source = match load_file(&mut loader, &mut libsl, UnitCanonicalName::NAME) {
        Ok((_, source)) => source,
        Err(d) => return Err(PlainDiagCtx::new(&libsl).display_diag(&d).to_string()),
    };

    let mut lines = vec![vec![]];

    for (token, class) in classify(&loader, &source, &UnitCanonicalName) {
        let class = map_token_class(class);
        let mut token_lines = token.text.split('\n');

        lines.last_mut().unwrap().push(Token {
            text: token_lines.next().unwrap_or_default().to_owned(),
            class,
        });

        for line in token_lines {
            lines.push(vec![Token {
                text: line.to_owned(),
                class,
            }]);
        }
    }

    let mut result = Vec::new();
    ciborium::into_writer(&lines, &mut result).unwrap();

    Ok(result)
}
