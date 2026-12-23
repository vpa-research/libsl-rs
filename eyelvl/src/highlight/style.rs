use std::fmt::{self, Display};

use eyelvl::classify::{NameClass, TokenClass};
use serde::{Deserialize, Deserializer};

#[derive(Deserialize, Debug, Clone)]
#[serde(rename_all = "kebab-case")]
#[serde(deny_unknown_fields)]
#[serde(default)]
pub struct NameStyle<T> {
    pub generic: T,
    pub r#type: T,
}

impl<T> NameStyle<T> {
    pub fn for_class(&self, class: NameClass) -> &T {
        match class {
            NameClass::Generic => &self.generic,
            NameClass::Type => &self.r#type,
        }
    }
}

#[derive(Deserialize, Debug, Clone)]
#[serde(rename_all = "kebab-case")]
#[serde(deny_unknown_fields)]
#[serde(default)]
#[serde(bound = "T: Deserialize<'de>, NameStyle<T>: Deserialize<'de>, Style<T>: Default")]
pub struct Style<T> {
    pub punctuation: T,
    pub bracket: T,
    pub operator: T,
    pub keyword: T,
    pub name: NameStyle<T>,
    pub path: T,
    pub string_lit: T,
    pub char_lit: T,
    pub int_lit: T,
    pub float_lit: T,
    pub null_lit: T,
    pub at: T,
    pub whitespace: T,
    pub line_comment: T,
    pub block_comment: T,
    pub unknown: T,
    pub invalid: T,
}

impl<T> Style<T> {
    pub fn for_class(&self, class: TokenClass) -> &T {
        match class {
            TokenClass::Punctuation => &self.punctuation,
            TokenClass::Bracket => &self.bracket,
            TokenClass::Operator => &self.operator,
            TokenClass::Keyword => &self.keyword,
            TokenClass::Name(name_class) => self.name.for_class(name_class),
            TokenClass::Path => &self.path,
            TokenClass::StringLit => &self.string_lit,
            TokenClass::CharLit => &self.char_lit,
            TokenClass::IntLit => &self.int_lit,
            TokenClass::FloatLit => &self.float_lit,
            TokenClass::NullLit => &self.null_lit,
            TokenClass::At => &self.at,
            TokenClass::Whitespace => &self.whitespace,
            TokenClass::LineComment => &self.line_comment,
            TokenClass::BlockComment => &self.block_comment,
            TokenClass::Unknown => &self.unknown,
            TokenClass::Invalid => &self.invalid,
        }
    }
}

#[derive(Default, Debug, Clone, Copy)]
pub struct AnsiColor(yansi::Color);

impl AnsiColor {
    pub fn to_yansi(self) -> yansi::Color {
        self.0
    }
}

impl From<yansi::Color> for AnsiColor {
    fn from(value: yansi::Color) -> Self {
        Self(value)
    }
}

impl<'de> Deserialize<'de> for AnsiColor {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct AnsiColorVisitor;

        impl<'de> serde::de::Visitor<'de> for AnsiColorVisitor {
            type Value = AnsiColor;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                write!(
                    formatter,
                    "a color name, an index in the 256-color palette, or a hex code string",
                )
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                if v >= 0 {
                    self.visit_u64(v as u64)
                } else {
                    Err(E::custom(format_args!(
                        "palette color index must be between 0 and 255: {v}",
                    )))
                }
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                if v < 256 {
                    Ok(AnsiColor(yansi::Color::Fixed(v as u8)))
                } else {
                    Err(E::custom(format_args!(
                        "palette color index must be between 0 and 255: {v}",
                    )))
                }
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                use yansi::Color;

                Ok(AnsiColor(match v {
                    "black" => Color::Black,
                    "red" => Color::Red,
                    "green" => Color::Green,
                    "yellow" => Color::Yellow,
                    "blue" => Color::Blue,
                    "magenta" => Color::Magenta,
                    "cyan" => Color::Cyan,
                    "white" => Color::White,

                    "bright-black" => Color::BrightBlack,
                    "bright-red" => Color::BrightRed,
                    "bright-green" => Color::BrightGreen,
                    "bright-yellow" => Color::BrightYellow,
                    "bright-blue" => Color::BrightBlue,
                    "bright-magenta" => Color::BrightMagenta,
                    "bright-cyan" => Color::BrightCyan,
                    "bright-white" => Color::BrightWhite,

                    _ if let Some(hex) = v.strip_prefix("#")
                        && let Ok(code) = u32::from_str_radix(hex, 16) =>
                    {
                        let (r, g, b) = match hex.len() {
                            3 => (
                                ((code >> 8) * 0x11) as u8,
                                (((code >> 4) & 0xf) * 0x11) as u8,
                                ((code & 0xf) * 0x11) as u8,
                            ),

                            6 => (
                                (code >> 16) as u8,
                                ((code >> 8) & 0xff) as u8,
                                (code & 0xff) as u8,
                            ),

                            _ => {
                                return Err(E::custom(format!(
                                    "hex code must have 3 or 6 hex digits: {v}",
                                )));
                            }
                        };

                        Color::Rgb(r, g, b)
                    }

                    _ => return Err(E::custom(format!("invalid color: {v}"))),
                }))
            }
        }

        deserializer.deserialize_any(AnsiColorVisitor)
    }
}

#[derive(Deserialize, Default, Debug, Clone)]
#[serde(deny_unknown_fields)]
#[serde(default)]
pub struct AnsiStyle {
    fg: Option<AnsiColor>,
    bg: Option<AnsiColor>,
    bold: bool,
    italic: bool,
    underline: bool,
    strike: bool,
}

impl AnsiStyle {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn to_yansi(&self) -> yansi::Style {
        let mut style = yansi::Style::new();

        if let Some(fg) = self.fg {
            style = style.fg(fg.to_yansi());
        }

        if let Some(bg) = self.bg {
            style = style.bg(bg.to_yansi());
        }

        if self.bold {
            style = style.bold();
        }

        if self.italic {
            style = style.italic();
        }

        if self.underline {
            style = style.underline();
        }

        if self.strike {
            style = style.strike();
        }

        style
    }

    #[allow(unused)]
    pub fn with_fg(self, fg: impl Into<AnsiColor>) -> Self {
        Self {
            fg: Some(fg.into()),
            ..self
        }
    }

    #[allow(unused)]
    pub fn with_bg(self, bg: impl Into<AnsiColor>) -> Self {
        Self {
            fg: Some(bg.into()),
            ..self
        }
    }

    #[allow(unused)]
    pub fn with_bold(self) -> Self {
        Self { bold: true, ..self }
    }

    #[allow(unused)]
    pub fn with_italic(self) -> Self {
        Self {
            italic: true,
            ..self
        }
    }

    #[allow(unused)]
    pub fn with_underline(self) -> Self {
        Self {
            underline: true,
            ..self
        }
    }

    #[allow(unused)]
    pub fn with_strike(self) -> Self {
        Self {
            strike: true,
            ..self
        }
    }
}

#[derive(Deserialize, Default, Debug, Clone)]
#[serde(deny_unknown_fields)]
#[serde(default)]
pub struct HtmlStyle {
    pub class: Option<String>,
    pub style: Option<String>,
}

impl HtmlStyle {
    pub fn new() -> Self {
        Self::default()
    }

    #[allow(unused)]
    pub fn with_class(self, class: impl Display) -> Self {
        Self {
            class: Some(class.to_string()),
            ..self
        }
    }

    #[allow(unused)]
    pub fn with_style(self, style: impl Display) -> Self {
        Self {
            style: Some(style.to_string()),
            ..self
        }
    }
}

impl Default for NameStyle<AnsiStyle> {
    fn default() -> Self {
        use yansi::Color;

        Self {
            generic: AnsiStyle::new(),
            r#type: AnsiStyle::new().with_fg(Color::Fixed(39)),
        }
    }
}

impl Default for NameStyle<HtmlStyle> {
    fn default() -> Self {
        Self {
            generic: HtmlStyle::new(),
            r#type: HtmlStyle::new(),
        }
    }
}

impl Default for Style<AnsiStyle> {
    fn default() -> Self {
        use yansi::Color;

        Self {
            punctuation: AnsiStyle::new(),
            bracket: AnsiStyle::new(),
            operator: AnsiStyle::new().with_fg(Color::Fixed(214)),
            keyword: AnsiStyle::new().with_fg(Color::Fixed(212)).with_bold(),
            name: Default::default(),
            path: AnsiStyle::new(),
            string_lit: AnsiStyle::new().with_fg(Color::Fixed(71)).with_bold(),
            char_lit: AnsiStyle::new().with_fg(Color::Fixed(157)),
            int_lit: AnsiStyle::new().with_fg(Color::Fixed(45)),
            float_lit: AnsiStyle::new().with_fg(Color::Fixed(45)),
            null_lit: AnsiStyle::new().with_fg(Color::Fixed(169)),
            at: AnsiStyle::new().with_fg(Color::Fixed(212)),
            whitespace: AnsiStyle::new(),
            line_comment: AnsiStyle::new().with_fg(Color::Fixed(246)).with_italic(),
            block_comment: AnsiStyle::new().with_fg(Color::Fixed(246)).with_italic(),
            unknown: AnsiStyle::new(),
            invalid: AnsiStyle::new()
                .with_fg(Color::Fixed(196))
                .with_bold()
                .with_underline(),
        }
    }
}

impl Default for Style<HtmlStyle> {
    fn default() -> Self {
        Self {
            punctuation: HtmlStyle::new(),
            bracket: HtmlStyle::new(),
            operator: HtmlStyle::new().with_style("color: #efa401;"),
            keyword: HtmlStyle::new().with_style("color: #e355b4; font-weight: bold;"),
            name: Default::default(),
            path: HtmlStyle::new(),
            string_lit: HtmlStyle::new().with_style("color: #5faf5f; font-weight: bold;"),
            char_lit: HtmlStyle::new().with_style("color: #afffaf;"),
            int_lit: HtmlStyle::new().with_style("color: #00b1d2;"),
            float_lit: HtmlStyle::new().with_style("color: #00b1d2;"),
            null_lit: HtmlStyle::new().with_style("color: #d75faf;"),
            at: HtmlStyle::new().with_style("color: #e355b4;"),
            whitespace: HtmlStyle::new(),
            line_comment: HtmlStyle::new().with_style("color: #494949;"),
            block_comment: HtmlStyle::new().with_style("color: #494949;"),
            unknown: HtmlStyle::new(),
            invalid: HtmlStyle::new().with_style("color: #fff; font-weight: bold;"),
        }
    }
}

#[derive(Deserialize, Default, Debug, Clone)]
#[serde(deny_unknown_fields)]
#[serde(default)]
pub struct StyleConfig {
    pub ansi: Style<AnsiStyle>,
    pub html: Style<HtmlStyle>,
}
