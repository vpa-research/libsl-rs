mod style;

use std::env::current_dir;
use std::fmt::{self, Display};
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use antlr_rust::token::{CommonToken, Token};
use color_eyre::eyre::{Context, Result};
use eyelvl::classify::{TokenClass, classify, load_file};
use libsl::LibSl;
use libsl::diag::{DiagCtx, PlainDiagCtx};
use libsl::file::FsFileLoader;
use yansi::Paint;

use crate::args::HighlightOutputFormat;

use self::style::{AnsiStyle, HtmlStyle, Style, StyleConfig};

fn format_token_ansi(
    style: &Style<AnsiStyle>,
    class: TokenClass,
    token: &CommonToken<'_>,
) -> impl Display {
    fmt::from_fn(move |f| {
        let s = token.get_text();

        write!(f, "{}", s.paint(style.for_class(class).to_yansi()))
    })
}

fn format_token_html(
    style: &Style<HtmlStyle>,
    class: TokenClass,
    token: &CommonToken<'_>,
) -> impl Display {
    fmt::from_fn(move |f| {
        let s = html_escape::encode_text(token.get_text());
        let style = style.for_class(class);

        if style.class.is_none() && style.style.is_none() {
            write!(f, "{s}")
        } else {
            write!(f, "<span")?;

            if let Some(class) = &style.class {
                write!(
                    f,
                    " class=\"{}\"",
                    html_escape::encode_double_quoted_attribute(class),
                )?;
            }

            if let Some(style) = &style.style {
                write!(
                    f,
                    " style=\"{}\"",
                    html_escape::encode_double_quoted_attribute(style),
                )?;
            }

            write!(f, ">{s}</span>")
        }
    })
}

pub fn highlight(
    path: PathBuf,
    base_dir: Option<PathBuf>,
    format: HighlightOutputFormat,
    style: Option<PathBuf>,
) -> Result<ExitCode> {
    let style = match style {
        Some(path) => fs::read_to_string(&path)
            .wrap_err_with(|| format!("could not read the style config `{}`", path.display()))
            .and_then(|contents| {
                toml::from_str::<StyleConfig>(&contents).wrap_err_with(|| {
                    format!("could not parse the style config `{}`", path.display())
                })
            })?,

        None => Default::default(),
    };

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

    let (canonical_name, source) = match load_file(&mut loader, &mut libsl, &path.to_string_lossy())
    {
        Ok((canonical_name, source)) => (canonical_name, source),

        Err(d) => {
            let mut diag = PlainDiagCtx::new(&libsl);
            diag.emit(*d);

            return Ok(ExitCode::FAILURE);
        }
    };

    if matches!(format, HighlightOutputFormat::Html) {
        print!("<pre>");
    }

    for (token, class) in classify(&loader, &source, &canonical_name) {
        match format {
            HighlightOutputFormat::Ansi => {
                print!("{}", format_token_ansi(&style.ansi, class, &token))
            }

            HighlightOutputFormat::Html => {
                print!("{}", format_token_html(&style.html, class, &token))
            }
        }
    }

    if matches!(format, HighlightOutputFormat::Html) {
        print!("</pre>");
    }

    Ok(ExitCode::SUCCESS)
}
