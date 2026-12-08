use std::path::PathBuf;

/// A debug tool for libsl-rs.
#[derive(clap::Parser, Debug)]
pub struct Args {
    #[command(subcommand)]
    pub command: Command,
}

/// Output format for highlighting.
#[derive(clap::ValueEnum, Debug, Clone, Copy)]
pub enum HighlightOutputFormat {
    /// Use ANSI escape sequences.
    Ansi,

    /// Write styled HTML.
    Html,
}

#[derive(clap::Subcommand, Debug)]
pub enum Command {
    /// Parse a file and print its ANTLR parse tree.
    ParseTree {
        /// A path to the input LibSL file.
        path: PathBuf,
    },

    /// Split a file into tokens and print them.
    Tokens {
        /// A path to the input LibSL file.
        path: PathBuf,
    },

    /// Parse a file and convert it back to LibSL source text.
    Ouroboros {
        /// A path to the input LibSL file.
        path: PathBuf,

        /// Whether to emit a diff instead of the reformatted output.
        #[arg(short = 'd', long)]
        diff: bool,
    },

    /// Parse a file, dump back to LibSL, parse that, dump again, and compare the two dumps for
    /// equality (thus establishing that the composition of parsing and dumping is idempotent).
    CheckIdempotence {
        /// A path to the input LibSL file.
        path: PathBuf,
    },

    /// Check a file for errors.
    Check {
        /// A path to the input LibSL file.
        path: PathBuf,

        /// The base directory to load imported modules from.
        ///
        /// Defaults to the current directory if not specified.
        #[arg(short = 'B', long)]
        base_dir: Option<PathBuf>,
    },

    /// Regenerate the parser code from the grammar.
    ///
    /// Run this in the repository's root directory after having built the ANTLR jar.
    RegenerateGrammar {
        /// A path to the grammar directory.
        #[arg(short = 'g', long, default_value = "grammar/")]
        grammar: PathBuf,

        /// A path to the output directory.
        #[arg(short = 'o', long, default_value = "src/grammar/generated/")]
        output: PathBuf,

        /// A path to the ANTLR jar.
        #[arg(long, default_value = "tool/antlr4-rust-target/tool/target/antlr4-4.13.2-complete.jar")]
        antlr: PathBuf,
    },

    /// Parse the input and print it out with highlighting.
    ///
    /// The input must be free of errors, whether syntactic and semantic.
    Highlight {
        /// A path to the input LibSL file.
        path: PathBuf,

        /// The base directory to load imported modules from.
        ///
        /// Defaults to the current directory if not specified.
        #[arg(short = 'B', long)]
        base_dir: Option<PathBuf>,

        /// The output format.
        #[arg(short = 'f', long, value_enum, default_value_t = HighlightOutputFormat::Ansi)]
        format: HighlightOutputFormat,

        /// A path to a style config.
        #[arg(short = 's', long)]
        style: Option<PathBuf>,
    },
}

pub fn parse() -> Args {
    clap::Parser::parse()
}
