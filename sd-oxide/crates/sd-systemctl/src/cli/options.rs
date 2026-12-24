// SPDX-License-Identifier: LGPL-2.1-or-later
//! The reusable option parser, a port of upstream's `src/shared/options.c`
//! (`option_parse()` and the helpers that read the positional arguments out
//! of it). It is the engine behind every systemd CLI tool's argument
//! parsing: GNU-getopt-like long and short options, prefix abbreviation with
//! ambiguity detection, `--` handling, and argv permutation so the caller is
//! left with a clean list of positional arguments.
//!
//! This is deliberately free of any systemctl specifics: a caller supplies a
//! table of [`OptDef`] and a program name, and drives the parser with
//! [`OptionParser::next`]. Only the pre-bus surface is modelled (parsing and
//! its error messages); option *semantics* are the caller's job.

use std::ffi::OsString;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

/// One option in a program's table. `tag` is the caller's own identifier for
/// the option, returned when it matches, so the caller can dispatch on it.
#[derive(Clone, Copy, Debug)]
pub struct OptDef {
    /// The short code, or `0` for an option with no short form.
    pub short: u8,
    /// The long name without the leading `--`, or `""` for none.
    pub long: &'static str,
    /// Whether the option takes an argument (upstream: a non-NULL metavar).
    pub takes_arg: bool,
    /// Whether that argument is optional (`OPTION_OPTIONAL_ARG`).
    pub optional_arg: bool,
    /// `OPTION_STOPS_PARSING`: the option acts like `--`.
    pub stops_parsing: bool,
    /// `OPTION_EXPERIMENTAL`: refused unless opted in.
    pub experimental: bool,
    /// The caller's identifier for this option.
    pub tag: u16,
}

impl OptDef {
    const fn arg_required(&self) -> bool {
        self.takes_arg && !self.optional_arg
    }
}

/// How the parser treats tokens after the first positional argument. Mirrors
/// upstream's `OptionParserMode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Permute: parse options wherever they appear (getopt default).
    Normal,
    /// Stop parsing options at the first positional argument (`+` / posixly
    /// correct).
    StopAtFirstNonoption,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Init,
    Running,
    Stopping,
    Done,
    Failed,
}

/// A matched option returned by [`OptionParser::next`].
pub struct Matched {
    /// The matched option's [`OptDef::tag`].
    pub tag: u16,
    /// The matched option itself.
    pub def: OptDef,
    /// The option's argument, if any.
    pub arg: Option<Vec<u8>>,
    /// The option name as it appeared on the command line (`--long` or `-x`),
    /// for the caller's error messages.
    pub optname: Vec<u8>,
}

/// One step of parsing.
pub enum Step {
    /// An option matched.
    Opt(Matched),
    /// Parsing finished; call [`OptionParser::args`] for the positionals.
    Done,
    /// A parse error, with the exact message upstream would log (no trailing
    /// newline). The parser is poisoned after this.
    Err(Vec<u8>),
}

/// The parser state. `argv` includes `argv[0]` (the program slot); parsing
/// starts at index 1, exactly as upstream.
pub struct OptionParser<'a> {
    prog: Vec<u8>,
    options: &'a [OptDef],
    argv: Vec<Vec<u8>>,
    mode: Mode,
    experimental_enabled: bool,
    state: State,
    optind: usize,
    short_option_offset: usize,
    positional_offset: usize,
}

impl<'a> OptionParser<'a> {
    /// A new parser over `argv` (including `argv[0]`), reporting errors under
    /// program name `prog`.
    pub fn new(prog: &[u8], options: &'a [OptDef], argv: Vec<Vec<u8>>, mode: Mode, experimental_enabled: bool) -> Self {
        OptionParser {
            prog: prog.to_vec(),
            options,
            argv,
            mode,
            experimental_enabled,
            state: State::Init,
            optind: 0,
            short_option_offset: 0,
            positional_offset: 0,
        }
    }

    fn argc(&self) -> usize {
        self.argv.len()
    }

    fn at(&self, i: usize) -> &[u8] {
        self.argv.get(i).map(Vec::as_slice).unwrap_or(b"")
    }

    /// Move `argv[source]` before `argv[target]`, shifting those in between.
    // port: src/shared/options.c shift_arg
    fn shift_arg(&mut self, target: usize, source: usize) {
        if target >= source || source >= self.argv.len() {
            return;
        }
        let saved = self.argv.remove(source);
        self.argv.insert(target, saved);
    }

    fn err(&mut self, msg: Vec<u8>) -> Step {
        self.state = State::Failed;
        Step::Err(msg)
    }

    fn unrecognized(&mut self, optname: &[u8]) -> Step {
        let mut m = self.prog.clone();
        m.extend_from_slice(b": unrecognized option '");
        m.extend_from_slice(optname);
        m.extend_from_slice(b"'");
        self.err(m)
    }

    /// `--opt is ambiguous; possibilities: ...` built from the options whose
    /// long name has `optname[2..]` as a prefix, in table order.
    fn ambiguous(&mut self, optname: &[u8]) -> Step {
        let prefix = optname.get(2..).unwrap_or(b"");
        let mut names: Vec<Vec<u8>> = Vec::new();
        for o in self.options {
            if o.long.is_empty() {
                continue;
            }
            if o.long.as_bytes().starts_with(prefix) {
                let mut n = b"--".to_vec();
                n.extend_from_slice(o.long.as_bytes());
                names.push(n);
            }
        }
        let joined = names.join(&b", "[..]);
        let mut m = self.prog.clone();
        m.extend_from_slice(b": option '");
        m.extend_from_slice(optname);
        m.extend_from_slice(b"' is ambiguous; possibilities: ");
        m.extend_from_slice(&joined);
        self.err(m)
    }

    fn simple(&mut self, optname: &[u8], tail: &[u8]) -> Step {
        let mut m = self.prog.clone();
        m.extend_from_slice(b": option '");
        m.extend_from_slice(optname);
        m.extend_from_slice(tail);
        self.err(m)
    }

    /// Advance to the next option, mirroring upstream `option_parse()`.
    // port: src/shared/options.c option_parse partial
    pub fn advance(&mut self) -> Step {
        match self.state {
            State::Init => {
                if self.argc() < 1 {
                    return self.err(b"argv cannot be empty".to_vec());
                }
                self.optind = 1;
                self.positional_offset = 1;
                self.state = State::Running;
            }
            State::Running | State::Stopping => {}
            State::Done => return Step::Done,
            State::Failed => return self.err(b"Option parser failed before, refusing.".to_vec()),
        }

        // The matched option and the raw name/value gathered along the way.
        let mut matched: Option<usize> = None;
        let mut optname: Vec<u8> = Vec::new();
        let mut optval: Option<Vec<u8>> = None;

        if self.short_option_offset == 0 {
            // Skip and permute non-option parameters.
            loop {
                if self.optind == self.argc() {
                    return self.done();
                }
                if self.at(self.optind) == b"--" {
                    self.shift_arg(self.positional_offset, self.optind);
                    self.positional_offset += 1;
                    self.optind += 1;
                    return self.done();
                }
                if self.state == State::Stopping {
                    return self.done();
                }
                let cur = self.at(self.optind);
                if cur.first() == Some(&b'-') && cur.get(1).is_some_and(|&c| c != 0) && cur.len() > 1 {
                    break; // an option parameter
                }
                if self.mode == Mode::StopAtFirstNonoption {
                    return self.done();
                }
                self.optind += 1;
            }

            let cur = self.at(self.optind).to_vec();
            if cur.get(1) == Some(&b'-') {
                // Long option.
                let (name, val): (&[u8], Option<&[u8]>) = match cur.iter().position(|&b| b == b'=') {
                    Some(eq) => (cur.get(..eq).unwrap_or(b""), Some(cur.get(eq + 1..).unwrap_or(b""))),
                    None => (&cur, None),
                };
                optname = name.to_vec();
                optval = val.map(<[u8]>::to_vec);

                // "--" or "--=…": empty name is a prefix of everything; reject.
                if optname.get(2..).unwrap_or(b"").is_empty() {
                    return self.unrecognized(&optname);
                }

                let needle = optname.get(2..).unwrap_or(b"");
                let mut last_partial: Option<usize> = None;
                let mut n_partial = 0usize;
                let mut exact: Option<usize> = None;
                for (i, o) in self.options.iter().enumerate() {
                    if o.long.is_empty() {
                        continue;
                    }
                    let Some(rest) = o.long.as_bytes().strip_prefix(needle) else {
                        continue;
                    };
                    if rest.is_empty() {
                        exact = Some(i);
                        break;
                    }
                    last_partial = Some(i);
                    n_partial += 1;
                }
                matched = if let Some(i) = exact {
                    Some(i)
                } else if n_partial == 0 {
                    return self.unrecognized(&optname);
                } else if n_partial > 1 {
                    return self.ambiguous(&optname);
                } else {
                    last_partial
                };
            } else {
                // A short option: fall through to the short handler.
                self.short_option_offset = 1;
            }
        }

        if self.short_option_offset > 0 {
            let cur = self.at(self.optind).to_vec();
            let optchar = cur.get(self.short_option_offset).copied().unwrap_or(0);
            optname = vec![b'-', optchar];

            let mut found: Option<usize> = None;
            for (i, o) in self.options.iter().enumerate() {
                if o.short == 0 || optchar != o.short {
                    continue;
                }
                let rest = cur.get(self.short_option_offset + 1..).unwrap_or(b"");
                if o.takes_arg && !rest.is_empty() {
                    optval = Some(rest.to_vec());
                    self.short_option_offset = 0;
                } else if rest.is_empty() {
                    self.short_option_offset = 0;
                } else {
                    self.short_option_offset += 1;
                }
                found = Some(i);
                break;
            }
            match found {
                Some(i) => matched = Some(i),
                None => return self.unrecognized(&optname),
            }
        }

        let Some(idx) = matched else {
            // Unreachable in practice; stay safe rather than panic.
            return self.err(b"internal option parser error".to_vec());
        };
        let def = self.options.get(idx).copied().unwrap_or(OptDef {
            short: 0,
            long: "",
            takes_arg: false,
            optional_arg: false,
            stops_parsing: false,
            experimental: false,
            tag: 0,
        });

        if def.experimental && !self.experimental_enabled {
            return self.simple(&optname, b"' is experimental and requires $SYSTEMD_EXPERIMENTAL=1 to be set, refusing");
        }
        if optval.is_some() && !def.takes_arg {
            return self.simple(&optname, b"' doesn't allow an argument");
        }
        let mut separate_optval = false;
        if optval.is_none() && def.arg_required() {
            if self.optind + 1 >= self.argc() {
                return self.simple(&optname, b"' requires an argument");
            }
            optval = Some(self.at(self.optind + 1).to_vec());
            separate_optval = true;
        }

        if self.short_option_offset == 0 {
            self.shift_arg(self.positional_offset, self.optind);
            self.positional_offset += 1;
            self.optind += 1;
            if separate_optval {
                self.shift_arg(self.positional_offset, self.optind);
                self.positional_offset += 1;
                self.optind += 1;
            }
        }

        if def.stops_parsing {
            self.state = State::Stopping;
        }

        Step::Opt(Matched { tag: def.tag, def, arg: optval, optname })
    }

    fn done(&mut self) -> Step {
        self.state = State::Done;
        Step::Done
    }

    /// The positional arguments, valid only once [`Self::advance`] has returned
    /// [`Step::Done`]. A slice of the (permuted) argv from `positional_offset`.
    // port: src/shared/options.c option_parser_get_args tested=systemctl_parse_differential
    pub fn args(&self) -> Vec<OsString> {
        self.argv
            .get(self.positional_offset..)
            .unwrap_or(&[])
            .iter()
            .map(|v| OsString::from_vec(v.clone()))
            .collect()
    }

    /// The number of positional arguments.
    // port: src/shared/options.c option_parser_get_n_args tested=systemctl_parse_differential
    pub fn n_args(&self) -> usize {
        self.argc().saturating_sub(self.positional_offset)
    }
}

/// Convert an owned argv of `OsString` to the byte-vector form the parser
/// uses.
pub fn argv_bytes(argv: &[OsString]) -> Vec<Vec<u8>> {
    argv.iter().map(|a| a.as_bytes().to_vec()).collect()
}
