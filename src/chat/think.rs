//! Where a Chat answer's visible text is: after a leading `<think>` block,
//! which is the model's reasoning written inline, and nowhere if the answer
//! opens with a heading of reasoning, as Gemini's sometimes does when it
//! skips thinking: `Thinking Process:` and its numbered steps, written as
//! the answer. It reads the content one byte at a time and
//! decides from what it has read so far alone, so it gives the same
//! however the content is streamed; `verify/` proves that, and what it
//! gives.
//!
//! It is written in the part of Rust that Aeneas translates to Lean: loops
//! over indices with flags rather than `break`, no closures or iterator
//! adapters, no `str` methods, byte strings written where they are used,
//! and no derived trait methods, which Aeneas leaves as axioms.

#![expect(
    clippy::manual_range_contains,
    reason = "Aeneas translates `RangeInclusive::contains` to an axiom"
)]

/// Where the content is relative to a leading `<think>` block.
#[derive(Clone, Copy)]
pub(super) enum State {
    /// Only what could still open a block or a heading of reasoning so far,
    /// held back in `buf`.
    Undecided,
    /// In the block, whose text so far is in `buf`.
    Inside,
    /// The answer opened with a heading of reasoning: none of it is given
    /// out.
    Aloud,
    /// After the block, whose text is in `buf`, or there was none.
    Outside,
}

/// What the content held back says.
#[derive(Clone, Copy)]
enum Verdict {
    /// Nothing yet.
    Wait,
    /// It opened a block.
    Think,
    /// It is a heading of reasoning.
    Aloud,
    /// It is the answer.
    Answer,
}

pub(super) struct Think {
    pub(super) state: State,
    pub(super) buf: Vec<u8>,
    /// Whether the content opened with a `<think>` block.
    pub(super) inline: bool,
    /// Whether any of the answer has been given out: the whitespace before
    /// it isn't.
    said: bool,
}

impl Think {
    pub(super) fn new() -> Self {
        Self {
            state: State::Undecided,
            buf: Vec::new(),
            inline: false,
            said: false,
        }
    }

    /// Reads more of the content; what of it is the answer goes to `out`.
    pub(super) fn push(&mut self, delta: &[u8], out: &mut Vec<u8>) {
        let mut i = 0;
        while i < delta.len() {
            self.byte(delta[i], out);
            i += 1;
        }
    }

    /// The end of the content: what is held back is decided as it is.
    pub(super) fn finish(&mut self, out: &mut Vec<u8>) {
        if let State::Undecided = self.state {
            let verdict = decide(&self.buf, true);
            self.verdict(verdict, out);
        }
    }

    fn byte(&mut self, b: u8, out: &mut Vec<u8>) {
        match self.state {
            State::Undecided => {
                self.buf.push(b);
                let verdict = decide(&self.buf, false);
                self.verdict(verdict, out);
            }
            State::Inside => {
                self.buf.push(b);
                let n = self.buf.len();
                if n >= 8 && starts_at(&self.buf, n - 8, b"</think>") {
                    let mut text = Vec::new();
                    text.extend_from_slice(&self.buf[..n - 8]);
                    self.buf = text;
                    self.state = State::Outside;
                }
            }
            State::Aloud => {}
            State::Outside => self.say(b, out),
        }
    }

    fn verdict(&mut self, verdict: Verdict, out: &mut Vec<u8>) {
        match verdict {
            Verdict::Wait => {}
            Verdict::Think => {
                self.buf = Vec::new();
                self.inline = true;
                self.state = State::Inside;
            }
            Verdict::Aloud => {
                self.buf = Vec::new();
                self.state = State::Aloud;
            }
            Verdict::Answer => {
                let mut held = Vec::new();
                held.extend_from_slice(&self.buf);
                self.buf = Vec::new();
                self.state = State::Outside;
                let mut i = 0;
                while i < held.len() {
                    self.say(held[i], out);
                    i += 1;
                }
            }
        }
    }

    /// A byte of the answer, unless it is whitespace before any of it.
    fn say(&mut self, b: u8, out: &mut Vec<u8>) {
        if self.said || !is_space(b) {
            out.push(b);
            self.said = true;
        }
    }
}

/// What the content held back, `held`, says; `ended` when no more of it
/// comes. A block opens with `<think>` after whitespace. A heading of
/// reasoning is the first line, after whitespace and then `*`, `#` and
/// spaces, when it is `thinking process`, `thought process` or `思考过程`,
/// ASCII case aside, then nothing but
/// `*`, `:`, `：`, spaces and `\r`.
fn decide(held: &[u8], ended: bool) -> Verdict {
    let start = skip_space(held, 0);
    if starts_at(held, start, b"<think>") {
        return Verdict::Think;
    }
    if !ended && is_prefix(held, start, b"<think>") {
        return Verdict::Wait;
    }
    let lead = skip_lead(held, start);
    let end = line_end(held, lead);
    let line_done = line_done(ended, end, held.len());
    if heading(held, lead, end) {
        if line_done {
            Verdict::Aloud
        } else {
            Verdict::Wait
        }
    } else if !line_done && heading_start(held, lead, end) {
        Verdict::Wait
    } else {
        Verdict::Answer
    }
}

/// Whether `s[from..to]` is a heading of reasoning and what may follow it.
fn heading(s: &[u8], from: usize, to: usize) -> bool {
    is_heading(s, from, to, b"thinking process")
        || is_heading(s, from, to, b"thought process")
        || is_heading(
            s,
            from,
            to,
            b"\xe6\x80\x9d\xe8\x80\x83\xe8\xbf\x87\xe7\xa8\x8b",
        )
}

/// Whether `s[from..to]` is the start of a heading of reasoning.
fn heading_start(s: &[u8], from: usize, to: usize) -> bool {
    is_heading_start(s, from, to, b"thinking process")
        || is_heading_start(s, from, to, b"thought process")
        || is_heading_start(
            s,
            from,
            to,
            b"\xe6\x80\x9d\xe8\x80\x83\xe8\xbf\x87\xe7\xa8\x8b",
        )
}

/// Whether `s[from..to]` is `name`, ASCII case aside, then only bytes that
/// may end a heading.
fn is_heading(s: &[u8], from: usize, to: usize, name: &[u8]) -> bool {
    if to - from < name.len() || !same_lower(s, from, name, name.len()) {
        return false;
    }
    let mut i = from + name.len();
    let mut trail = true;
    while trail && i < to {
        trail = is_trail(s[i]);
        i += 1;
    }
    trail
}

/// The bytes that may end a heading: `*`, `:`, spaces, `\r` and those of
/// `：`.
fn is_trail(b: u8) -> bool {
    b == b'*' || b == b':' || b == b' ' || b == b'\r' || b == 0xef || b == 0xbc || b == 0x9a
}

/// Whether the first line, which runs to `end`, is all there is of it.
/// Here, as a `bool` computed in a function's body becomes a `Prop` in
/// Aeneas's Lean.
fn line_done(ended: bool, end: usize, len: usize) -> bool {
    ended || end < len
}

/// Whether `s[from..to]` is the start of `name`, ASCII case aside.
fn is_heading_start(s: &[u8], from: usize, to: usize, name: &[u8]) -> bool {
    to - from <= name.len() && same_lower(s, from, name, to - from)
}

/// Whether the `n` bytes of `s` from `from` are the first `n` of `name`,
/// ASCII case aside.
fn same_lower(s: &[u8], from: usize, name: &[u8], n: usize) -> bool {
    let mut i = 0;
    let mut same = true;
    while same && i < n {
        same = lower(s[from + i]) == name[i];
        i += 1;
    }
    same
}

fn lower(b: u8) -> u8 {
    if b'A' <= b && b <= b'Z' { b + 32 } else { b }
}

/// Whether `pat` is in `s` at `at`.
fn starts_at(s: &[u8], at: usize, pat: &[u8]) -> bool {
    if s.len() - at < pat.len() {
        return false;
    }
    let mut i = 0;
    let mut same = true;
    while same && i < pat.len() {
        same = s[at + i] == pat[i];
        i += 1;
    }
    same
}

/// Whether `s[from..]` is the start of `pat`.
fn is_prefix(s: &[u8], from: usize, pat: &[u8]) -> bool {
    let n = s.len() - from;
    if n > pat.len() {
        return false;
    }
    let mut i = 0;
    let mut same = true;
    while same && i < n {
        same = s[from + i] == pat[i];
        i += 1;
    }
    same
}

/// Where the first newline from `from` is, or the end.
fn line_end(s: &[u8], from: usize) -> usize {
    let mut i = from;
    while i < s.len() && s[i] != b'\n' {
        i += 1;
    }
    i
}

/// Past the whitespace from `from`.
fn skip_space(s: &[u8], from: usize) -> usize {
    let mut i = from;
    while i < s.len() && is_space(s[i]) {
        i += 1;
    }
    i
}

/// Past the `*`, `#` and spaces a heading may open with.
fn skip_lead(s: &[u8], from: usize) -> usize {
    let mut i = from;
    while i < s.len() && (s[i] == b'*' || s[i] == b'#' || s[i] == b' ') {
        i += 1;
    }
    i
}

/// ASCII whitespace, as `u8::is_ascii_whitespace` has it.
fn is_space(b: u8) -> bool {
    b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' || b == 0x0c
}
