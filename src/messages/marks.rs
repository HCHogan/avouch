//! Where a request's breakpoints put Messages' cache marks, worked out over
//! positions alone. It is written in the part of Rust that Aeneas
//! translates to Lean, so that what it does can be proven there (see
//! `verify/`): loops over indices with flags rather than `break` or an
//! early `return`, no closures or iterator adapters, and no trait methods
//! of `Ttl`'s, which Aeneas leaves as axioms.

use crate::{Breakpoint, Ttl};

/// The most cache marks a Messages request takes.
pub const MAX_MARKS: usize = 4;

/// Where an item's last block went.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum End {
    /// The system prompt's block at this index.
    System(usize),
    /// The block of a message: the message's index, then the block's.
    Message(usize, usize),
}

/// A cache mark: the block it goes on, and whether it is kept for an hour
/// rather than five minutes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Mark {
    pub(super) end: End,
    pub(super) hour: bool,
}

/// Why the breakpoints can't be marked.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Refused {
    /// A breakpoint after this item, which the request hasn't.
    Beyond(usize),
    /// This many blocks to mark, more than [`MAX_MARKS`].
    TooMany(usize),
    /// A mark kept for an hour after one kept for five minutes, which the
    /// API refuses.
    HourAfterShort,
}

fn same(a: End, b: End) -> bool {
    match (a, b) {
        (End::System(x), End::System(y)) => x == y,
        (End::Message(m, i), End::Message(n, j)) => m == n && i == j,
        (End::System(_), End::Message(_, _)) | (End::Message(_, _), End::System(_)) => false,
    }
}

/// Whether `a` comes before `b` in the prompt: the system prompt first,
/// then the messages.
pub(super) fn before(a: End, b: End) -> bool {
    match (a, b) {
        (End::System(x), End::System(y)) => x < y,
        (End::System(_), End::Message(_, _)) => true,
        (End::Message(_, _), End::System(_)) => false,
        (End::Message(m, i), End::Message(n, j)) => m < n || (m == n && i < j),
    }
}

fn is_hour(ttl: Ttl) -> bool {
    match ttl {
        Ttl::Short => false,
        Ttl::Hour => true,
    }
}

/// The marks the breakpoints make, given where each item's last block
/// went: one a block, the longer-lived where two breakpoints meet. A
/// breakpoint after an item with no block marks nothing.
pub(super) fn marks(
    breakpoints: &[Breakpoint],
    ends: &[Option<End>],
) -> Result<Vec<Mark>, Refused> {
    let mut marks: Vec<Mark> = Vec::new();
    let mut beyond = None;
    let mut i = 0;
    while beyond.is_none() && i < breakpoints.len() {
        let after = breakpoints[i].after;
        let hour = is_hour(breakpoints[i].ttl);
        // Copied out first: Aeneas matches only on what isn't borrowed.
        let end = if after < ends.len() {
            ends[after]
        } else {
            None
        };
        if after >= ends.len() {
            beyond = Some(after);
        } else if let Some(end) = end {
            let mut j = 0;
            let mut found = false;
            while !found && j < marks.len() {
                if same(marks[j].end, end) {
                    found = true;
                } else {
                    j += 1;
                }
            }
            if found {
                marks[j].hour = marks[j].hour || hour;
            } else {
                marks.push(Mark { end, hour });
            }
        }
        i += 1;
    }
    if let Some(after) = beyond {
        return Err(Refused::Beyond(after));
    }
    if marks.len() > MAX_MARKS {
        return Err(Refused::TooMany(marks.len()));
    }
    if hour_after_short(&marks) {
        return Err(Refused::HourAfterShort);
    }
    Ok(marks)
}

/// Whether some mark kept for an hour comes after one kept for five
/// minutes.
fn hour_after_short(marks: &[Mark]) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < marks.len() {
        let mut j = 0;
        while !found && j < marks.len() {
            found = !marks[i].hour && marks[j].hour && before(marks[i].end, marks[j].end);
            j += 1;
        }
        i += 1;
    }
    found
}
