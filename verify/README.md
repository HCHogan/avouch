# verify

Proofs about avouch in Lean, on its own code as Aeneas translates it.

- `Avouch/` is the translation. `./extract` writes it; run it after
  changing what it translates and commit what it writes. It needs Nix and
  builds Charon and Aeneas at the revision `lakefile.toml` pins.
- `AvouchVerify/` proves things of `Avouch`:
  - `Marks.lean`: where Messages puts its cache marks,
    `src/messages/marks.rs`. For any breakpoints it returns, and either
    the marks are those the breakpoints ask for and the API takes, or it
    refuses with a reason that holds.
  - `Think.lean`: where a Chat answer's text is, `src/chat/think.rs`.
    However the content is streamed, `Think` gives what the whole of it
    says: past its leading whitespace, a `<think>` block's text up to the
    first `</think>` and the answer after it, or nothing if the first line
    is a heading of reasoning, or else all of it. `Think/Scan.lean` gives
    what `decide` and the scans under it compute, and `Think/Machine.lean`
    what each step of `Think` does, as functions of lists.
  - `Layout.lean`: which message each item's blocks go into,
    `src/messages/layout.rs`. The layout is that of a list model
    (`Layout/Model.lean`), and it is well formed (`Layout/Shape.lean`):
    no message is empty, no two in a row are of one role, and every item
    with blocks is in a message of its role, once and in order. The check
    passes it exactly when each tool call is answered at the start of the
    next message and each result opens its message and answers a call in
    the one before, and a refusal's reason holds (`Layout/Check.lean`).
    More items only add to the layout: the messages but the last stay as
    they were and the last only grows (`Layout/Prefix.lean`).
  - `Step.lean`: tactics the proofs share.

The theorems are properties, not a second implementation to compare with,
so nothing here is kept in step with the Rust by hand but the proofs: a
change that breaks one needs it fixed, or the property is gone.

What is translated is written in the part of Rust that Aeneas takes: loops
over indices with flags rather than `break` or an early `return`, no
closures or iterator adapters, and no derived trait methods, which Aeneas
leaves as axioms.

CI checks both, in `.github/workflows/verify.yml`: that `Avouch/` is what
`./extract` writes, and that `lake build` passes.

`lake build` builds it all. The first build fetches Mathlib, about 7 GB;
`lake exe cache get` downloads it built.
