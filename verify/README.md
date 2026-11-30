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
