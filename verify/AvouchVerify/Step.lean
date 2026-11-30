import Avouch.Funs

open Aeneas Aeneas.Std Result ControlFlow

/-!
# Stepping

`pstep` is `step*`, and on through what `step*` leaves: pairs' `let`s,
`let`s of `if`s, and `match`es. From Max's `verify/`.
-/

namespace AvouchVerify

/-- A pair's `let`, which `step*` doesn't take apart. -/
theorem spec_uncurry {α β γ : Type} {k : α → β → Result γ} {x : α × β} {p : γ → Prop}
    (h : ∀ a b, x = (a, b) → WP.spec (k a b) p) : WP.spec (Std.uncurry k x) p := by
  obtain ⟨a, b⟩ := x
  exact h a b rfl

/-- A pair's `let` in a `let`. -/
theorem spec_bind_uncurry {α β γ δ : Type} {f : α → β → Result γ} {x : α × β}
    {k : γ → Result δ} {p : δ → Prop}
    (h : ∀ a b, x = (a, b) → WP.spec (Std.bind (f a b) k) p) :
    WP.spec (Std.bind (Std.uncurry f x) k) p := by
  obtain ⟨a, b⟩ := x
  exact h a b rfl

/-- A `let` of an `if`, which `step*` doesn't take apart either. -/
theorem spec_bind_ite {α β : Type} {c : Prop} [Decidable c] {a b : Result α} {k : α → Result β}
    {p : β → Prop} (ha : c → WP.spec (Std.bind a k) p) (hb : ¬c → WP.spec (Std.bind b k) p) :
    WP.spec (Std.bind (if c then a else b) k) p := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

open Lean Meta Elab Tactic in
/-- `h v rfl` for every `h : ∀ x ∈ some v, P x`, as a new hypothesis: `simp`
can't rewrite `h` itself when a proof that an index is in bounds uses it. -/
elab "opt_facts" : tactic => withMainContext do
  let mut facts : Array Expr := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← whnfR d.type).isForall do continue
    let saved ← saveState
    try
      let stx ← Term.exprToSyntax (mkFVar d.fvarId)
      let pf ← instantiateMVars (← Term.elabTermAndSynthesize (← `($stx _ rfl)) none)
      if pf.hasMVar then saved.restore else facts := facts.push pf
    catch _ => saved.restore
  let mut g ← getMainGoal
  for pf in facts do
    let ty ← instantiateMVars (← inferType pf)
    let (_, g') ← (← g.assert `fact ty pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- What `pstep` leaves: what is known of the options that the specs'
`∀ x ∈ o` are of. -/
macro "leaves" : tactic => `(tactic| all_goals
  subst_vars
  opt_facts
  simp (config := { failIfUnchanged := false }) only [Option.mem_def, Option.some.injEq,
    forall_eq, forall_eq', reduceCtorEq, false_implies, implies_true] at *
  try scalar_tac)

/-- `step*`, and on through pairs' `let`s and `let`s of `if`s. -/
syntax "pstep" : tactic
macro_rules
  | `(tactic| pstep) =>
    `(tactic| (step*; all_goals (try (first
      | (refine spec_uncurry fun _ _ h => ?_; subst h; pstep)
      | (refine spec_bind_uncurry fun _ _ h => ?_; subst h; pstep)
      | (refine spec_bind_ite (fun _ => ?_) (fun _ => ?_) <;> pstep)
      | (split <;> pstep)))))

end AvouchVerify
