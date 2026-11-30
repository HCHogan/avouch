import AvouchVerify.Think.Machine

/-!
# Chat's inline reasoning

What `think.rs` makes of a content, from the whole content alone.
-/

open Aeneas Aeneas.Std Result ControlFlow
open avouch chat.think

namespace AvouchVerify.Think

/-! ## Saying -/

theorem foldl_sayL (l : List U8) (s : St) :
    l.foldl sayL s = if s.said then { s with out := s.out ++ l, said := s.said || l ≠ [] }
      else { s with out := s.out ++ l.dropWhile isSpace, said := (l.dropWhile isSpace ≠ []) } := by
  induction l generalizing s with
  | nil => cases s; simp
  | cons b l ih =>
    simp only [List.foldl_cons, ih]
    unfold sayL
    by_cases hs : s.said
    · simp [hs]
    · by_cases hb : isSpace b
      · simp [hs, hb]
      · simp [hs, hb]

/-! ## Verdicts -/

open Classical in
/-- At the end, the verdict is the content's: a block, a heading of
reasoning, or the answer. -/
theorem verdict_end (x : List U8) :
    verdict x true = if think <+: x.dropWhile isSpace then .Think
      else if Heading (firstLine (x.dropWhile isSpace)) then .Aloud else .Answer := by
  unfold verdict firstLine
  simp

theorem not_heading_nil : ¬Heading [] := by
  rintro ⟨nm, hm, hl, _⟩
  simp [names] at hm
  rcases hm with rfl | rfl | rfl <;> simp at hl

theorem heading_start_nil : HeadingStart [] :=
  ⟨_, List.mem_cons_self .., by simp [StartOf]⟩

theorem getElem!_append_left' {l w : List U8} {k : Nat} (hk : k < l.length) :
    (l ++ w)[k]! = l[k]! := by
  simp [getElem!_def, List.getElem?_append_left hk]

/-- A line that is neither a heading nor the start of one doesn't become a
heading, however it goes on. -/
theorem not_heading_append {z : List U8} (hh : ¬Heading z) (hs : ¬HeadingStart z)
    (w : List U8) : ¬Heading (z ++ w) := by
  rintro ⟨nm, hm, hl, hn, ht⟩
  by_cases hle : nm.length ≤ z.length
  · refine hh ⟨nm, hm, hle, fun k hk => ?_, fun k h1 h2 => ?_⟩
    · rw [← getElem!_append_left' (w := w) (by scalar_tac)]
      exact hn k hk
    · rw [← getElem!_append_left' (w := w) h2]
      exact ht k h1 (by simp; scalar_tac)
  · refine hs ⟨nm, hm, by scalar_tac, fun k hk => ?_⟩
    rw [← getElem!_append_left' (w := w) hk]
    exact hn k (by scalar_tac)

theorem dropWhile_append_of_ne_nil {P : U8 → Bool} {l : List U8} (h : l.dropWhile P ≠ [])
    (e : List U8) : (l ++ e).dropWhile P = l.dropWhile P ++ e := by
  rw [List.dropWhile_append]
  simp [h]

theorem takeWhile_append_of_short {P : U8 → Bool} {l : List U8}
    (h : (l.takeWhile P).length < l.length) (e : List U8) :
    (l ++ e).takeWhile P = l.takeWhile P := by
  rw [List.takeWhile_append]
  simp [Nat.ne_of_lt h]

theorem not_prefix_append {y e : List U8} (h1 : ¬think <+: y) (h2 : ¬y <+: think) :
    ¬think <+: y ++ e := fun h => by
  have hy : y <+: y ++ e := List.prefix_append y e
  by_cases hl : think.length ≤ y.length
  · exact h1 (List.prefix_of_prefix_length_le h hy hl)
  · exact h2 (List.prefix_of_prefix_length_le hy h (by scalar_tac))

theorem takeWhile_append_of_all {P : U8 → Bool} {l : List U8}
    (h : ¬(l.takeWhile P).length < l.length) (e : List U8) :
    (l ++ e).takeWhile P = l.takeWhile P ++ e.takeWhile P := by
  have hl : (l.takeWhile P).length = l.length := by
    have := (List.takeWhile_prefix (p := P) (l := l)).length_le
    scalar_tac
  rw [List.takeWhile_append]
  simp only [hl, ite_true]
  congr 1
  exact ((List.takeWhile_prefix (p := P) (l := l)).eq_of_length hl).symm

open Classical in
/-- A verdict reached before the end is the verdict at the end, however
the content goes on: of a heading of reasoning or of the answer. -/
theorem early (q e : List U8) (v : Verdict) (hv : verdict q false = v)
    (hw : v = .Aloud ∨ v = .Answer) : verdict (q ++ e) true = v := by
  rw [verdict_end]
  unfold verdict at hv
  simp only [Bool.false_eq_true, false_or, true_and] at hv
  have hz0 : ∀ {z : List U8}, ¬z <+: think → z ≠ [] := fun h hz => h (hz ▸ List.nil_prefix)
  split_ifs at hv with h1 h2 h3 h4 h5
  · subst hv; simp at hw
  · subst hv; simp at hw
  · -- a heading of reasoning, on a line of its own
    subst hv
    have hY := dropWhile_append_of_ne_nil (hz0 h2) e
    have hz : (q.dropWhile isSpace).dropWhile isLead ≠ [] := fun hz => by simp [hz] at h4
    rw [hY, ite_eq_right (not_prefix_append h1 h2), firstLine, dropWhile_append_of_ne_nil hz,
      takeWhile_append_of_short h4, ite_eq_left h3]
  · subst hv; simp at hw
  · subst hv; simp at hw
  · -- the answer
    subst hv
    have hY := dropWhile_append_of_ne_nil (hz0 h2) e
    rw [hY, ite_eq_right (not_prefix_append h1 h2), firstLine]
    by_cases h4 : (((q.dropWhile isSpace).dropWhile isLead).takeWhile notNewline).length <
        ((q.dropWhile isSpace).dropWhile isLead).length
    · have hz : (q.dropWhile isSpace).dropWhile isLead ≠ [] := fun hz => by simp [hz] at h4
      rw [dropWhile_append_of_ne_nil hz, takeWhile_append_of_short h4, ite_eq_right h3]
    · have hs : ¬HeadingStart (((q.dropWhile isSpace).dropWhile isLead).takeWhile notNewline) :=
        fun hs => h5 ⟨h4, hs⟩
      have hz : (q.dropWhile isSpace).dropWhile isLead ≠ [] := fun hz => by
        simp [hz] at hs
        exact hs heading_start_nil
      rw [dropWhile_append_of_ne_nil hz, takeWhile_append_of_all h4,
        ite_eq_right (not_heading_append h3 hs _)]

theorem verdict_think (q : List U8) (b : Bool) :
    verdict q b = .Think ↔ think <+: q.dropWhile isSpace := by
  unfold verdict
  simp only []
  split_ifs <;> simp_all

theorem infix_snoc {l e : List U8} {b : U8} (h : l <:+: e ++ [b]) : l <:+: e ∨ l <:+ e ++ [b] := by
  obtain ⟨s, t, h⟩ := h
  rcases List.eq_nil_or_concat t with rfl | ⟨t', c, rfl⟩
  · right; exact ⟨s, by simpa using h⟩
  · left
    refine ⟨s, t', ?_⟩
    have : (s ++ l ++ t') ++ [c] = e ++ [b] := by simpa using h
    exact List.append_inj_left' this (by simp)

/-! ## What has been read -/

/-- The state after the content `x`, from `x` alone. -/
def Inv (x : List U8) (s : St) : Prop :=
  (s = ⟨.Undecided, x, false, false, []⟩ ∧ (x = [] ∨ verdict x false = .Wait)) ∨
  (∃ e, x.dropWhile isSpace = think ++ e ∧ ¬unthink <:+: e ∧ s = ⟨.Inside, e, true, false, []⟩) ∨
  (∃ buf rest, x.dropWhile isSpace = think ++ buf ++ unthink ++ rest ∧ ¬unthink <:+: buf ∧
    s = rest.foldl sayL ⟨.Outside, buf, true, false, []⟩) ∨
  (∃ q e, x = q ++ e ∧ verdict q false = .Aloud ∧ s = ⟨.Aloud, [], false, false, []⟩) ∨
  (∃ q e, x = q ++ e ∧ verdict q false = .Answer ∧
    s = x.foldl sayL ⟨.Outside, [], false, false, []⟩)

def init : St := ⟨.Undecided, [], false, false, []⟩

theorem foldl_sayL_state (l : List U8) (s : St) : (l.foldl sayL s).state = s.state := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    unfold sayL
    split <;> rfl

theorem think_ne_nil {e : List U8} : think ++ e ≠ [] := by simp [think]

theorem inv_step (x : List U8) (s : St) (b : U8) (h : Inv x s) : Inv (x ++ [b]) (stepL s b) := by
  rcases h with ⟨rfl, hx⟩ | ⟨e, hy, hu, rfl⟩ | ⟨buf, rest, hy, hu, rfl⟩ | ⟨q, e, rfl, hq, rfl⟩ |
    ⟨q, e, rfl, hq, rfl⟩
  · -- undecided
    simp only [stepL]
    generalize hv : verdict (x ++ [b]) false = v
    cases v
    · left; simp [applyL, hv]
    · right; left
      refine ⟨[], ?_, by simp [unthink], by simp [applyL]⟩
      have ht := (verdict_think _ _).mp hv
      have hn : ¬think <+: x.dropWhile isSpace := by
        rcases hx with rfl | hx
        · simp [think]
        · intro hp
          have := (verdict_think x false).mpr hp
          rw [hx] at this
          cases this
      by_cases hd : x.dropWhile isSpace = []
      · exfalso
        rw [List.dropWhile_append, ite_eq_left (List.isEmpty_iff.mpr hd)] at ht
        have := ht.length_le
        have := List.dropWhile_suffix (p := isSpace) (l := [b]) |>.length_le
        simp [think] at *
        omega
      · rw [dropWhile_append_of_ne_nil hd] at ht ⊢
        have hl : ¬think.length ≤ (x.dropWhile isSpace).length := fun hl =>
          hn (List.prefix_of_prefix_length_le ht (List.prefix_append _ _) hl)
        simpa using (ht.eq_of_length (by simp at hl ⊢; have := ht.length_le; simp at this; omega)).symm
    · right; right; right; left
      exact ⟨x ++ [b], [], by simp, hv, by simp [applyL]⟩
    · right; right; right; right
      exact ⟨x ++ [b], [], by simp, hv, by simp [applyL]⟩
  · -- inside the block
    right
    have hy' : (x ++ [b]).dropWhile isSpace = think ++ (e ++ [b]) := by
      rw [dropWhile_append_of_ne_nil (by rw [hy]; exact think_ne_nil), hy]
      simp
    simp only [stepL]
    split_ifs with hc
    · right; left
      obtain ⟨h8, hp⟩ := hc
      have hd : (e ++ [b]).drop ((e ++ [b]).length - 8) = unthink :=
        (hp.eq_of_length (by simp [unthink] at h8 ⊢; omega)).symm
      refine ⟨(e ++ [b]).take ((e ++ [b]).length - 8), [], ?_, ?_, by simp⟩
      · rw [hy']
        conv_lhs => rw [← List.take_append_drop ((e ++ [b]).length - 8) (e ++ [b]), hd]
        simp
      · intro hi
        apply hu
        rw [List.take_append_of_le_length (by simp)] at hi
        exact hi.trans (List.take_prefix _ _).isInfix
    · left
      refine ⟨e ++ [b], hy', fun hi => ?_, by simp⟩
      rcases infix_snoc hi with hi | hi
      · exact hu hi
      · apply hc
        have hl := hi.length_le
        refine ⟨by simp [unthink] at hl ⊢; omega, ?_⟩
        rw [List.suffix_iff_eq_drop.mp hi]
        simp [unthink]
  · -- after the block
    right; right; left
    have hst : (rest.foldl sayL ⟨.Outside, buf, true, false, []⟩).state = .Outside := by
      rw [foldl_sayL_state]
    refine ⟨buf, rest ++ [b], ?_, hu, ?_⟩
    · rw [dropWhile_append_of_ne_nil (by rw [hy]; exact think_ne_nil), hy]
      simp
    · simp only [stepL, hst]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  · -- a heading of reasoning
    right; right; right; left
    exact ⟨q, e ++ [b], by simp, hq, by simp [stepL]⟩
  · -- the answer
    right; right; right; right
    have hst : ((q ++ e).foldl sayL ⟨.Outside, [], false, false, []⟩).state = .Outside := by
      rw [foldl_sayL_state]
    refine ⟨q, e ++ [b], by simp, hq, ?_⟩
    simp only [stepL, hst]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.append_assoc]

theorem inv_foldl (x : List U8) : Inv x (x.foldl stepL init) := by
  induction x using List.reverseRecOn with
  | nil => left; exact ⟨rfl, Or.inl rfl⟩
  | append_singleton x b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step x _ b ih

/-! ## The whole content -/

/-- What `Think` makes of the content `x`, read to its end. -/
noncomputable def run (x : List U8) : St := finishL (x.foldl stepL init)

open Classical in
/-- What the content comes to, from the content alone. Past its leading
whitespace, `y`, it opens a `<think>` block, which is either still open,
with its text in `buf`, or closed at the first `</think>`, with what
follows it the answer; or its first line is a heading of reasoning, and
nothing of it is the answer; or it is all the answer. -/
theorem run_spec (x : List U8) :
    let y := x.dropWhile isSpace
    let s := run x
    if think <+: y then s.inline = true ∧
      ((s.state = .Inside ∧ y = think ++ s.buf ∧ ¬unthink <:+: s.buf ∧ s.out = []) ∨
       (s.state = .Outside ∧ ¬unthink <:+: s.buf ∧
         ∃ rest, y = think ++ s.buf ++ unthink ++ rest ∧ s.out = rest.dropWhile isSpace))
    else if Heading (firstLine y) then s.state = .Aloud ∧ s.inline = false ∧ s.out = []
    else s.state = .Outside ∧ s.inline = false ∧ s.out = y := by
  intro y s
  have hs : s = run x := rfl
  rcases inv_foldl x with ⟨he, hx⟩ | ⟨e, hy, hu, he⟩ | ⟨buf, rest, hy, hu, he⟩ |
    ⟨q, e, rfl, hq, he⟩ | ⟨q, e, rfl, hq, he⟩
  · -- undecided to the end
    have hn : ¬think <+: y := by
      rcases hx with rfl | hx
      · simp [y, think]
      · intro hp
        have := (verdict_think x false).mpr hp
        rw [hx] at this
        cases this
    simp only [hs, run, he, finishL, verdict_end, ite_eq_right hn]
    split_ifs with hh
    · simp [applyL]
    · simp [applyL, foldl_sayL, y]
  · -- in the block
    have hp : think <+: y := by simp only [y, hy]; exact List.prefix_append _ _
    simp only [ite_eq_left hp, hs, run, he, finishL]
    simp [y, hy, hu]
  · -- after the block
    have hp : think <+: y := by simp only [y, hy, List.append_assoc]; exact List.prefix_append _ _
    have hst : (rest.foldl sayL ⟨.Outside, buf, true, false, []⟩).state = .Outside := by
      rw [foldl_sayL_state]
    simp only [ite_eq_left hp, hs, run, he, finishL, hst]
    rw [foldl_sayL]
    simp [y, hy, hu]
  · -- a heading of reasoning
    have hv := early q e .Aloud hq (Or.inl rfl)
    rw [verdict_end] at hv
    split_ifs at hv with h1 h2
    simp only [ite_eq_right h1, ite_eq_left h2, hs, run, he, finishL, y]
    simp
  · -- the answer
    have hv := early q e .Answer hq (Or.inr rfl)
    rw [verdict_end] at hv
    split_ifs at hv with h1 h2
    have hst : ((q ++ e).foldl sayL ⟨.Outside, [], false, false, []⟩).state = .Outside := by
      rw [foldl_sayL_state]
    simp only [ite_eq_right h1, ite_eq_right h2, hs, run, he, finishL, hst, y]
    rw [foldl_sayL]
    simp

/-! ## The Rust, streamed -/

/-- Pushing each of `ds` in turn, as a caller of `Think` does with the
content's deltas. -/
def pushAll (t : Think) (out : alloc.vec.Vec U8) : List (Slice U8) → Result (Think × alloc.vec.Vec U8)
  | [] => ok (t, out)
  | d :: ds => do
    let (t, out) ← Think.push t d out
    pushAll t out ds

theorem size_foldl (l : List U8) (s : St) : size (l.foldl stepL s) ≤ size s + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (stepL s b)
    have := size_step s b
    omega

@[step]
theorem pushAll_spec (ds : List (Slice U8)) (t : Think) (out : alloc.vec.Vec U8)
    (h : size (abs t out) + (ds.map (·.val)).flatten.length ≤ Usize.max) :
    pushAll t out ds ⦃ r => abs r.1 r.2 = (ds.map (·.val)).flatten.foldl stepL (abs t out) ⦄ := by
  induction ds generalizing t out with
  | nil => simp [pushAll, WP.spec_ok]
  | cons d ds ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append] at h
    simp only [pushAll]
    have hd := size_foldl d.val (abs t out)
    step*
    rw [r_post, t_post]
    simp [List.foldl_append]

/-- Whatever deltas the content comes in, `Think` gives what `run_spec`
says of the content they make up. -/
theorem streamed (ds : List (Slice U8))
    (h : (ds.map (·.val)).flatten.length ≤ Usize.max) :
    (do
      let t ← Think.new
      let (t, out) ← pushAll t (alloc.vec.Vec.new U8) ds
      Think.finish t out) ⦃ r => abs r.1 r.2 = run (ds.map (·.val)).flatten ⦄ := by
  simp only [Think.new]
  have hi : abs ⟨.Undecided, alloc.vec.Vec.new U8, false, false⟩ (alloc.vec.Vec.new U8) = init := rfl
  have h0 : size init = 0 := rfl
  have hb := size_foldl (ds.map (·.val)).flatten init
  step*
  rw [r_post, t_post, hi]
  rfl

end AvouchVerify.Think
