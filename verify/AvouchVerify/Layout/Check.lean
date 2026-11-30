import AvouchVerify.Layout.Model

/-!
# Where tool results are

`check_spec`: `check` passes the messages exactly when each item is where
the API takes it, `Paired`: a call is answered by a result at the start of
the next message, and a result is at the start of its message and answers
a call in the message before. When it refuses, the reason it gives holds
of an item.
-/

open Aeneas Aeneas.Std Result ControlFlow
open avouch

namespace AvouchVerify.Layout

deriving instance DecidableEq for messages.layout.Tool

def toolOf (l : List Shape) (i : Nat) : Option messages.layout.Tool := l[i]?.map (·.tool)
def idOf (l : List Shape) (i : Nat) : List U8 := (l[i]?.map (·.id.val)).getD []
def isAns (l : List Shape) (i : Nat) : Bool := toolOf l i == some .Answer

/-- How many results a message opens with. -/
def leadN (l : List Shape) (m : Msg) : Nat := (m.items.takeWhile (isAns l)).length

/-- A result at the start of `m` answers the call `id`. -/
def AnsweredIn (l : List Shape) (m : Msg) (id : List U8) : Prop :=
  ∃ j < leadN l m, idOf l m.items[j]! = id

/-- `m` makes the call `id`. -/
def CalledIn (l : List Shape) (m : Msg) (id : List U8) : Prop :=
  ∃ i ∈ m.items, toolOf l i = some .Call ∧ idOf l i = id

/-! ## Comparing ids -/

theorem same_loop_spec (a b : Slice U8) (same : Bool) (i : Usize) (hl : a.length = b.length)
    (hi : i.val ≤ a.length) (hs : same = true ↔ ∀ k < i.val, a.val[k]! = b.val[k]!) :
    messages.layout.same_loop a b same i ⦃ r => r = true ↔ ∀ k < a.length, a.val[k]! = b.val[k]! ⦄ := by
  unfold messages.layout.same_loop
  apply loop.spec_decr_nat (fun x : Bool × Usize => a.length - x.2.val + (if x.1 then 1 else 0))
    (fun x : Bool × Usize => x.2.val ≤ a.length ∧ (x.1 = true ↔ ∀ k < x.2.val, a.val[k]! = b.val[k]!))
  · rintro ⟨s, j⟩ ⟨hj, hs'⟩
    simp only at hj hs'
    simp only
    unfold messages.layout.same_loop.body
    split
    · dsimp only
      split
      · step*
        refine ⟨by scalar_tac, ?_, by split <;> scalar_tac⟩
        rw [i4_post]
        constructor
        · intro h k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
          · exact hs'.mp ‹_› k hk
          · subst hk
            have := (UScalar.eq_equiv i2 i3).mp (by simpa using h)
            rw [getElem!_pos a.val j.val (by scalar_tac), getElem!_pos b.val j.val (by scalar_tac),
              ← i2_post, ← i3_post]
            exact UScalar.eq_of_val_eq this
        · intro h
          simp only [decide_eq_true_eq]
          rw [i2_post, i3_post]
          have := h j.val (by omega)
          simpa [getElem!_pos a.val j.val (by scalar_tac), getElem!_pos b.val j.val (by scalar_tac)] using this
      · simp only [WP.spec_ok]
        have : j.val = a.length := by scalar_tac
        rw [← this]; exact hs'
    · simp only [WP.spec_ok]
      rename_i hn
      simp only [Bool.not_eq_true] at hn
      subst hn
      constructor
      · intro h; cases h
      · intro h
        have := hs'.mpr (fun k hk => h k (by omega))
        cases this
  · exact ⟨hi, hs⟩

@[step]
theorem same_spec (a b : Slice U8) :
    messages.layout.same a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold messages.layout.same
  dsimp only
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    rename_i hne
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne
    have : a.length = b.length := by simp [Slice.length, h]
    scalar_tac
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
    have hl : a.length = b.length := by scalar_tac
    apply WP.spec_mono (same_loop_spec a b true 0#usize hl (by simp) (by simp))
    intro r hr
    rw [hr]
    constructor
    · intro h
      apply List.ext_getElem (by simpa [Slice.length] using hl)
      intro k h1 h2
      have := h k (by simpa [Slice.length] using h1)
      simpa [getElem!_pos a.val k h1, getElem!_pos b.val k h2] using this
    · intro h k _
      rw [h]

/-! ## The results a message opens with -/

theorem takeWhile_length_eq {α : Type} (p : α → Bool) (xs : List α) (j : Nat)
    (h1 : ∀ k (_ : k < j), ∃ hk : k < xs.length, p xs[k] = true)
    (h2 : j = xs.length ∨ ∃ hj : j < xs.length, p xs[j] = false) :
    (xs.takeWhile p).length = j := by
  induction xs generalizing j with
  | nil =>
    rcases h2 with h2 | ⟨hj, _⟩
    · simp [h2]
    · simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      rcases h2 with h2 | ⟨_, h2⟩
      · simp at h2
      · simp [show p x = false by simpa using h2]
    | succ j =>
      obtain ⟨_, hx⟩ := h1 0 (by omega)
      simp only [List.getElem_cons_zero] at hx
      simp only [List.takeWhile_cons, hx, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff]
      apply ih
      · intro k hk
        obtain ⟨hk', h⟩ := h1 (k + 1) (by omega)
        exact ⟨by simp at hk'; omega, by simpa using h⟩
      · rcases h2 with h2 | ⟨hj, h2⟩
        · left; simp at h2; omega
        · right; exact ⟨by simp at hj; omega, by simpa using h2⟩

theorem is_result_eq (l : List Shape) (i : Nat) (h : i < l.length) :
    (match l[i].tool with | .Answer => true | _ => false) = isAns l i := by
  simp only [isAns, toolOf, List.getElem?_eq_getElem h, Option.map_some]
  cases l[i].tool <;> rfl

@[step]
theorem is_result_spec (t : messages.layout.Tool) :
    messages.layout.is_result t ⦃ r => r = (t == .Answer) ⦄ := by
  unfold messages.layout.is_result
  cases t <;> simp

@[step]
theorem is_call_spec (t : messages.layout.Tool) :
    messages.layout.is_call t ⦃ r => r = (t == .Call) ⦄ := by
  unfold messages.layout.is_call
  cases t <;> simp

/-- Every item of `m` is an item of `shapes`. -/
def InRange (shapes : Slice Shape) (m : messages.layout.Message) : Prop :=
  ∀ i ∈ m.items.val, i.val < shapes.length

theorem isAns_item (shapes : Slice Shape) (m : messages.layout.Message) (h : InRange shapes m)
    (j : Nat) (hj : j < m.items.val.length) :
    ((shapes.val[m.items.val[j].val]'(h _ (List.getElem_mem hj))).tool == .Answer) =
      isAns shapes.val (absM m).items[j]! := by
  simp only [absM, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, isAns, toolOf,
    List.getElem?_eq_getElem (h _ (List.getElem_mem hj))]
  simp

@[step]
theorem leading_spec (shapes : Slice Shape) (m : messages.layout.Message) (h : InRange shapes m) :
    messages.layout.leading shapes m ⦃ r => r.val = leadN shapes.val (absM m) ⦄ := by
  unfold messages.layout.leading messages.layout.leading_loop
  apply loop.spec_decr_nat (fun j : Usize => m.items.val.length - j.val)
    (fun j : Usize => j.val ≤ m.items.val.length ∧
      ∀ k < j.val, isAns shapes.val (absM m).items[k]! = true)
  · intro j ⟨hj, hk⟩
    unfold messages.layout.leading_loop.body
    dsimp only
    split
    · step*
      · have := h i1 (by rw [i1_post]; exact List.getElem_mem _)
        scalar_tac
      · refine ⟨by scalar_tac, fun k hk' => ?_, by scalar_tac⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by scalar_tac : k < j.val + 1)) with hk' | hk'
        · exact hk k hk'
        · subst hk'
          rw [← isAns_item shapes m h j.val (by scalar_tac)]
          simp_all
      · unfold leadN
        refine (takeWhile_length_eq _ _ _ ?_ ?_).symm
        · intro k hk'
          exact ⟨by simp [absM]; scalar_tac, by
            have := hk k hk'
            simpa [getElem!_pos (absM m).items k (by simp [absM]; scalar_tac)] using this⟩
        · right
          refine ⟨by simp [absM]; scalar_tac, ?_⟩
          have := isAns_item shapes m h j.val (by scalar_tac)
          simp_all [getElem!_pos (absM m).items j.val (by simp [absM]; scalar_tac)]
    · simp only [WP.spec_ok]
      unfold leadN
      refine (takeWhile_length_eq _ _ _ ?_ ?_).symm
      · intro k hk'
        exact ⟨by simp [absM]; scalar_tac, by
          have := hk k hk'
          simpa [getElem!_pos (absM m).items k (by simp [absM]; scalar_tac)] using this⟩
      · left; simp [absM]; scalar_tac
  · exact ⟨by simp, fun k hk => by simp at hk⟩

theorem item_facts (shapes : Slice Shape) (m : messages.layout.Message) (h : InRange shapes m)
    (j : Nat) (hj : j < m.items.val.length) :
    let s := shapes.val[m.items.val[j].val]'(h _ (List.getElem_mem hj))
    s.id.val = idOf shapes.val (absM m).items[j]! ∧
    (s.tool == .Call) = (toolOf shapes.val (absM m).items[j]! == some .Call) ∧
    toolOf shapes.val (absM m).items[j]! = some s.tool := by
  simp only [absM, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, idOf, toolOf,
    List.getElem?_eq_getElem (h _ (List.getElem_mem hj))]
  simp

theorem lead_le (l : List Shape) (m : Msg) : leadN l m ≤ m.items.length :=
  (List.takeWhile_prefix _).length_le

@[step]
theorem answers_spec (shapes : Slice Shape) (m : messages.layout.Message) (id : Slice U8)
    (h : InRange shapes m) :
    messages.layout.answers shapes m id ⦃ r => r = true ↔ AnsweredIn shapes.val (absM m) id.val ⦄ := by
  unfold messages.layout.answers
  step*
  have hll : leadN shapes.val (absM m) ≤ m.items.val.length := by
    have := lead_le shapes.val (absM m); simpa [absM] using this
  unfold messages.layout.answers_loop
  apply loop.spec_decr_nat (fun x : Bool × Usize => leadN shapes.val (absM m) - x.2.val)
    (fun x : Bool × Usize => x.2.val ≤ leadN shapes.val (absM m) ∧
      (x.1 = true ↔ ∃ j < x.2.val, idOf shapes.val (absM m).items[j]! = id.val))
  · rintro ⟨found, j⟩ ⟨hj, hf⟩
    simp only at hj hf
    simp only
    unfold messages.layout.answers_loop.body
    split
    · simp only [WP.spec_ok]
      rename_i hfound
      obtain ⟨j', hj', he⟩ := hf.mp hfound
      exact iff_of_true hfound ⟨j', by omega, he⟩
    · split
      · step*
        · have := h i (by rw [i_post]; exact List.getElem_mem _)
          scalar_tac
        · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [found1_post]
          obtain ⟨hid, -, -⟩ := item_facts shapes m h j.val (by scalar_tac)
          constructor
          · intro he
            refine ⟨j.val, by omega, ?_⟩
            rw [← hid, ← he]
            simp [s_post, i_post]
          · rintro ⟨j', hj', he⟩
            rw [j1_post] at hj'
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hj' | hj'
            · exact absurd (hf.mpr ⟨j', hj', he⟩) ‹¬found = true›
            · subst hj'
              simp only [s_post, i_post, vec_deref_val]
              rw [hid]
              exact he
      · simp only [WP.spec_ok]
        rename_i hnf hlt
        unfold AnsweredIn
        rw [hf]
        constructor
        · rintro ⟨j', hj', he⟩; exact ⟨j', by omega, he⟩
        · rintro ⟨j', hj', he⟩; exact ⟨j', by scalar_tac, he⟩
  · refine ⟨by simp, by simp⟩

theorem calledIn_index (l : List Shape) (m : Msg) (id : List U8) :
    CalledIn l m id ↔ ∃ j < m.items.length, toolOf l m.items[j]! = some .Call ∧ idOf l m.items[j]! = id := by
  unfold CalledIn
  constructor
  · rintro ⟨i, hi, ht, he⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    exact ⟨j, hj, by simpa [getElem!_pos m.items j hj] using ht, by simpa [getElem!_pos m.items j hj] using he⟩
  · rintro ⟨j, hj, ht, he⟩
    rw [getElem!_pos m.items j hj] at ht he
    exact ⟨_, List.getElem_mem hj, ht, he⟩

@[step]
theorem calls_spec (shapes : Slice Shape) (m : messages.layout.Message) (id : Slice U8)
    (h : InRange shapes m) :
    messages.layout.calls shapes m id ⦃ r => r = true ↔ CalledIn shapes.val (absM m) id.val ⦄ := by
  unfold messages.layout.calls messages.layout.calls_loop
  rw [calledIn_index]
  apply loop.spec_decr_nat (fun x : Bool × Usize => m.items.val.length - x.2.val)
    (fun x : Bool × Usize => x.2.val ≤ m.items.val.length ∧
      (x.1 = true ↔ ∃ j < x.2.val, toolOf shapes.val (absM m).items[j]! = some .Call ∧
        idOf shapes.val (absM m).items[j]! = id.val))
  · rintro ⟨found, j⟩ ⟨hj, hf⟩
    simp only at hj hf
    simp only
    unfold messages.layout.calls_loop.body
    split
    · simp only [WP.spec_ok]
      rename_i hfound
      obtain ⟨j', hj', he⟩ := hf.mp hfound
      exact iff_of_true hfound ⟨j', by simp [absM]; omega, he⟩
    · dsimp only
      split
      · pstep
        · have := h i1 (by rw [i1_post]; exact List.getElem_mem _)
          scalar_tac
        all_goals
          obtain ⟨hid, hcall, htool⟩ := item_facts shapes m h j.val (by scalar_tac)
          simp only [← i1_post, ← shape_post] at hid hcall htool
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [j1_post]
        · rw [found1_post]
          constructor
          · intro he
            refine ⟨j.val, by omega, ?_, ?_⟩
            · rw [htool]; simp_all
            · rw [← hid]; simpa using he
          · rintro ⟨j', hj', ht, he⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hj' | hj'
            · exact absurd (hf.mpr ⟨j', hj', ht, he⟩) ‹¬found = true›
            · subst hj'
              rw [← hid] at he; simpa using he
        · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro j' hj' ht he
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hj' | hj'
          · exact absurd (hf.mpr ⟨j', hj', ht, he⟩) ‹¬found = true›
          · subst hj'
            rw [htool] at ht
            simp_all
      · simp only [WP.spec_ok]
        rw [hf]
        have : j.val = m.items.val.length := by scalar_tac
        simp [absM, this]
  · refine ⟨by simp, by simp⟩

/-! ## Where the API takes a call and a result -/

instance : Inhabited Msg := ⟨⟨false, [], 0⟩⟩

/-- The call `i`, in message `m`, is answered at the start of the next. -/
def CallOk (l : List Shape) (M : List Msg) (m i : Nat) : Prop :=
  m + 1 < M.length ∧ AnsweredIn l M[m + 1]! (idOf l i)

/-- The result `i`, in message `m`, answers a call in the message before. -/
def AnswerOk (l : List Shape) (M : List Msg) (m i : Nat) : Prop :=
  0 < m ∧ CalledIn l M[m - 1]! (idOf l i)

/-- The `j`th item of message `m` is where the API takes it. -/
def ItemOk (l : List Shape) (M : List Msg) (m j : Nat) : Prop :=
  (toolOf l M[m]!.items[j]! = some .Call → CallOk l M m M[m]!.items[j]!) ∧
  (toolOf l M[m]!.items[j]! = some .Answer → j < leadN l M[m]! ∧ AnswerOk l M m M[m]!.items[j]!)

/-- Every item is where the API takes it. -/
def Paired (l : List Shape) (M : List Msg) : Prop :=
  ∀ m < M.length, ∀ j < M[m]!.items.length, ItemOk l M m j

/-- What a refusal says of its item holds. -/
def Holds (l : List Shape) (M : List Msg) : messages.layout.Refused → Prop
  | .Unanswered i => ∃ m < M.length, i.val ∈ M[m]!.items ∧ toolOf l i.val = some .Call ∧
      ¬CallOk l M m i.val
  | .Unasked i => ∃ m < M.length, i.val ∈ M[m]!.items ∧ toolOf l i.val = some .Answer ∧
      ¬AnswerOk l M m i.val
  | .Late i => ∃ m < M.length, ∃ j, M[m]!.items[j]? = some i.val ∧ toolOf l i.val = some .Answer ∧
      leadN l M[m]! ≤ j

theorem absM_get (msgs : Slice messages.layout.Message) (m : Nat) (h : m < msgs.length) :
    (msgs.val.map absM)[m]! = absM (msgs.val[m]'(by simpa [Slice.length] using h)) := by
  simp [getElem!_pos (msgs.val.map absM) m (by simpa [Slice.length] using h)]

theorem idOf_eq (shapes : Slice Shape) (i : Usize) (h : i.val < shapes.length) :
    idOf shapes.val i.val = (shapes.val[i.val]'(by simpa [Slice.length] using h)).id.val := by
  simp [idOf, List.getElem?_eq_getElem (by simpa [Slice.length] using h : i.val < shapes.val.length)]

/-- Every message's items are items of `shapes`. -/
def AllInRange (shapes : Slice Shape) (msgs : Slice messages.layout.Message) : Prop :=
  ∀ x ∈ msgs.val, InRange shapes x

@[step]
theorem answered_spec (shapes : Slice Shape) (msgs : Slice messages.layout.Message) (m i : Usize)
    (hr : AllInRange shapes msgs) (hm : m.val < msgs.length) (hi : i.val < shapes.length) :
    messages.layout.answered shapes msgs m i ⦃ r =>
      (r = none ∧ CallOk shapes.val (msgs.val.map absM) m.val i.val) ∨
      (r = some (.Unanswered i) ∧ ¬CallOk shapes.val (msgs.val.map absM) m.val i.val) ⦄ := by
  unfold messages.layout.answered
  step*
  · exact hr _ (by rw [m1_post]; exact List.getElem_mem _)
  · left
    refine ⟨by scalar_tac, ?_⟩
    rw [absM_get msgs _ (by scalar_tac), idOf_eq shapes i hi, ← s_post]
    have := b_post.mp ‹_›
    simpa [m1_post, i1_post, vec_deref_val] using this
  · right
    rintro ⟨h1, h2⟩
    rw [absM_get msgs _ (by simpa [Slice.length] using h1), idOf_eq shapes i hi, ← s_post] at h2
    apply ‹¬b = true›
    apply b_post.mpr
    simpa [m1_post, i1_post, vec_deref_val] using h2
  · right
    rintro ⟨h1, _⟩
    scalar_tac

@[step]
theorem asked_spec (shapes : Slice Shape) (msgs : Slice messages.layout.Message) (m i : Usize)
    (hr : AllInRange shapes msgs) (hm : m.val < msgs.length) (hi : i.val < shapes.length) :
    messages.layout.asked shapes msgs m i ⦃ r =>
      (r = none ∧ AnswerOk shapes.val (msgs.val.map absM) m.val i.val) ∨
      (r = some (.Unasked i) ∧ ¬AnswerOk shapes.val (msgs.val.map absM) m.val i.val) ⦄ := by
  unfold messages.layout.asked
  step*
  · exact hr _ (by rw [m1_post]; exact List.getElem_mem _)
  · left
    refine ⟨by scalar_tac, ?_⟩
    rw [absM_get msgs _ (by scalar_tac), idOf_eq shapes i hi, ← s_post]
    have := b_post.mp ‹_›
    simpa [m1_post, i1_post, vec_deref_val] using this
  · right
    rintro ⟨h1, h2⟩
    rw [absM_get msgs _ (by scalar_tac), idOf_eq shapes i hi, ← s_post] at h2
    apply ‹¬b = true›
    apply b_post.mpr
    simpa [m1_post, i1_post, vec_deref_val] using h2
  · right
    rintro ⟨h1, _⟩
    scalar_tac

theorem toolOf_eq (shapes : Slice Shape) (i : Usize) (h : i.val < shapes.length) :
    toolOf shapes.val i.val = some (shapes.val[i.val]'(by simpa [Slice.length] using h)).tool := by
  simp [toolOf, List.getElem?_eq_getElem (by simpa [Slice.length] using h : i.val < shapes.val.length)]

theorem item_val (msgs : Slice messages.layout.Message) (m j : Nat) (hm : m < msgs.val.length)
    (hj : j < (msgs.val[m]).items.val.length) :
    (msgs.val.map absM)[m]!.items[j]! = ((msgs.val[m]).items.val[j]).val := by
  rw [absM_get msgs m (by simpa [Slice.length] using hm)]
  simp [absM, getElem!_pos ((msgs.val[m]).items.val.map (·.val)) j (by simpa using hj)]

theorem item_mem (msgs : Slice messages.layout.Message) (m j : Nat) (hm : m < msgs.val.length)
    (hj : j < (msgs.val[m]).items.val.length) :
    ((msgs.val[m]).items.val[j]).val ∈ (msgs.val.map absM)[m]!.items := by
  rw [absM_get msgs m (by simpa [Slice.length] using hm)]
  simp only [absM, List.mem_map]
  exact ⟨_, List.getElem_mem hj, rfl⟩

@[step]
theorem check_item_spec (shapes : Slice Shape) (msgs : Slice messages.layout.Message)
    (m j lead : Usize) (hr : AllInRange shapes msgs) (hm : m.val < msgs.val.length)
    (hj : j.val < (msgs.val[m.val]).items.val.length)
    (hl : lead.val = leadN shapes.val (msgs.val.map absM)[m.val]!) :
    messages.layout.check_item shapes msgs m j lead ⦃ r =>
      (r = none ∧ ItemOk shapes.val (msgs.val.map absM) m.val j.val) ∨
      (∃ x, r = some x ∧ Holds shapes.val (msgs.val.map absM) x) ⦄ := by
  unfold messages.layout.check_item
  have hin : ((msgs.val[m.val]).items.val[j.val]).val < shapes.length :=
    hr _ (List.getElem_mem hm) _ (List.getElem_mem hj)
  have hmM : m.val < (msgs.val.map absM).length := by simpa using hm
  step*
  all_goals
    have ht := ‹s.tool = _›
    subst m1_post i_post s_post
    have hiv := item_val msgs _ _ hm hj
    have hmem := item_mem msgs _ _ hm hj
    have hget : (msgs.val.map absM)[m.val]!.items[j.val]? =
        some ((msgs.val[m.val]).items.val[j.val]).val := by
      rw [absM_get msgs _ (by simpa [Slice.length] using hm)]
      simp [absM, List.getElem?_eq_getElem hj]
    have htool := toolOf_eq shapes _ hin
    unfold ItemOk
    rw [hiv, htool]
  · rw [ht]
    left
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · rw [ht]
    rcases r_post with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · left
      exact ⟨rfl, fun _ => hc, fun h => by simp at h⟩
    · right
      exact ⟨_, rfl, m.val, hmM, hmem, by rw [htool, ht], hc⟩
  · rw [ht]
    right
    refine ⟨_, rfl, m.val, hmM, j.val, hget, by rw [htool, ht], ?_⟩
    rw [← hl]
    scalar_tac
  · rw [ht]
    rcases r_post with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · left
      exact ⟨rfl, fun h => by simp at h, fun _ => ⟨by rw [← hl]; scalar_tac, hc⟩⟩
    · right
      exact ⟨_, rfl, m.val, hmM, hmem, by rw [htool, ht], hc⟩

theorem items_length (msgs : Slice messages.layout.Message) (m : Nat) (hm : m < msgs.val.length) :
    (msgs.val.map absM)[m]!.items.length = (msgs.val[m]).items.val.length := by
  rw [absM_get msgs m (by simpa [Slice.length] using hm)]
  simp [absM]

@[step]
theorem check_message_spec (shapes : Slice Shape) (msgs : Slice messages.layout.Message) (m : Usize)
    (hr : AllInRange shapes msgs) (hm : m.val < msgs.val.length) :
    messages.layout.check_message shapes msgs m ⦃ r =>
      (r = none ∧ ∀ j < (msgs.val.map absM)[m.val]!.items.length,
        ItemOk shapes.val (msgs.val.map absM) m.val j) ∨
      (∃ x, r = some x ∧ Holds shapes.val (msgs.val.map absM) x) ⦄ := by
  unfold messages.layout.check_message
  have hin := hr _ (List.getElem_mem hm)
  step*
  rw [items_length msgs _ hm]
  have hl : lead.val = leadN shapes.val (msgs.val.map absM)[m.val]! := by
    rw [lead_post, absM_get msgs _ (by simpa [Slice.length] using hm), m1_post]
  unfold messages.layout.check_message_loop
  apply loop.spec_decr_nat
    (fun x : Option messages.layout.Refused × Usize =>
      (msgs.val[m.val]).items.val.length - x.2.val + (if x.1.isNone then 1 else 0))
    (fun x : Option messages.layout.Refused × Usize => x.2.val ≤ (msgs.val[m.val]).items.val.length ∧
      (x.1 = none → ∀ k < x.2.val, ItemOk shapes.val (msgs.val.map absM) m.val k) ∧
      (∀ y, x.1 = some y → Holds shapes.val (msgs.val.map absM) y))
  · rintro ⟨r, j⟩ ⟨hj, hn, hs⟩
    simp only at hj hn hs
    simp only
    unfold messages.layout.check_message_loop.body
    rcases r with _ | y
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      step*
      · refine ⟨by scalar_tac, fun hr0 k hk => ?_, fun y hy => ?_, ?_⟩
        · rcases refused1_post with ⟨_, hok⟩ | ⟨y, hy, _⟩
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by scalar_tac : k < j.val + 1)) with hk | hk
            · exact hn rfl k hk
            · subst hk; exact hok
          · rw [hr0] at hy; cases hy
        · rcases refused1_post with ⟨h0, _⟩ | ⟨y', hy', hh⟩
          · rw [h0] at hy; cases hy
          · rw [hy'] at hy; cases hy; exact hh
        · split <;> scalar_tac
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      right
      exact ⟨y, rfl, hs y rfl⟩
  · refine ⟨by simp, fun _ k hk => by simp at hk, fun y hy => by cases hy⟩

/-- A refusal's reason holding means some item isn't where the API takes it. -/
theorem holds_not_paired (l : List Shape) (M : List Msg) (x : messages.layout.Refused)
    (h : Holds l M x) : ¬Paired l M := by
  intro hp
  cases x with
  | Unanswered i =>
    obtain ⟨m, hm, hmem, ht, hc⟩ := h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hmem
    have := (hp m hm j hj).1
    rw [getElem!_pos M[m]!.items j hj, he] at this
    exact hc (this ht)
  | Unasked i =>
    obtain ⟨m, hm, hmem, ht, hc⟩ := h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hmem
    have := (hp m hm j hj).2
    rw [getElem!_pos M[m]!.items j hj, he] at this
    exact hc (this ht).2
  | Late i =>
    obtain ⟨m, hm, j, hget, ht, hle⟩ := h
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hget
    have := (hp m hm j hj).2
    rw [getElem!_pos M[m]!.items j hj, he] at this
    have := (this ht).1
    omega

theorem check_loop_spec (shapes : Slice Shape) (msgs : Slice messages.layout.Message)
    (hr : AllInRange shapes msgs) :
    messages.layout.check_loop shapes msgs none 0#usize ⦃ r =>
      (r = none ∧ Paired shapes.val (msgs.val.map absM)) ∨
      (∃ x, r = some x ∧ Holds shapes.val (msgs.val.map absM) x) ⦄ := by
  unfold messages.layout.check_loop
  apply loop.spec_decr_nat
    (fun x : Option messages.layout.Refused × Usize =>
      msgs.val.length - x.2.val + (if x.1.isNone then 1 else 0))
    (fun x : Option messages.layout.Refused × Usize => x.2.val ≤ msgs.val.length ∧
      (x.1 = none → ∀ k < x.2.val, ∀ j < (msgs.val.map absM)[k]!.items.length,
        ItemOk shapes.val (msgs.val.map absM) k j) ∧
      (∀ y, x.1 = some y → Holds shapes.val (msgs.val.map absM) y))
  · rintro ⟨r, m⟩ ⟨hm, hn, hs⟩
    simp only at hm hn hs
    simp only
    unfold messages.layout.check_loop.body
    rcases r with _ | y
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split
      · step*
        refine ⟨by scalar_tac, fun hr0 k hk => ?_, fun y hy => ?_, ?_⟩
        · rcases refused1_post with ⟨_, hok⟩ | ⟨y, hy, _⟩
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by scalar_tac : k < m.val + 1)) with hk | hk
            · exact hn rfl k hk
            · subst hk; exact hok
          · rw [hr0] at hy; cases hy
        · rcases refused1_post with ⟨h0, _⟩ | ⟨y', hy', hh⟩
          · rw [h0] at hy; cases hy
          · rw [hy'] at hy; cases hy; exact hh
        · split <;> scalar_tac
      · simp only [WP.spec_ok]
        left
        refine ⟨by simp, fun k hk j hj => hn rfl k (by simp at hk; scalar_tac) j hj⟩
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        WP.spec_ok]
      right
      exact ⟨y, rfl, hs y rfl⟩
  · exact ⟨by simp, fun _ k hk => by simp at hk, fun y hy => by cases hy⟩

/-- `check` passes exactly the requests whose items are all where the API
takes them, and a refusal's reason holds. -/
theorem check_spec (shapes : Slice Shape) (msgs : Slice messages.layout.Message)
    (hr : AllInRange shapes msgs) :
    messages.layout.check shapes msgs ⦃ r =>
      (r = .Ok () ↔ Paired shapes.val (msgs.val.map absM)) ∧
      (∀ x, r = .Err x → Holds shapes.val (msgs.val.map absM) x) ⦄ := by
  unfold messages.layout.check
  apply WP.spec_bind (check_loop_spec shapes msgs hr)
  intro r hr'
  rcases hr' with ⟨rfl, hp⟩ | ⟨x, rfl, hh⟩
  · simp [hp]
  · simp only [WP.spec_ok]
    refine ⟨⟨fun h => by simp at h, fun hp => absurd hp (holds_not_paired _ _ x hh)⟩, ?_⟩
    intro y hy
    injection hy with hy
    subst hy
    exact hh

end AvouchVerify.Layout
