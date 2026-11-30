import AvouchVerify.Step

/-!
# What the scans of `think.rs` compute

Each function `decide` builds on, as a function of lists.
-/

open Aeneas Aeneas.Std Result ControlFlow
open avouch chat.think

namespace AvouchVerify.Think

/-- ASCII whitespace. -/
def isSpace (b : U8) : Bool :=
  b = 32#u8 || b = 9#u8 || b = 10#u8 || b = 13#u8 || b = 12#u8

/-- What a heading may open with: `*`, `#` and spaces. -/
def isLead (b : U8) : Bool := b = 42#u8 || b = 35#u8 || b = 32#u8

/-- What may end a heading: `*`, `:`, spaces, `\r` and the bytes of `：`. -/
def isTrail (b : U8) : Bool :=
  b = 42#u8 || b = 58#u8 || b = 32#u8 || b = 13#u8 || b = 239#u8 || b = 188#u8 || b = 154#u8

def notNewline (b : U8) : Bool := b ≠ 10#u8

/-- ASCII lower case, of a byte's value. -/
def lowerN (n : Nat) : Nat := if 65 ≤ n ∧ n ≤ 90 then n + 32 else n

@[step]
theorem is_space_spec (b : U8) : is_space b ⦃ r => r = isSpace b ⦄ := by
  unfold is_space isSpace
  split_ifs <;> simp_all

@[step]
theorem is_trail_spec (b : U8) : is_trail b ⦃ r => r = isTrail b ⦄ := by
  unfold is_trail isTrail
  split_ifs <;> simp_all

@[step]
theorem lower_spec (b : U8) : lower b ⦃ r => r.val = lowerN b.val ⦄ := by
  unfold lower lowerN
  split_ifs <;> step*

theorem takeWhile_step {P : U8 → Bool} {l : List U8} {i : Nat} (hi : i < l.length)
    (h : P l[i] = true) :
    ((l.drop i).takeWhile P).length = ((l.drop (i + 1)).takeWhile P).length + 1 := by
  rw [List.drop_eq_getElem_cons hi, List.takeWhile_cons, h]
  simp

theorem takeWhile_stop {P : U8 → Bool} {l : List U8} {i : Nat}
    (h : i < l.length → P l[i]! = false) : (l.drop i).takeWhile P = [] := by
  by_cases hi : i < l.length
  · have := h hi
    rw [List.drop_eq_getElem_cons hi, List.takeWhile_cons]
    simp_all [getElem!_pos]
  · simp [List.drop_eq_nil_of_le (by scalar_tac : l.length ≤ i)]

/-- A scan's invariant: what is past `i` and before `j` all holds. -/
theorem scan_cont {P : U8 → Bool} {l : List U8} {i j : Nat} (hj : j < l.length)
    (h : ((l.drop i).takeWhile P).length = (j - i) + ((l.drop j).takeWhile P).length)
    (hij : i ≤ j) (hp : P l[j] = true) :
    ((l.drop i).takeWhile P).length = (j + 1 - i) + ((l.drop (j + 1)).takeWhile P).length := by
  rw [h, takeWhile_step hj hp]
  scalar_tac

theorem scan_done {P : U8 → Bool} {l : List U8} {i j : Nat}
    (h : ((l.drop i).takeWhile P).length = (j - i) + ((l.drop j).takeWhile P).length)
    (hij : i ≤ j) (hstop : j < l.length → P l[j]! = false) :
    j = i + ((l.drop i).takeWhile P).length := by
  rw [h, takeWhile_stop hstop]
  simp
  scalar_tac

theorem skip_space_raw (s : Slice U8) (i : Usize) (hi : i.val ≤ s.length) :
    skip_space s i ⦃ r => r.val = i.val + ((s.val.drop i.val).takeWhile isSpace).length ⦄ := by
  unfold skip_space skip_space_loop
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j : Usize => i.val ≤ j.val ∧ j.val ≤ s.length ∧
      ((s.val.drop i.val).takeWhile isSpace).length =
        (j.val - i.val) + ((s.val.drop j.val).takeWhile isSpace).length)
  · rintro j ⟨h1, h2, h3⟩
    unfold skip_space_loop.body
    step*
    · have hjl : j.val < s.length := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post]
      exact scan_cont hjl h3 h1 (by rwa [← i2_post, ← b_post])
    · exact scan_done h3 h1 fun hl => by
        rw [getElem!_pos s.val j.val hl, ← i2_post, ← b_post]
        simpa using ‹¬b = true›
    · exact scan_done h3 h1 fun hl => absurd hl (by scalar_tac)
  · exact ⟨le_refl _, hi, by simp⟩

@[step]
theorem skip_space_spec (s : Slice U8) (i : Usize) (hi : i.val ≤ s.length) :
    skip_space s i ⦃ r => r.val = i.val + ((s.val.drop i.val).takeWhile isSpace).length ∧
      r.val ≤ s.length ⦄ := by
  apply WP.spec_mono (skip_space_raw s i hi)
  intro r hr
  refine ⟨hr, ?_⟩
  have := (List.takeWhile_prefix (p := isSpace) (l := s.val.drop i.val)).length_le
  simp at this
  scalar_tac

theorem skip_lead_raw (s : Slice U8) (i : Usize) (hi : i.val ≤ s.length) :
    skip_lead s i ⦃ r => r.val = i.val + ((s.val.drop i.val).takeWhile isLead).length ⦄ := by
  unfold skip_lead skip_lead_loop
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j : Usize => i.val ≤ j.val ∧ j.val ≤ s.length ∧
      ((s.val.drop i.val).takeWhile isLead).length =
        (j.val - i.val) + ((s.val.drop j.val).takeWhile isLead).length)
  · rintro j ⟨h1, h2, h3⟩
    unfold skip_lead_loop.body
    step*
    · have hjl : j.val < s.length := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post]
      exact scan_cont hjl h3 h1 (by subst i2_post; simp_all [isLead])
    · have hjl : j.val < s.length := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post]
      exact scan_cont hjl h3 h1 (by subst i2_post; simp_all [isLead])
    · have hjl : j.val < s.length := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post]
      exact scan_cont hjl h3 h1 (by subst i2_post; simp_all [isLead])
    · exact scan_done h3 h1 fun hl => by
        rw [getElem!_pos s.val j.val hl, ← i2_post]
        simp_all [isLead]
    · exact scan_done h3 h1 fun hl => absurd hl (by scalar_tac)
  · exact ⟨le_refl _, hi, by simp⟩

@[step]
theorem skip_lead_spec (s : Slice U8) (i : Usize) (hi : i.val ≤ s.length) :
    skip_lead s i ⦃ r => r.val = i.val + ((s.val.drop i.val).takeWhile isLead).length ∧
      r.val ≤ s.length ⦄ := by
  apply WP.spec_mono (skip_lead_raw s i hi)
  intro r hr
  refine ⟨hr, ?_⟩
  have := (List.takeWhile_prefix (p := isLead) (l := s.val.drop i.val)).length_le
  simp at this
  scalar_tac

theorem line_end_raw (s : Slice U8) (i : Usize) (hi : i.val ≤ s.length) :
    line_end s i ⦃ r => r.val = i.val + ((s.val.drop i.val).takeWhile notNewline).length ⦄ := by
  unfold line_end line_end_loop
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j : Usize => i.val ≤ j.val ∧ j.val ≤ s.length ∧
      ((s.val.drop i.val).takeWhile notNewline).length =
        (j.val - i.val) + ((s.val.drop j.val).takeWhile notNewline).length)
  · rintro j ⟨h1, h2, h3⟩
    unfold line_end_loop.body
    step*
    · have hjl : j.val < s.length := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post]
      exact scan_cont hjl h3 h1 (by subst i2_post; simp_all [notNewline])
    · exact scan_done h3 h1 fun hl => by
        rw [getElem!_pos s.val j.val hl, ← i2_post]
        simp_all [notNewline]
    · exact scan_done h3 h1 fun hl => absurd hl (by scalar_tac)
  · exact ⟨le_refl _, hi, by simp⟩

@[step]
theorem line_end_spec (s : Slice U8) (i : Usize) (hi : i.val ≤ s.length) :
    line_end s i ⦃ r => r.val = i.val + ((s.val.drop i.val).takeWhile notNewline).length ∧
      r.val ≤ s.length ⦄ := by
  apply WP.spec_mono (line_end_raw s i hi)
  intro r hr
  refine ⟨hr, ?_⟩
  have := (List.takeWhile_prefix (p := notNewline) (l := s.val.drop i.val)).length_le
  simp at this
  scalar_tac

/-- A comparison's invariant: `same` says whether all before `i` agree. -/
theorem all_cont {P : Nat → Prop} {i : Nat} {same : Bool} (h : same = true ↔ ∀ k < i, P k)
    (hs : same = true) {b : Bool} (hb : b = true ↔ P i) :
    b = true ↔ ∀ k < i + 1, P k := by
  rw [hb]
  constructor
  · intro hp k hk
    by_cases hki : k < i
    · exact h.mp hs k hki
    · have : k = i := by scalar_tac
      subst this
      exact hp
  · intro hall
    exact hall i (by scalar_tac)

theorem all_false {P : Nat → Prop} {i n : Nat} {same : Bool} (h : same = true ↔ ∀ k < i, P k)
    (hs : ¬same = true) (hi : i ≤ n) : ¬∀ k < n, P k := fun hall =>
  hs (h.mpr fun k hk => hall k (by scalar_tac))

@[step]
theorem starts_at_spec (s : Slice U8) (at' : Usize) (pat : Slice U8) (hat : at'.val ≤ s.length) :
    starts_at s at' pat ⦃ r => (r = true ↔ pat.length ≤ s.length - at'.val ∧
      ∀ k < pat.length, s.val[at'.val + k]! = pat.val[k]!) ⦄ := by
  unfold starts_at
  step*
  unfold starts_at_loop
  apply loop.spec_decr_nat (fun x : Usize × Bool => pat.length - x.1.val)
    (fun x : Usize × Bool => x.1.val ≤ pat.length ∧
      (x.2 = true ↔ ∀ k < x.1.val, s.val[at'.val + k]! = pat.val[k]!))
  · rintro ⟨i, same⟩ ⟨hi, h⟩
    simp only at hi h
    unfold starts_at_loop.body
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i5_post]
      refine all_cont h (by assumption) ?_
      have h1 : at'.val + i.val < s.val.length := by scalar_tac
      have h2 : i.val < pat.val.length := by scalar_tac
      rw [getElem!_pos s.val _ h1, getElem!_pos pat.val _ h2]
      simp [i3_post, i4_post, i2_post]
  · simp

@[step]
theorem is_prefix_spec (s : Slice U8) (from' : Usize) (pat : Slice U8)
    (hf : from'.val ≤ s.length) :
    is_prefix s from' pat ⦃ r => (r = true ↔ s.length - from'.val ≤ pat.length ∧
      ∀ k < s.length - from'.val, s.val[from'.val + k]! = pat.val[k]!) ⦄ := by
  unfold is_prefix
  step*
  unfold is_prefix_loop
  apply loop.spec_decr_nat (fun x : Usize × Bool => n.val - x.1.val)
    (fun x : Usize × Bool => x.1.val ≤ n.val ∧
      (x.2 = true ↔ ∀ k < x.1.val, s.val[from'.val + k]! = pat.val[k]!))
  · rintro ⟨i, same⟩ ⟨hi, h⟩
    simp only at hi h
    unfold is_prefix_loop.body
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [i4_post]
    refine all_cont h (by assumption) ?_
    have h1 : from'.val + i.val < s.val.length := by scalar_tac
    have h2 : i.val < pat.val.length := by scalar_tac
    rw [getElem!_pos s.val _ h1, getElem!_pos pat.val _ h2]
    simp [i2_post, i3_post, i1_post]
  · simp

@[step]
theorem same_lower_spec (s : Slice U8) (from' : Usize) (nm : Slice U8) (n : Usize)
    (hf : from'.val + n.val ≤ s.length) (hn : n.val ≤ nm.length) :
    same_lower s from' nm n ⦃ r => (r = true ↔
      ∀ k < n.val, lowerN s.val[from'.val + k]!.val = nm.val[k]!.val) ⦄ := by
  unfold same_lower same_lower_loop
  apply loop.spec_decr_nat (fun x : Usize × Bool => n.val - x.1.val)
    (fun x : Usize × Bool => x.1.val ≤ n.val ∧
      (x.2 = true ↔ ∀ k < x.1.val, lowerN s.val[from'.val + k]!.val = nm.val[k]!.val))
  · rintro ⟨i, same⟩ ⟨hi, h⟩
    simp only at hi h
    unfold same_lower_loop.body
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [i5_post]
    refine all_cont h (by assumption) ?_
    have h1 : from'.val + i.val < s.val.length := by scalar_tac
    have h2 : i.val < nm.val.length := by scalar_tac
    rw [getElem!_pos s.val _ h1, getElem!_pos nm.val _ h2]
    have hs : s.val[from'.val + i.val] = i2 := by simp [i2_post, i1_post]
    rw [hs, ← i3_post, ← i4_post]
    simp only [decide_eq_true_eq]
    exact UScalar.eq_equiv i3 i4
  · simp

theorem is_heading_loop_spec (s : Slice U8) (to' : Usize) (i0 : Usize)
    (hto : to'.val ≤ s.length) (hi : i0.val ≤ to'.val) :
    is_heading_loop s to' i0 true ⦃ r => (r = true ↔
      ∀ k < to'.val - i0.val, isTrail s.val[i0.val + k]! = true) ⦄ := by
  unfold is_heading_loop
  apply loop.spec_decr_nat (fun x : Usize × Bool => to'.val - x.1.val)
    (fun x : Usize × Bool => i0.val ≤ x.1.val ∧ x.1.val ≤ to'.val ∧
      (x.2 = true ↔ ∀ k < x.1.val - i0.val, isTrail s.val[i0.val + k]! = true))
  · rintro ⟨i, trail⟩ ⟨h0, hi, h⟩
    simp only at h0 hi h
    unfold is_heading_loop.body
    step*
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    have he : i2.val - i0.val = (i.val - i0.val) + 1 := by scalar_tac
    rw [he]
    refine all_cont (P := fun k => isTrail s.val[i0.val + k]! = true) h (by assumption) ?_
    have h1 : i0.val + (i.val - i0.val) = i.val := by scalar_tac
    have h2 : i.val < s.val.length := by scalar_tac
    simp only [h1, getElem!_pos s.val i.val h2, trail1_post, i1_post]
  · simp
    scalar_tac

/-! ## As lists -/

theorem getElem!_drop' (l : List U8) (a k : Nat) : (l.drop a)[k]! = l[a + k]! := by
  simp [getElem!_def, List.getElem?_drop]

theorem prefix_iff_index (pat l : List U8) :
    pat <+: l ↔ pat.length ≤ l.length ∧ ∀ k < pat.length, l[k]! = pat[k]! := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp, fun k hk => ?_⟩
    simp [getElem!_def, List.getElem?_append_left hk]
  · rintro ⟨hl, h⟩
    refine ⟨l.drop pat.length, ?_⟩
    conv => rhs; rw [← List.take_append_drop pat.length l]
    congr 1
    apply List.ext_getElem (by simp; scalar_tac)
    intro k h1 h2
    have := h k h1
    simp only [getElem!_def, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem (by scalar_tac : k < l.length)] at this
    simp [this]

theorem drop_takeWhile (P : U8 → Bool) (l : List U8) :
    l.drop (l.takeWhile P).length = l.dropWhile P := by
  have := List.drop_left' (l₁ := l.takeWhile P) (l₂ := l.dropWhile P) rfl
  rwa [List.takeWhile_append_dropWhile] at this

/-! ## Headings -/

/-- `line` is the heading `nm`, ASCII case aside, then only bytes that may
end a heading. -/
def HeadingOf (line nm : List U8) : Prop :=
  nm.length ≤ line.length ∧ (∀ k < nm.length, lowerN line[k]!.val = nm[k]!.val) ∧
  ∀ k, nm.length ≤ k → k < line.length → isTrail line[k]! = true

/-- `line` is the start of the heading `nm`, ASCII case aside. -/
def StartOf (line nm : List U8) : Prop :=
  line.length ≤ nm.length ∧ ∀ k < line.length, lowerN line[k]!.val = nm[k]!.val

/-- The part of `s` from `from'` to `to'`. -/
abbrev part (s : List U8) (from' to' : Nat) : List U8 := (s.drop from').take (to' - from')

theorem part_length {s : List U8} {from' to' : Nat} (h : to' ≤ s.length) :
    (part s from' to').length = to' - from' := by
  simp
  scalar_tac

theorem part_get {s : List U8} {from' to' k : Nat} (hk : k < to' - from') :
    (part s from' to')[k]! = s[from' + k]! := by
  simp [getElem!_def, hk, List.getElem?_drop]

theorem heading_index {s nm : List U8} {f t : Nat} (ht : t ≤ s.length) :
    HeadingOf (part s f t) nm ↔ nm.length ≤ t - f ∧
      (∀ k < nm.length, lowerN s[f + k]!.val = nm[k]!.val) ∧
      ∀ k < t - (f + nm.length), isTrail s[f + nm.length + k]! = true := by
  unfold HeadingOf
  rw [part_length ht]
  constructor
  · rintro ⟨hl, hn, htr⟩
    refine ⟨hl, fun k hk => ?_, fun k hk => ?_⟩
    · rw [← part_get (to' := t) (by scalar_tac)]
      exact hn k hk
    · have := htr (nm.length + k) (by scalar_tac) (by scalar_tac)
      rwa [part_get (by scalar_tac), ← Nat.add_assoc] at this
  · rintro ⟨hl, hn, htr⟩
    refine ⟨hl, fun k hk => ?_, fun k h1 h2 => ?_⟩
    · rw [part_get (by scalar_tac)]
      exact hn k hk
    · have := htr (k - nm.length) (by scalar_tac)
      rw [part_get (by scalar_tac)]
      have e : f + nm.length + (k - nm.length) = f + k := by scalar_tac
      rwa [e] at this

@[step]
theorem is_heading_spec (s : Slice U8) (from' to' : Usize) (nm : Slice U8)
    (hf : from'.val ≤ to'.val) (ht : to'.val ≤ s.length) :
    is_heading s from' to' nm ⦃ r => (r = true ↔ HeadingOf (part s.val from'.val to'.val) nm.val) ⦄ := by
  unfold is_heading
  step*
  · simp only [heading_index ht]
    scalar_tac
  · apply WP.spec_mono (is_heading_loop_spec s to' i4 ht (by scalar_tac))
    intro r hr
    rw [hr, heading_index ht]
    have hb := b_post.mp ‹b = true›
    refine ⟨fun h => ⟨by scalar_tac, hb, fun k hk => ?_⟩, fun ⟨_, _, h⟩ k hk => ?_⟩
    · have := h k (by scalar_tac)
      rwa [i4_post] at this
    · rw [i4_post]
      exact h k (by scalar_tac)
  · rw [heading_index ht]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ hn _
    exact ‹¬b = true› (b_post.mpr hn)

theorem start_index {s nm : List U8} {f t : Nat} (ht : t ≤ s.length) :
    StartOf (part s f t) nm ↔ t - f ≤ nm.length ∧
      ∀ k < t - f, lowerN s[f + k]!.val = nm[k]!.val := by
  unfold StartOf
  rw [part_length ht]
  constructor
  · rintro ⟨hl, hn⟩
    refine ⟨hl, fun k hk => ?_⟩
    rw [← part_get (to' := t) hk]
    exact hn k hk
  · rintro ⟨hl, hn⟩
    refine ⟨hl, fun k hk => ?_⟩
    rw [part_get hk]
    exact hn k hk

@[step]
theorem is_heading_start_spec (s : Slice U8) (from' to' : Usize) (nm : Slice U8)
    (hf : from'.val ≤ to'.val) (ht : to'.val ≤ s.length) :
    is_heading_start s from' to' nm ⦃ r => (r = true ↔ StartOf (part s.val from'.val to'.val) nm.val) ⦄ := by
  unfold is_heading_start
  step*
  · rw [r_post, start_index ht, i_post]
    scalar_tac
  · rw [start_index ht]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h
    scalar_tac

/-- The headings of reasoning: `thinking process`, `thought process` and
`思考过程`. -/
def names : List (List U8) :=
  [[116#u8, 104#u8, 105#u8, 110#u8, 107#u8, 105#u8, 110#u8, 103#u8, 32#u8,
      112#u8, 114#u8, 111#u8, 99#u8, 101#u8, 115#u8, 115#u8],
    [116#u8, 104#u8, 111#u8, 117#u8, 103#u8, 104#u8, 116#u8, 32#u8,
      112#u8, 114#u8, 111#u8, 99#u8, 101#u8, 115#u8, 115#u8],
    [230#u8, 128#u8, 157#u8, 232#u8, 128#u8, 131#u8, 232#u8, 191#u8,
      135#u8, 231#u8, 168#u8, 139#u8]]

/-- `line` is a heading of reasoning. -/
def Heading (line : List U8) : Prop := ∃ nm ∈ names, HeadingOf line nm

/-- `line` is the start of a heading of reasoning. -/
def HeadingStart (line : List U8) : Prop := ∃ nm ∈ names, StartOf line nm

@[step]
theorem heading_spec (s : Slice U8) (from' to' : Usize)
    (hf : from'.val ≤ to'.val) (ht : to'.val ≤ s.length) :
    heading s from' to' ⦃ r => (r = true ↔ Heading (part s.val from'.val to'.val)) ⦄ := by
  unfold heading
  step*
  all_goals subst_vars
  all_goals simp_all [Heading, names, Array.make]

@[step]
theorem heading_start_spec (s : Slice U8) (from' to' : Usize)
    (hf : from'.val ≤ to'.val) (ht : to'.val ≤ s.length) :
    heading_start s from' to' ⦃ r => (r = true ↔ HeadingStart (part s.val from'.val to'.val)) ⦄ := by
  unfold heading_start
  step*
  all_goals subst_vars
  all_goals simp_all [HeadingStart, names, Array.make]

/-! ## The verdict -/

/-- `<think>`. -/
def think : List U8 := [60#u8, 116#u8, 104#u8, 105#u8, 110#u8, 107#u8, 62#u8]

/-- The first line of what is past the whitespace `y`, past what a heading
may open with. -/
def firstLine (y : List U8) : List U8 := (y.dropWhile isLead).takeWhile notNewline

open Classical in
/-- What `decide` makes of the content held back, `held`: as a list. -/
noncomputable def verdict (held : List U8) (ended : Bool) : Verdict :=
  let y := held.dropWhile isSpace
  if think <+: y then .Think
  else if ended = false ∧ y <+: think then .Wait
  else
    let z := y.dropWhile isLead
    let line := z.takeWhile notNewline
    let done := ended = true ∨ line.length < z.length
    if Heading line then (if done then .Aloud else .Wait)
    else if ¬done ∧ HeadingStart line then .Wait else .Answer

theorem part_takeWhile (P : U8 → Bool) (l : List U8) (f : Nat) :
    part l f (f + ((l.drop f).takeWhile P).length) = (l.drop f).takeWhile P := by
  simp only [part, Nat.add_sub_cancel_left]
  have := List.take_left' (l₁ := (l.drop f).takeWhile P) (l₂ := (l.drop f).dropWhile P) rfl
  rwa [List.takeWhile_append_dropWhile] at this

@[step]
theorem line_done_spec (ended : Bool) (e n : Usize) :
    line_done ended e n ⦃ r => (r = true ↔ ended = true ∨ e.val < n.val) ⦄ := by
  unfold line_done
  split <;> simp_all

theorem drop_prefix_iff (l pat : List U8) (n : Nat) :
    (pat.length ≤ l.length - n ∧ ∀ k < pat.length, l[n + k]! = pat[k]!) ↔ pat <+: l.drop n := by
  rw [prefix_iff_index]
  simp

theorem prefix_drop_iff (l pat : List U8) (n : Nat) :
    (l.length - n ≤ pat.length ∧ ∀ k < l.length - n, l[n + k]! = pat[k]!) ↔ l.drop n <+: pat := by
  rw [prefix_iff_index]
  simp only [List.length_drop, getElem!_drop']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hk => (h2 k hk).symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hk => (h2 k hk).symm⟩

theorem think_slice :
    (Array.make 7#usize [60#u8, 116#u8, 104#u8, 105#u8, 110#u8, 107#u8, 62#u8]).to_slice.val =
      think := by
  simp [Array.make, think]

open Classical in
/-- `verdict` in the terms `decide` works in: positions in `h`. -/
theorem verdict_eq (h : List U8) (ended : Bool) (n0 lead e : Nat)
    (h0 : n0 = (h.takeWhile isSpace).length)
    (h1 : lead = n0 + ((h.drop n0).takeWhile isLead).length)
    (h2 : e = lead + ((h.drop lead).takeWhile notNewline).length) (he : e ≤ h.length) :
    verdict h ended =
      if think.length ≤ h.length - n0 ∧ ∀ k < think.length, h[n0 + k]! = think[k]! then .Think
      else if ended = false ∧
          (h.length - n0 ≤ think.length ∧ ∀ k < h.length - n0, h[n0 + k]! = think[k]!) then .Wait
      else if Heading (part h lead e) then
        (if ended = true ∨ e < h.length then .Aloud else .Wait)
      else if ¬(ended = true ∨ e < h.length) ∧ HeadingStart (part h lead e) then .Wait
      else .Answer := by
  have hy : h.dropWhile isSpace = h.drop n0 := by rw [h0, drop_takeWhile]
  have hz : (h.drop n0).dropWhile isLead = h.drop lead := by
    rw [← drop_takeWhile, List.drop_drop, h1]
  have hline : (h.drop lead).takeWhile notNewline = part h lead e := by
    rw [h2, part_takeWhile]
  have hlen : (part h lead e).length < (h.drop lead).length ↔ e < h.length := by
    rw [part_length he, List.length_drop]
    have : lead ≤ e := h2 ▸ Nat.le_add_right _ _
    omega
  have hp1 := drop_prefix_iff h think n0
  have hp2 := prefix_drop_iff h think n0
  unfold verdict
  simp only [hy]
  simp only [hz]
  simp only [hline]
  simp only [hlen]
  simp only [← hp1, ← hp2]

@[step]
theorem decide_spec (held : Slice U8) (ended : Bool) :
    chat.think.decide held ended ⦃ v => v = verdict held.val ended ⦄ := by
  have hs := think_slice
  have hl1 := (List.takeWhile_prefix (p := isSpace) (l := held.val)).length_le
  have hl2 := (List.takeWhile_prefix (p := isLead)
    (l := held.val.drop (held.val.takeWhile isSpace).length)).length_le
  have hl3 := (List.takeWhile_prefix (p := notNewline)
    (l := held.val.drop ((held.val.takeWhile isSpace).length + ((held.val.drop
      (held.val.takeWhile isSpace).length).takeWhile isLead).length))).length_le
  simp only [List.length_drop] at hl2 hl3
  rw [verdict_eq held.val ended _ _ _ rfl rfl rfl (by scalar_tac)]
  unfold chat.think.decide
  step*
  all_goals simp only [Nat.zero_add, List.drop_zero] at start_post
  all_goals rw [← start_post]
  all_goals try rw [← lead_post]
  all_goals try rw [← end_post]
  all_goals subst_vars
  all_goals simp only [Slice.length, hs] at *
  all_goals clear start_post hl1 hl2 hl3
  all_goals try clear lead_post
  all_goals try clear end_post
  all_goals try simp only [Slice.len_val] at *
  all_goals split_ifs <;> grind

end AvouchVerify.Think
