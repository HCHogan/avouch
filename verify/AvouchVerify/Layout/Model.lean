import AvouchVerify.Step

/-!
# `layout` as a function of lists

`layoutN` is what `layout.rs`'s `layout` computes, over lists and
natural numbers: each Rust function returns what its list function gives,
as long as the blocks of all the items together fit a `usize`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open avouch

namespace AvouchVerify.Layout

abbrev Shape := messages.layout.Shape
abbrev End := messages.marks.End

/-- Where an item's last block went, in natural numbers. -/
inductive EndN where
  | sys (k : Nat)
  | msg (m k : Nat)
  deriving DecidableEq

def endN : End → EndN
  | .System k => .sys k.val
  | .Message m k => .msg m.val k.val

structure Msg where
  user : Bool
  items : List Nat
  blocks : Nat

def absM (m : messages.layout.Message) : Msg := ⟨m.user, m.items.val.map (·.val), m.blocks.val⟩

structure Lay where
  system : Nat
  msgs : List Msg
  ends : List (Option EndN)

def blk (s : Shape) : Nat := s.blocks.val

def lastN (ends : List (Option EndN)) : Option EndN := ends.getLast?.getD none

/-- Item `i`'s blocks put in the last message if it is the role's, or in a
new one. -/
def joinN (msgs : List Msg) (user : Bool) (i blocks : Nat) : List Msg :=
  match msgs.getLast? with
  | some m =>
    if m.user = user then msgs.dropLast ++ [{ m with items := m.items ++ [i], blocks := m.blocks + blocks }]
    else msgs ++ [⟨user, [i], blocks⟩]
  | none => [⟨user, [i], blocks⟩]

def lastBlocks (msgs : List Msg) : Nat := (msgs.getLast?.map (·.blocks)).getD 0

def placeN (msgs : List Msg) (ends : List (Option EndN)) (user : Bool) (i blocks : Nat) :
    Option EndN × List Msg :=
  if blocks = 0 then (lastN ends, msgs)
  else
    let msgs' := joinN msgs user i blocks
    (some (.msg (msgs'.length - 1) (lastBlocks msgs' - 1)), msgs')

def stepN (L : Lay) (s : Shape) (i : Nat) : Lay :=
  match s.role with
  | .System =>
    let system := L.system + blk s
    ⟨system, L.msgs, L.ends ++ [if system > 0 then some (.sys (system - 1)) else none]⟩
  | .User =>
    let p := placeN L.msgs L.ends true i (blk s)
    ⟨L.system, p.2, L.ends ++ [p.1]⟩
  | .Assistant =>
    let p := placeN L.msgs L.ends false i (blk s)
    ⟨L.system, p.2, L.ends ++ [p.1]⟩

def init : Lay := ⟨0, [], []⟩

/-- Where the blocks of `shapes` go. -/
def layoutN (shapes : List Shape) : Lay :=
  shapes.zipIdx.foldl (fun L p => stepN L p.1 p.2) init

/-! ## Sizes -/

def total (msgs : List Msg) : Nat := (msgs.map (·.blocks)).sum
def count (msgs : List Msg) : Nat := (msgs.map (·.items.length)).sum

theorem total_join (msgs : List Msg) (user : Bool) (i b : Nat) :
    total (joinN msgs user i b) = total msgs + b ∧ count (joinN msgs user i b) = count msgs + 1 := by
  unfold joinN
  rcases h : msgs.getLast? with _ | m
  · simp at h; subst h; simp [total, count]
  · have hm : msgs = msgs.dropLast ++ [m] := by
      rw [List.getLast?_eq_some_iff] at h
      obtain ⟨ys, rfl⟩ := h
      simp
    simp only
    split
    · conv => lhs; rw [hm]
      conv => rhs; rw [hm]
      simp [total, count]; omega
    · simp [total, count]

theorem size_step (L : Lay) (s : Shape) (i : Nat) :
    (stepN L s i).system + total (stepN L s i).msgs = L.system + total L.msgs + blk s ∧
    count (stepN L s i).msgs ≤ count L.msgs + 1 ∧
    (stepN L s i).msgs.length ≤ L.msgs.length + 1 ∧
    (stepN L s i).ends.length = L.ends.length + 1 := by
  have hj := total_join L.msgs
  unfold stepN placeN
  split <;> simp only
  · simp; omega
  all_goals
    split
    · simp_all
    · have := hj true i (blk s)
      have := hj false i (blk s)
      dsimp only
      refine ⟨by omega, by omega, ?_, by simp⟩
      unfold joinN
      split
      · split <;> simp
      · simp

theorem size_foldl (ps : List (Shape × Nat)) (L : Lay) :
    let L' := ps.foldl (fun L p => stepN L p.1 p.2) L
    L'.system + total L'.msgs = L.system + total L.msgs + (ps.map (blk ·.1)).sum ∧
    count L'.msgs ≤ count L.msgs + ps.length ∧
    L'.msgs.length ≤ L.msgs.length + ps.length ∧
    L'.ends.length = L.ends.length + ps.length := by
  induction ps generalizing L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    have := ih (stepN L p.1 p.2)
    have := size_step L p.1 p.2
    omega

theorem size_layout (l : List Shape) :
    (layoutN l).system + total (layoutN l).msgs = (l.map blk).sum ∧
    count (layoutN l).msgs ≤ l.length ∧ (layoutN l).msgs.length ≤ l.length ∧
    (layoutN l).ends.length = l.length := by
  have := size_foldl l.zipIdx init
  simp only [layoutN, List.length_zipIdx] at this ⊢
  have hm : (l.zipIdx.map (blk ·.1)) = l.map blk := by
    rw [show (fun x : Shape × Nat => blk x.1) = blk ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst]
  rw [hm] at this
  simpa [init, total, count] using this

/-! ## The Rust -/

def absE (ends : List (Option End)) : List (Option EndN) := ends.map (Option.map endN)

@[step]
theorem last_spec (ends : Slice (Option End)) :
    messages.layout.last ends ⦃ r => r.map endN = lastN (absE ends.val) ⦄ := by
  unfold messages.layout.last
  step*
  · have : ends.val = [] := by simp_all [Slice.length]
    simp [lastN, absE, this]
  · have hl : ends.val.length - 1 < ends.val.length := by
      have := i1_post1
      simp only [Slice.len_val, Slice.length] at this
      omega
    simp only [lastN, absE, List.getLast?_eq_getElem?, List.length_map, List.getElem?_map,
      List.getElem?_eq_getElem hl, r_post, Option.map_some, Option.getD_some]
    simp_all [Slice.length]

def absMs (msgs : alloc.vec.Vec messages.layout.Message) : List Msg := msgs.val.map absM

theorem le_total {msgs : List Msg} {m : Msg} (h : m ∈ msgs) : m.blocks ≤ total msgs := by
  unfold total
  exact List.le_sum_of_mem (List.mem_map_of_mem h)

theorem le_count {msgs : List Msg} {m : Msg} (h : m ∈ msgs) : m.items.length ≤ count msgs := by
  unfold count
  exact List.le_sum_of_mem (List.mem_map_of_mem h)

theorem blocks_le (msgs : List messages.layout.Message) (j : Nat) (h : j < msgs.length) :
    msgs[j].blocks.val ≤ total (msgs.map absM) :=
  le_total (m := absM msgs[j]) (List.mem_map_of_mem (List.getElem_mem h))

theorem items_le (msgs : List messages.layout.Message) (j : Nat) (h : j < msgs.length) :
    msgs[j].items.val.length ≤ count (msgs.map absM) := by
  have := le_count (m := absM msgs[j]) (msgs := msgs.map absM) (List.mem_map_of_mem (List.getElem_mem h))
  simpa [absM] using this

@[step]
theorem add_spec (m : messages.layout.Message) (i blocks : Usize)
    (hi : m.items.val.length < Usize.max) (hb : m.blocks.val + blocks.val ≤ Usize.max) :
    messages.layout.add m i blocks ⦃ r =>
      absM r = { absM m with items := (absM m).items ++ [i.val], blocks := (absM m).blocks + blocks.val } ⦄ := by
  unfold messages.layout.add
  step*
  simp_all [absM]

theorem set_last {α : Type} (l : List α) (h : l ≠ []) (x : α) :
    l.set (l.length - 1) x = l.dropLast ++ [x] := by
  conv => lhs; rw [← List.dropLast_append_getLast h]
  rw [List.set_append_right _ _ (by simp)]
  simp

theorem getLast_map (l : List messages.layout.Message) (h : 0 < l.length) :
    (l.map absM).getLast? = some (absM l[l.length - 1]) := by
  rw [List.getLast?_eq_getElem?]
  simp [List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)]

@[step]
theorem join_spec (msgs : alloc.vec.Vec messages.layout.Message) (user : Bool) (i blocks : Usize)
    (ht : total (absMs msgs) + blocks.val ≤ Usize.max) (hc : count (absMs msgs) < Usize.max)
    (hn : msgs.length < Usize.max) :
    messages.layout.join msgs user i blocks ⦃ r =>
      absMs r = joinN (absMs msgs) user i.val blocks.val ⦄ := by
  unfold messages.layout.join
  dsimp only
  split
  · step*
    · have := items_le msgs.val (msgs.val.length - 1) (by scalar_tac)
      simp only [absMs] at hc
      scalar_tac
    · have := blocks_le msgs.val (msgs.val.length - 1) (by scalar_tac)
      simp only [absMs] at ht
      scalar_tac
    · have hl : 0 < msgs.val.length := by scalar_tac
      have hi : (i1 : Usize).val = msgs.val.length - 1 := by scalar_tac
      have hu : msgs.val[msgs.val.length - 1].user = user := by
        simp only [← hi, ← m_post]; assumption
      have hne := List.ne_nil_of_length_pos hl
      simp only [absMs, index_mut_back_post, alloc.vec.Vec.set_val_eq, hi, set_last _ hne,
        List.map_append, List.map_dropLast, joinN, getLast_map _ hl, List.map_cons, List.map_nil]
      have hu' : (absM msgs.val[msgs.val.length - 1]).user = user := by simp [absM, hu]
      simp only [hu', ↓reduceIte]
      rw [m2_post, m1_post]
      simp only [hi, hu']
    · simp only [absMs, joinN, r_post, List.map_append]
      have hl : 0 < msgs.val.length := by scalar_tac
      rw [getLast_map _ hl]
      have hi : (i1 : Usize).val = msgs.val.length - 1 := by scalar_tac
      have hu : ¬msgs.val[msgs.val.length - 1].user = user := by
        simp only [← hi, ← m_post]; assumption
      simp [absM, hu, items_post]
  · step*
    have : msgs.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [absMs, joinN, r_post, items_post, this, absM]

theorem joinN_last (msgs : List Msg) (user : Bool) (i b : Nat) :
    joinN msgs user i b ≠ [] ∧ b ≤ lastBlocks (joinN msgs user i b) := by
  unfold joinN lastBlocks
  split
  · split <;> simp
  · simp

theorem lastBlocks_map (l : List messages.layout.Message) (h : 0 < l.length) :
    lastBlocks (l.map absM) = l[l.length - 1].blocks.val := by
  simp [lastBlocks, getLast_map l h, absM]

@[step]
theorem place_spec (msgs : alloc.vec.Vec messages.layout.Message) (ends : Slice (Option End))
    (user : Bool) (i blocks : Usize)
    (ht : total (absMs msgs) + blocks.val ≤ Usize.max) (hc : count (absMs msgs) < Usize.max)
    (hn : msgs.length < Usize.max) :
    messages.layout.place msgs ends user i blocks ⦃ r =>
      r.1.map endN = (placeN (absMs msgs) (absE ends.val) user i.val blocks.val).1 ∧
      absMs r.2 = (placeN (absMs msgs) (absE ends.val) user i.val blocks.val).2 ⦄ := by
  unfold messages.layout.place
  split
  · step*
    simp_all [placeN]
  · have hj := joinN_last (absMs msgs) user i.val blocks.val
    have hb : blocks.val ≠ 0 := fun h => ‹¬blocks = 0#usize› (by scalar_tac)
    step*
    · have : 0 < msgs1.val.length := by
        rw [← msgs1_post] at hj
        simpa [absMs, List.length_pos_iff] using hj.1
      scalar_tac
    · have hl : 0 < msgs1.val.length := by scalar_tac
      have := lastBlocks_map msgs1.val hl
      rw [← absMs, msgs1_post] at this
      have hm : m.val = msgs1.val.length - 1 := by scalar_tac
      rw [m1_post]
      simp only [hm]
      have := hj.2
      scalar_tac
    · have hl : 0 < msgs1.val.length := by scalar_tac
      have := lastBlocks_map msgs1.val hl
      rw [← absMs, msgs1_post] at this
      have hm : m.val = msgs1.val.length - 1 := by scalar_tac
      have hlen : (joinN (absMs msgs) user i.val blocks.val).length = msgs1.val.length := by
        rw [← msgs1_post]; simp [absMs]
      simp only [placeN, hb, ↓reduceIte, Option.map_some, endN, msgs1_post, hlen, this]
      simp only [i2_post, m1_post, hm]
      scalar_tac

@[simp]
theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem layoutN_snoc (l : List Shape) (s : Shape) :
    layoutN (l ++ [s]) = stepN (layoutN l) s l.length := by
  simp [layoutN, List.zipIdx_append, List.foldl_append]

theorem sum_take_le (l : List Nat) (n : Nat) : (l.take n).sum ≤ l.sum := by
  have := List.sum_append (l₁ := l.take n) (l₂ := l.drop n)
  rw [List.take_append_drop] at this
  omega

@[step]
theorem layout_loop_spec (shapes : Slice Shape) (system : Usize)
    (msgs : alloc.vec.Vec messages.layout.Message) (ends : alloc.vec.Vec (Option End)) (i : Usize)
    (hs : (shapes.val.map blk).sum ≤ Usize.max) (hi : i.val ≤ shapes.length)
    (h : system.val = (layoutN (shapes.val.take i.val)).system ∧
      absMs msgs = (layoutN (shapes.val.take i.val)).msgs ∧
      absE ends.val = (layoutN (shapes.val.take i.val)).ends) :
    messages.layout.layout_loop shapes system msgs ends i ⦃ r =>
      absMs r.1 = (layoutN shapes.val).msgs ∧ absE r.2.val = (layoutN shapes.val).ends ⦄ := by
  unfold messages.layout.layout_loop
  apply loop.spec_decr_nat
    (fun x : Usize × alloc.vec.Vec messages.layout.Message × alloc.vec.Vec (Option End) × Usize =>
      shapes.length - x.2.2.2.val)
    (fun x : Usize × alloc.vec.Vec messages.layout.Message × alloc.vec.Vec (Option End) × Usize =>
      x.2.2.2.val ≤ shapes.length ∧
      x.1.val = (layoutN (shapes.val.take x.2.2.2.val)).system ∧
      absMs x.2.1 = (layoutN (shapes.val.take x.2.2.2.val)).msgs ∧
      absE x.2.2.1.val = (layoutN (shapes.val.take x.2.2.2.val)).ends)
  · rintro ⟨sys, ms, es, j⟩ ⟨hj, hsys, hms, hes⟩
    simp only at hj hsys hms hes
    unfold messages.layout.layout_loop.body
    simp only
    split
    · have hjl : j.val < shapes.val.length := by scalar_tac
      have htake : shapes.val.take (j.val + 1) = shapes.val.take j.val ++ [shapes.val[j.val]] :=
        List.take_succ_eq_append_getElem hjl
      have hsz := size_layout (shapes.val.take j.val)
      have hsum : ((shapes.val.take (j.val + 1)).map blk).sum ≤ Usize.max :=
        le_trans (by rw [List.map_take]; exact sum_take_le _ _) hs
      rw [htake, List.map_append, List.sum_append] at hsum
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      have hlen : (shapes.val.take j.val).length = j.val := by simp; omega
      have e1 : sys.val + total (absMs ms) = ((shapes.val.take j.val).map blk).sum := by
        rw [hsys, hms]; exact hsz.1
      have e2 : count (absMs ms) ≤ j.val := by
        have := hsz.2.1; rw [← hms, hlen] at this; exact this
      have e3 : ms.val.length ≤ j.val := by
        have := hsz.2.2.1; rw [← hms, hlen] at this; simpa [absMs] using this
      have e4 : es.val.length = j.val := by
        have := hsz.2.2.2; rw [← hes, hlen] at this; simpa [absE] using this
      have hb : blk shapes.val[j.val] = shapes.val[j.val].blocks.val := rfl
      pstep
      all_goals
        refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩ <;>
        (rw [i2_post, htake, layoutN_snoc, hlen]
         subst s_post
         simp_all [stepN, absE, blk, endN])
    · simp only [WP.spec_ok]
      have hj' : j.val = shapes.val.length := by scalar_tac
      rw [hj', List.take_length] at hms hes
      exact ⟨hms, hes⟩
  · exact ⟨hi, h⟩

/-- `layout` gives what `layoutN` does, when the items' blocks together
fit a `usize`. -/
theorem layout_spec (shapes : Slice Shape) (hs : (shapes.val.map blk).sum ≤ Usize.max) :
    messages.layout.layout shapes ⦃ r =>
      absMs r.messages = (layoutN shapes.val).msgs ∧ absE r.ends.val = (layoutN shapes.val).ends ⦄ := by
  unfold messages.layout.layout
  step*
  simp [layoutN, init, absMs, absE]

end AvouchVerify.Layout
