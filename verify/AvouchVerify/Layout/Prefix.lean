import AvouchVerify.Layout.Model

/-!
# What appending items keeps

`prefix_spec`: the layout of `p ++ x` keeps that of `p`. Each message of
`p`'s but its last is unchanged; its last keeps its role and items, and
may take more; each item of `p`'s ends where it did; and the system
prompt keeps its blocks, and takes no more unless `x` has a system item
with a block. So a request whose items go on from another's is that
request's prompt and then more, but for the cache marks.
-/

open Aeneas Aeneas.Std
open avouch

namespace AvouchVerify.Layout

/-- `b` is `a`, with perhaps more items. -/
def Extends (a b : Msg) : Prop := b.user = a.user ∧ a.items <+: b.items ∧ a.blocks ≤ b.blocks

theorem Extends.refl (a : Msg) : Extends a a := ⟨rfl, List.prefix_refl _, le_refl _⟩

theorem Extends.trans {a b c : Msg} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  ⟨h2.1.trans h1.1, h1.2.1.trans h2.2.1, le_trans h1.2.2 h2.2.2⟩

/-- The messages `M'` are `M`'s, the last perhaps with more items, and then
perhaps more messages. -/
def Grows (M M' : List Msg) : Prop :=
  M.length ≤ M'.length ∧
  (∀ k (h : k + 1 < M.length), M'[k]? = some M[k]) ∧
  (∀ k (h : k + 1 = M.length), ∃ b, M'[k]? = some b ∧ Extends M[k] b)

theorem Grows.refl (M : List Msg) : Grows M M :=
  ⟨le_refl _, fun k h => by simp [List.getElem?_eq_getElem (by omega : k < M.length)],
    fun k h => ⟨M[k], by simp [List.getElem?_eq_getElem (by omega : k < M.length)], Extends.refl _⟩⟩

theorem Grows.trans {A B C : List Msg} (h1 : Grows A B) (h2 : Grows B C) : Grows A C := by
  obtain ⟨l1, u1, e1⟩ := h1
  obtain ⟨l2, u2, e2⟩ := h2
  refine ⟨le_trans l1 l2, fun k hk => ?_, fun k hk => ?_⟩
  · have hb : B[k]? = some A[k] := u1 k hk
    have hkb : k < B.length := by omega
    rw [List.getElem?_eq_getElem hkb] at hb
    have := u2 k (by omega)
    rw [this]
    simpa using hb
  · obtain ⟨b, hb, hab⟩ := e1 k hk
    have hkb : k < B.length := by omega
    rw [List.getElem?_eq_getElem hkb, Option.some_inj] at hb
    subst hb
    by_cases hlast : k + 1 < B.length
    · exact ⟨B[k], u2 k hlast, hab⟩
    · obtain ⟨c, hc, hbc⟩ := e2 k (by omega)
      exact ⟨c, hc, hab.trans hbc⟩

theorem grows_join (M : List Msg) (user : Bool) (i b : Nat) : Grows M (joinN M user i b) := by
  unfold joinN
  rcases h : M.getLast? with _ | m
  · simp at h; subst h; exact ⟨by simp, fun k h => by simp at h, fun k h => by simp at h⟩
  · have hM : M = M.dropLast ++ [m] := by
      rw [List.getLast?_eq_some_iff] at h
      obtain ⟨ys, rfl⟩ := h
      simp
    have hlen : M.length = M.dropLast.length + 1 := by
      conv => lhs; rw [hM]
      simp
    simp only
    split
    · refine ⟨by simp; omega, fun k hk => ?_, fun k hk => ?_⟩
      · have hk' : k < M.dropLast.length := by omega
        rw [List.getElem?_append_left hk', List.getElem?_eq_getElem hk', List.getElem_dropLast]
      · have hk' : k = M.dropLast.length := by omega
        subst hk'
        refine ⟨{ m with items := m.items ++ [i], blocks := m.blocks + b }, by simp, ?_⟩
        have hm : M[M.dropLast.length] = m := by
          have := congrArg (·[M.dropLast.length]?) hM
          simp only [List.getElem?_append_right (le_refl _), Nat.sub_self] at this
          rw [List.getElem?_eq_getElem (by omega)] at this
          simpa using this
        rw [hm]
        exact ⟨rfl, List.prefix_append _ _, by simp⟩
    · refine ⟨by simp, fun k hk => ?_, fun k hk => ?_⟩
      · rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      · refine ⟨M[k], ?_, Extends.refl _⟩
        rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]

/-- `B` is what `A` comes to with more items. -/
def Ext (A B : Lay) : Prop := Grows A.msgs B.msgs ∧ A.ends <+: B.ends ∧ A.system ≤ B.system

/-- A system item with a block. -/
def SystemBlock (s : Shape) : Prop := s.role = .System ∧ 0 < blk s

theorem ext_step {A B : Lay} (h : Ext A B) (s : Shape) (i : Nat) :
    Ext A (stepN B s i) ∧ (¬SystemBlock s → (stepN B s i).system = B.system) := by
  obtain ⟨hg, he, hs⟩ := h
  unfold stepN placeN
  split
  · refine ⟨⟨hg, he.trans (List.prefix_append _ _), by dsimp only; omega⟩, fun hn => ?_⟩
    simp only
    have : blk s = 0 := by
      by_contra hb
      exact hn ⟨‹_›, by omega⟩
    omega
  all_goals
    refine ⟨⟨?_, he.trans (List.prefix_append _ _), hs⟩, fun _ => rfl⟩
    split
    · exact hg
    · exact hg.trans (grows_join _ _ _ _)

theorem ext_foldl (ps : List (Shape × Nat)) {A B : Lay} (h : Ext A B) :
    Ext A (ps.foldl (fun L p => stepN L p.1 p.2) B) ∧
    ((∀ p ∈ ps, ¬SystemBlock p.1) → (ps.foldl (fun L p => stepN L p.1 p.2) B).system = B.system) := by
  induction ps generalizing B with
  | nil => exact ⟨h, fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := ext_step h p.1 p.2
    obtain ⟨i1, i2⟩ := ih h1
    refine ⟨i1, fun hn => ?_⟩
    rw [List.foldl_cons, i2 (fun q hq => hn q (List.mem_cons_of_mem _ hq)), h2 (hn p (by simp))]

/-- Appending items keeps what was laid out. -/
theorem prefix_spec (p x : List Shape) :
    Grows (layoutN p).msgs (layoutN (p ++ x)).msgs ∧
    (layoutN p).ends <+: (layoutN (p ++ x)).ends ∧
    (layoutN p).system ≤ (layoutN (p ++ x)).system ∧
    ((∀ s ∈ x, ¬SystemBlock s) → (layoutN (p ++ x)).system = (layoutN p).system) := by
  have hx : layoutN (p ++ x) = (x.zipIdx p.length).foldl (fun L p => stepN L p.1 p.2) (layoutN p) := by
    simp [layoutN, List.zipIdx_append, List.foldl_append]
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ext_foldl (x.zipIdx p.length)
    (⟨Grows.refl _, List.prefix_refl _, le_refl _⟩ : Ext (layoutN p) (layoutN p))
  rw [hx]
  refine ⟨h1, h2, h3, fun hn => h4 fun q hq => ?_⟩
  have := List.fst_mem_of_mem_zipIdx hq
  exact hn _ this

end AvouchVerify.Layout
