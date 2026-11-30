import AvouchVerify.Layout.Model

/-!
# What the layout is

`layout_wf`: the layout of any items is `Wf`. Each message holds at least
one item, and no two in a row are of one role; the messages' items are, in
order, every item that isn't a system item and has a block, each in a
message of its role; a message holds as many blocks as its items have;
and each such item ends at its message's block that its own last block
is.
-/

open Aeneas Aeneas.Std
open avouch

namespace AvouchVerify.Layout

/-- Whose message an item's blocks go in: the user's, the assistant's, or
none for the system prompt. -/
def roleUser : messages.layout.Role → Option Bool
  | .System => none
  | .User => some true
  | .Assistant => some false

/-- Whether item `i` goes in a message: it isn't a system item and has a
block. -/
def placedB (l : List Shape) (i : Nat) : Bool :=
  match l[i]? with
  | some s => (roleUser s.role).isSome && 0 < blk s
  | none => false

/-- Item `i`'s blocks. -/
def bl (l : List Shape) (i : Nat) : Nat := (l[i]?.map blk).getD 0

/-- What a layout of `l` is. -/
structure Wf (l : List Shape) (L : Lay) : Prop where
  nonempty : ∀ m ∈ L.msgs, m.items ≠ []
  alternate : L.msgs.IsChain (fun a b => a.user ≠ b.user)
  order : (L.msgs.map (·.items)).flatten = (List.range l.length).filter (placedB l)
  role : ∀ m ∈ L.msgs, ∀ i ∈ m.items, l[i]?.bind (roleUser ·.role) = some m.user
  blocks : ∀ m ∈ L.msgs, m.blocks = (m.items.map (bl l)).sum
  ends_length : L.ends.length = l.length
  ends : ∀ i, placedB l i = true → ∃ (m : Nat) (h : m < L.msgs.length) (pre post : List Nat),
    L.msgs[m].items = pre ++ i :: post ∧
    L.ends[i]? = some (some (.msg m (((pre ++ [i]).map (bl l)).sum - 1)))

/-! ## Joining -/

theorem joinN_cases (M : List Msg) (u : Bool) (i b : Nat) :
    (∃ m, M = M.dropLast ++ [m] ∧ m.user = u ∧
      joinN M u i b = M.dropLast ++ [{ m with items := m.items ++ [i], blocks := m.blocks + b }]) ∨
    ((∀ m, M.getLast? = some m → m.user ≠ u) ∧ joinN M u i b = M ++ [⟨u, [i], b⟩]) := by
  unfold joinN
  rcases h : M.getLast? with _ | m
  · right; simp at h; subst h; simp
  · have hM : M = M.dropLast ++ [m] := by
      rw [List.getLast?_eq_some_iff] at h
      obtain ⟨ys, rfl⟩ := h
      simp
    simp only
    split
    · left; exact ⟨m, hM, ‹_›, rfl⟩
    · right; refine ⟨fun m' hm' => ?_, rfl⟩
      rw [Option.some_inj] at hm'
      subst hm'
      exact ‹_›

/-! ## Items before the last -/

theorem placedB_snoc (l : List Shape) (s : Shape) (i : Nat) (h : i < l.length) :
    placedB (l ++ [s]) i = placedB l i := by
  simp [placedB, List.getElem?_append_left h]

theorem bl_snoc (l : List Shape) (s : Shape) (i : Nat) (h : i < l.length) :
    bl (l ++ [s]) i = bl l i := by
  simp [bl, List.getElem?_append_left h]

theorem placedB_lt {l : List Shape} {i : Nat} (h : placedB l i = true) : i < l.length := by
  unfold placedB at h
  split at h
  · rename_i hs; exact (List.getElem?_eq_some_iff.mp hs).1
  · cases h

theorem items_lt {l : List Shape} {L : Lay} (w : Wf l L) {m : Msg} (hm : m ∈ L.msgs) {i : Nat}
    (hi : i ∈ m.items) : i < l.length := by
  have : i ∈ (L.msgs.map (·.items)).flatten := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hm, hi⟩
  rw [w.order, List.mem_filter, List.mem_range] at this
  exact this.1

theorem filter_snoc (l : List Shape) (s : Shape) :
    (List.range (l.length + 1)).filter (placedB (l ++ [s])) =
      (List.range l.length).filter (placedB l) ++
        (if placedB (l ++ [s]) l.length then [l.length] else []) := by
  rw [List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro x hx
    exact placedB_snoc l s x (List.mem_range.mp hx)
  · simp only [List.filter_cons, List.filter_nil]

theorem map_bl (l : List Shape) (s : Shape) (xs : List Nat) (h : ∀ x ∈ xs, x < l.length) :
    xs.map (bl (l ++ [s])) = xs.map (bl l) :=
  List.map_congr_left fun x hx => bl_snoc l s x (h x hx)

theorem role_snoc (l : List Shape) (s : Shape) (i : Nat) (h : i < l.length) :
    (l ++ [s])[i]?.bind (roleUser ·.role) = l[i]?.bind (roleUser ·.role) := by
  simp [List.getElem?_append_left h]

/-- An item that goes in no message keeps the layout `Wf`. -/
theorem wf_same {l : List Shape} {L : Lay} (w : Wf l L) (s : Shape) (sys : Nat) (e : Option EndN)
    (hp : placedB (l ++ [s]) l.length = false) :
    Wf (l ++ [s]) ⟨sys, L.msgs, L.ends ++ [e]⟩ where
  nonempty := w.nonempty
  alternate := w.alternate
  order := by
    simp only [List.length_append, List.length_singleton, filter_snoc, hp, w.order]
    simp
  role := fun m hm i hi => by
    rw [role_snoc l s i (items_lt w hm hi)]
    exact w.role m hm i hi
  blocks := fun m hm => by
    rw [map_bl l s _ (fun x hx => items_lt w hm hx)]
    exact w.blocks m hm
  ends_length := by simp [w.ends_length]
  ends := fun i hi => by
    have hlt : i < l.length := by
      have := placedB_lt hi
      simp at this
      rcases Nat.lt_or_eq_of_le this with h | h
      · exact h
      · subst h; rw [hp] at hi; cases hi
    rw [placedB_snoc l s i hlt] at hi
    obtain ⟨m, hm, pre, post, hit, he⟩ := w.ends i hi
    refine ⟨m, hm, pre, post, hit, ?_⟩
    have hin : ∀ x ∈ pre ++ [i], x < l.length := fun x hx =>
      items_lt w (List.getElem_mem hm) (by rw [hit]; simp at hx ⊢; tauto)
    rw [map_bl l s _ hin]
    rw [List.getElem?_append_left (by rw [w.ends_length]; exact hlt)]
    exact he

theorem snoc_facts (l : List Shape) (s : Shape) (u : Bool) (hu : roleUser s.role = some u)
    (hb : 0 < blk s) :
    placedB (l ++ [s]) l.length = true ∧ bl (l ++ [s]) l.length = blk s ∧
    (l ++ [s])[l.length]?.bind (roleUser ·.role) = some u := by
  simp [placedB, bl, hu, hb]

theorem lt_of_placed_snoc {l : List Shape} {s : Shape} {i : Nat} (hi : placedB (l ++ [s]) i = true)
    (hne : i ≠ l.length) : i < l.length := by
  have := placedB_lt hi
  simp at this
  omega

/-- An item that joins the last message keeps the layout `Wf`. -/
theorem wf_into {l : List Shape} {sys0 sys : Nat} {D : List Msg} {m : Msg} {E : List (Option EndN)}
    (w : Wf l ⟨sys0, D ++ [m], E⟩) (s : Shape) (hu : roleUser s.role = some m.user) (hb : 0 < blk s) :
    Wf (l ++ [s]) ⟨sys, D ++ [{ m with items := m.items ++ [l.length], blocks := m.blocks + blk s }],
      E ++ [some (.msg D.length (m.blocks + blk s - 1))]⟩ := by
  obtain ⟨hp, hbl, hr⟩ := snoc_facts l s m.user hu hb
  have hmD : ∀ x ∈ D, x ∈ D ++ [m] := fun x hx => List.mem_append_left _ hx
  have hmm : m ∈ D ++ [m] := by simp
  have hEl : E.length = l.length := w.ends_length
  have hmb : ((m.items ++ [l.length]).map (bl (l ++ [s]))).sum = m.blocks + blk s := by
    rw [List.map_append, List.sum_append, map_bl l s _ (fun x hx => items_lt w hmm hx),
      ← w.blocks m hmm]
    simp [hbl]
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact w.nonempty x (hmD x hx)
    · simp at hx; subst hx; simp
  · have := w.alternate
    rw [List.isChain_append] at this ⊢
    obtain ⟨c1, _, c3⟩ := this
    refine ⟨c1, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp at hy; subst hy
    exact c3 x hx m (by simp)
  · have := w.order
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil] at this ⊢
    rw [List.length_append, List.length_singleton, filter_snoc, hp, ← this]
    simp
  · intro x hx i hi
    rcases List.mem_append.mp hx with hx | hx
    · rw [role_snoc l s i (items_lt w (hmD x hx) hi)]
      exact w.role x (hmD x hx) i hi
    · simp at hx; subst hx
      rcases List.mem_append.mp hi with hi | hi
      · rw [role_snoc l s i (items_lt w hmm hi)]
        exact w.role m hmm i hi
      · simp at hi; subst hi; exact hr
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [map_bl l s _ (fun y hy => items_lt w (hmD x hx) hy)]
      exact w.blocks x (hmD x hx)
    · simp at hx; subst hx
      exact hmb.symm
  · simp [hEl]
  · intro i hi
    by_cases hin : i = l.length
    · subst hin
      refine ⟨D.length, by simp, m.items, [], by simp, ?_⟩
      rw [List.getElem?_append_right (by omega), hEl, Nat.sub_self, hmb]
      rfl
    · have hlt := lt_of_placed_snoc hi hin
      rw [placedB_snoc l s i hlt] at hi
      obtain ⟨k, hk, pre, post, hit, he⟩ := w.ends i hi
      have hin' : ∀ x ∈ pre ++ [i], x < l.length := fun x hx =>
        items_lt w (List.getElem_mem hk) (by rw [hit]; simp at hx ⊢; tauto)
      have he' : (E ++ [some (EndN.msg D.length (m.blocks + blk s - 1))])[i]? = E[i]? :=
        List.getElem?_append_left (by omega)
      by_cases hkD : k < D.length
      · refine ⟨k, by simp; omega, pre, post, ?_, ?_⟩
        · rw [List.getElem_append_left hkD]
          rw [List.getElem_append_left hkD] at hit
          exact hit
        · rw [he', map_bl l s _ hin']
          exact he
      · have hkD' : k = D.length := by simp at hk; omega
        subst hkD'
        refine ⟨D.length, by simp, pre, post ++ [l.length], ?_, ?_⟩
        · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_cons_zero] at hit
          rw [hit]
          simp
        · rw [he', map_bl l s _ hin']
          exact he

/-- An item that starts a message keeps the layout `Wf`. -/
theorem wf_new {l : List Shape} {sys0 sys : Nat} {M : List Msg} {E : List (Option EndN)}
    (w : Wf l ⟨sys0, M, E⟩) (s : Shape) (u : Bool) (hu : roleUser s.role = some u) (hb : 0 < blk s)
    (hl : ∀ x ∈ M.getLast?, x.user ≠ u) :
    Wf (l ++ [s]) ⟨sys, M ++ [⟨u, [l.length], blk s⟩], E ++ [some (.msg M.length (blk s - 1))]⟩ := by
  obtain ⟨hp, hbl, hr⟩ := snoc_facts l s u hu hb
  have hEl : E.length = l.length := w.ends_length
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact w.nonempty x hx
    · simp at hx; subst hx; simp
  · rw [List.isChain_append]
    refine ⟨w.alternate, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp at hy; subst hy
    exact hl x hx
  · have := w.order
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil] at this ⊢
    rw [List.length_append, List.length_singleton, filter_snoc, hp, ← this]
    simp
  · intro x hx i hi
    rcases List.mem_append.mp hx with hx | hx
    · rw [role_snoc l s i (items_lt w hx hi)]
      exact w.role x hx i hi
    · simp at hx; subst hx
      simp at hi; subst hi; exact hr
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [map_bl l s _ (fun y hy => items_lt w hx hy)]
      exact w.blocks x hx
    · simp at hx; subst hx
      simp [hbl]
  · simp [hEl]
  · intro i hi
    by_cases hin : i = l.length
    · subst hin
      refine ⟨M.length, by simp, [], [], by simp, ?_⟩
      rw [List.getElem?_append_right (by omega), hEl, Nat.sub_self]
      simp [hbl]
    · have hlt := lt_of_placed_snoc hi hin
      rw [placedB_snoc l s i hlt] at hi
      obtain ⟨k, hk, pre, post, hit, he⟩ := w.ends i hi
      have hin' : ∀ x ∈ pre ++ [i], x < l.length := fun x hx =>
        items_lt w (List.getElem_mem hk) (by rw [hit]; simp at hx ⊢; tauto)
      refine ⟨k, by simp at hk ⊢; omega, pre, post, ?_, ?_⟩
      · rw [List.getElem_append_left hk]
        exact hit
      · rw [List.getElem?_append_left (by omega), map_bl l s _ hin']
        exact he

theorem lastBlocks_snoc (D : List Msg) (x : Msg) : lastBlocks (D ++ [x]) = x.blocks := by
  simp [lastBlocks]

/-- Each item keeps the layout `Wf`. -/
theorem wf_step {l : List Shape} {L : Lay} (w : Wf l L) (s : Shape) :
    Wf (l ++ [s]) (stepN L s l.length) := by
  obtain ⟨sys0, M, E⟩ := L
  unfold stepN
  split
  · exact wf_same w s _ _ (by simp [placedB, roleUser, *])
  all_goals
    rename_i hrole
    unfold placeN
    by_cases hb : blk s = 0
    · simp only [hb, ↓reduceIte]
      exact wf_same w s _ _ (by simp [placedB, hb])
    · simp only [hb, ↓reduceIte]
      rcases joinN_cases M _ l.length (blk s) with ⟨m, hM, hu, hj⟩ | ⟨hl, hj⟩
      · rw [hj]
        rw [hM] at w
        have := wf_into (sys := sys0) w s (by simp [roleUser, hrole, hu]) (by omega)
        simpa [lastBlocks_snoc] using this
      · rw [hj]
        have := wf_new (sys := sys0) w s _ (by simp [roleUser, hrole]) (by omega) hl
        simpa [lastBlocks] using this

/-- The layout of any items is `Wf`. -/
theorem layout_wf (l : List Shape) : Wf l (layoutN l) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [layoutN, init], by simp [layoutN, init], by simp [layoutN, init],
      by simp [layoutN, init], by simp [layoutN, init], by simp [layoutN, init], fun i hi => ?_⟩
    simp [placedB] at hi
  | append_singleton l s ih =>
    rw [layoutN_snoc]
    exact wf_step ih s

end AvouchVerify.Layout
