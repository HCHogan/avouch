import AvouchVerify.Step

/-!
# Messages' cache marks

`marks_spec`: for any breakpoints over any request, `marks` returns, with
neither a panic nor a loop, and what it returns is `Outcome`:

- the marks, when every breakpoint is after an item the request has: one
  on each block a breakpoint ends at and on no other, kept for an hour
  where one of its breakpoints asks for an hour and only there, at most
  four, and none kept for five minutes before one kept for an hour, in the
  prompt's order (`before_spec`);
- or a refusal, each only when the API would refuse: a breakpoint after an
  item the request hasn't, more than four blocks to mark, or a block
  marked for five minutes before one marked for an hour.
-/

open Aeneas Aeneas.Std Result ControlFlow
open avouch messages.marks

namespace AvouchVerify

deriving instance DecidableEq for End

/-- The order of blocks in a prompt: the system prompt's, then each
message's, block by block. -/
def Precedes : End → End → Prop
  | .System x, .System y => x.val < y.val
  | .System _, .Message _ _ => True
  | .Message _ _, .System _ => False
  | .Message m i, .Message n j => m.val < n.val ∨ (m.val = n.val ∧ i.val < j.val)

@[step]
theorem same_spec (a b : End) : same a b ⦃ r => r = decide (a = b) ⦄ := by
  unfold same
  cases a <;> cases b <;> simp
  · split_ifs <;> simp_all

@[step]
theorem before_spec (a b : End) : before a b ⦃ r => (r = true ↔ Precedes a b) ⦄ := by
  unfold before
  cases a <;> cases b <;> simp [Precedes]
  · split_ifs <;> simp_all

@[step]
theorem is_hour_spec (ttl : request.Ttl) : is_hour ttl ⦃ r => (r = true ↔ ttl = .Hour) ⦄ := by
  unfold is_hour
  cases ttl <;> simp

/-- Looking for a mark on `e`: what was looked at before `j` isn't on it,
and if one is found, it is at `j`. -/
@[step]
theorem find_spec (marks : alloc.vec.Vec Mark) (e : End) (j : Usize) (found : Bool)
    (hj : j.val ≤ marks.length)
    (hf : found = true → ∃ m, marks.val[j.val]? = some m ∧ m.end = e)
    (hb : ∀ k < j.val, ∀ m, marks.val[k]? = some m → m.end ≠ e) :
    marks_loop0_loop0 marks e j found ⦃ r =>
      (r.2 = true → ∃ m, marks.val[r.1.val]? = some m ∧ m.end = e) ∧
      (r.2 = false → ∀ m ∈ marks.val, m.end ≠ e) ⦄ := by
  unfold marks_loop0_loop0
  apply loop.spec_decr_nat
    (fun x : Usize × Bool => 2 * (marks.length - x.1.val) + (!x.2).toNat)
    (fun x : Usize × Bool => x.1.val ≤ marks.length ∧
      (x.2 = true → ∃ m, marks.val[x.1.val]? = some m ∧ m.end = e) ∧
      (∀ k < x.1.val, ∀ m, marks.val[k]? = some m → m.end ≠ e))
  · rintro ⟨j, found⟩ ⟨hj, hf, hb⟩
    unfold marks_loop0_loop0.body
    step*
    · -- found here
      simp only at hj hf hb
      have hjl : j.val < marks.length := by scalar_tac
      subst m_post
      refine ⟨hj, fun _ => ⟨_, List.getElem?_eq_getElem hjl, ?_⟩, hb, by simp⟩
      simpa [b_post] using ‹b = true›
    · -- not here: on to the next
      simp only at hj hf hb
      have hjl : j.val < marks.length := by scalar_tac
      subst m_post
      refine ⟨by scalar_tac, by simp, fun k hk m' hm' => ?_, by simp; scalar_tac⟩
      by_cases hkj : k < j.val
      · exact hb k hkj m' hm'
      · have : k = j.val := by scalar_tac
        subst this
        rw [List.getElem?_eq_getElem hjl] at hm'
        cases hm'
        simpa [b_post] using ‹¬b = true›
    · -- looked at all
      simp only at hj hf hb
      refine ⟨by simp, fun _ m' hm' => ?_⟩
      obtain ⟨k, hk, hkm⟩ := List.getElem_of_mem hm'
      exact hb k (by scalar_tac) m' (by rw [List.getElem?_eq_getElem hk, hkm])
  · exact ⟨hj, hf, hb⟩

/-- A mark kept for five minutes before one kept for an hour, which the
API refuses. -/
def HourAfterShort (a b : Mark) : Prop :=
  a.hour = false ∧ b.hour = true ∧ Precedes a.end b.end

/-- Of the marks at `k` and `l`, the first isn't a five-minute mark
before an hour-long second. -/
def Fine (marks : List Mark) (k l : Nat) : Prop :=
  ∀ a b, marks[k]? = some a → marks[l]? = some b → ¬HourAfterShort a b

/-- What is known up to `j`, and of `j` itself, is known up to `j + 1`. -/
theorem fine_extend {ms : List Mark} {i : Nat} {j j1 : Usize} (hj1 : j1.val = j.val + 1)
    (hprev : ∀ l < j.val, Fine ms i l) (hthis : Fine ms i j.val) :
    ∀ l < j1.val, Fine ms i l := by
  intro l hl
  by_cases h : l < j.val
  · exact hprev l h
  · have : l = j.val := by scalar_tac
    subst this
    exact hthis

/-- `Fine` of two marks by their contents. -/
theorem fine_of {ms : List Mark} {i j : Nat} (hi : i < ms.length) (hj : j < ms.length)
    (h : ¬HourAfterShort ms[i] ms[j]) : Fine ms i j := by
  intro a b ha hb
  rw [List.getElem?_eq_getElem hi] at ha
  rw [List.getElem?_eq_getElem hj] at hb
  cases ha
  cases hb
  exact h

/-- The marks at `k` and `l` are a five-minute one before an hour-long one. -/
def Bad (marks : List Mark) (k l : Nat) : Prop :=
  ∃ a b, marks[k]? = some a ∧ marks[l]? = some b ∧ HourAfterShort a b

@[step]
theorem hour_after_short_inner_spec (marks : Slice Mark) (found : Bool) (i j : Usize)
    (hi : i.val < marks.length) (hj : j.val ≤ marks.length)
    (hf : found = false → ∀ l < j.val, Fine marks.val i.val l)
    (ht : found = true → ∃ l < marks.length, Bad marks.val i.val l) :
    hour_after_short_loop0_loop0 marks found i j ⦃ r =>
      (r = false → ∀ l < marks.length, Fine marks.val i.val l) ∧
      (r = true → ∃ l < marks.length, Bad marks.val i.val l) ⦄ := by
  unfold hour_after_short_loop0_loop0
  apply loop.spec_decr_nat
    (fun x : Bool × Usize => marks.length - x.2.val)
    (fun x : Bool × Usize => x.2.val ≤ marks.length ∧
      (x.1 = false → ∀ l < x.2.val, Fine marks.val i.val l) ∧
      (x.1 = true → ∃ l < marks.length, Bad marks.val i.val l))
  · rintro ⟨found, j⟩ ⟨hj, hf, ht⟩
    unfold hour_after_short_loop0_loop0.body
    pstep
    · -- an hour-long first mark: nothing after it is a problem
      simp only at hj hf
      have hm : m.hour = true := by assumption
      have hjl : j.val < marks.length := by scalar_tac
      refine ⟨by scalar_tac, fun _ => fine_extend j1_post (hf (by simpa using ‹¬found = true›))
        (fine_of hi hjl ?_), by simp, by scalar_tac⟩
      subst m_post
      simp [HourAfterShort, hm]
    · -- a five-minute first mark and an hour-long second: a problem if the
      -- first precedes
      simp only at hj hf
      have hm : m.hour = false := by simpa using ‹¬m.hour = true›
      have hx : x.hour = true := by assumption
      have hjl : j.val < marks.length := by scalar_tac
      refine ⟨by scalar_tac, fun h1 => fine_extend j1_post (hf (by simpa using ‹¬found = true›))
        (fine_of hi hjl ?_), fun h1 => ⟨j.val, hjl, m, x, ?_, ?_, hm, hx, found1_post.mp h1⟩,
        by scalar_tac⟩
      · subst m_post x_post
        simp only [HourAfterShort, not_and]
        intro _ _ hp
        simp_all
      · rw [m_post]
        exact List.getElem?_eq_getElem hi
      · rw [x_post]
        exact List.getElem?_eq_getElem hjl
    · -- a five-minute second mark: no problem
      simp only at hj hf
      have hx : x.hour = false := by simpa using ‹¬x.hour = true›
      have hjl : j.val < marks.length := by scalar_tac
      refine ⟨by scalar_tac, fun _ => fine_extend j1_post (hf (by simpa using ‹¬found = true›))
        (fine_of hi hjl ?_), by simp, by scalar_tac⟩
      subst m_post x_post
      simp [HourAfterShort, hx]
  · exact ⟨hj, hf, ht⟩

theorem hour_after_short_outer_spec (marks : Slice Mark) (found : Bool) (i : Usize)
    (hi : i.val ≤ marks.length)
    (hf : found = false → ∀ k < i.val, ∀ l < marks.length, Fine marks.val k l)
    (ht : found = true → ∃ k < marks.length, ∃ l < marks.length, Bad marks.val k l) :
    hour_after_short_loop0 marks found i ⦃ r =>
      (r = false → ∀ k < marks.length, ∀ l < marks.length, Fine marks.val k l) ∧
      (r = true → ∃ k < marks.length, ∃ l < marks.length, Bad marks.val k l) ⦄ := by
  unfold hour_after_short_loop0
  apply loop.spec_decr_nat
    (fun x : Bool × Usize => marks.length - x.2.val)
    (fun x : Bool × Usize => x.2.val ≤ marks.length ∧
      (x.1 = false → ∀ k < x.2.val, ∀ l < marks.length, Fine marks.val k l) ∧
      (x.1 = true → ∃ k < marks.length, ∃ l < marks.length, Bad marks.val k l))
  · rintro ⟨found, i⟩ ⟨hi, hf, ht⟩
    unfold hour_after_short_loop0.body
    pstep
    simp only at hi hf
    have hil : i.val < marks.length := by scalar_tac
    refine ⟨by scalar_tac, fun h1 k hk => ?_, fun h1 => ?_, by scalar_tac⟩
    · by_cases hki : k < i.val
      · exact hf (by simpa using ‹¬found = true›) k hki
      · have : k = i.val := by scalar_tac
        subst this
        exact found1_post h1
    · obtain ⟨l, hl, hb⟩ := found1_post1 h1
      exact ⟨i.val, hil, l, hl, hb⟩
  · exact ⟨hi, hf, ht⟩

/-- `hour_after_short` says whether some mark kept for five minutes comes
before one kept for an hour. -/
@[step]
theorem hour_after_short_spec (marks : Slice Mark) :
    hour_after_short marks ⦃ r =>
      (r = false → ∀ k < marks.length, ∀ l < marks.length, Fine marks.val k l) ∧
      (r = true → ∃ k < marks.length, ∃ l < marks.length, Bad marks.val k l) ⦄ := by
  unfold hour_after_short
  exact hour_after_short_outer_spec marks false 0#usize (by simp) (by simp) (by simp)

/-! ## The marks the breakpoints make -/

/-- The breakpoint `b` ends at the block `e`. -/
def EndsAt (ends : List (Option End)) (b : request.Breakpoint) (e : End) : Prop :=
  ends[b.after.val]? = some (some e)

/-- `ms` are the marks the breakpoints `bs` make: one a block, on the
blocks they end at and no other, kept for an hour where one of them asks
for an hour and only there, and no more of them than breakpoints. -/
def Placed (ends : List (Option End)) (bs : List request.Breakpoint) (ms : List Mark) : Prop :=
  (ms.map (·.end)).Nodup ∧
  (∀ b ∈ bs, ∀ e, EndsAt ends b e → ∃ m ∈ ms, m.end = e ∧ (b.ttl = .Hour → m.hour = true)) ∧
  (∀ m ∈ ms, ∃ b ∈ bs, EndsAt ends b m.end) ∧
  (∀ m ∈ ms, m.hour = true → ∃ b ∈ bs, EndsAt ends b m.end ∧ b.ttl = .Hour) ∧
  ms.length ≤ bs.length

theorem placed_nil (ends : List (Option End)) : Placed ends [] [] := by
  simp [Placed]

/-- A breakpoint that ends at no block changes nothing. -/
theorem placed_skip {ends : List (Option End)} {bs : List request.Breakpoint} {ms : List Mark}
    {b : request.Breakpoint} (h : Placed ends bs ms) (hb : ∀ e, ¬EndsAt ends b e) :
    Placed ends (bs ++ [b]) ms := by
  obtain ⟨hn, hc, hs, hh, hl⟩ := h
  refine ⟨hn, ?_, ?_, ?_, by simp; scalar_tac⟩
  · intro b' hb' e he
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · exact hc b' hb' e he
    · exact absurd he (hb e)
  · intro m hm
    obtain ⟨b', hb', he⟩ := hs m hm
    exact ⟨b', by simp [hb'], he⟩
  · intro m hm hmh
    obtain ⟨b', hb', he, ht⟩ := hh m hm hmh
    exact ⟨b', by simp [hb'], he, ht⟩

/-- A breakpoint at a block no mark is on yet adds a mark there. -/
theorem placed_push {ends : List (Option End)} {bs : List request.Breakpoint} {ms : List Mark}
    {b : request.Breakpoint} {e : End} {hour : Bool} (h : Placed ends bs ms)
    (hnew : ∀ m ∈ ms, m.end ≠ e) (he : EndsAt ends b e) (hhour : hour = true ↔ b.ttl = .Hour) :
    Placed ends (bs ++ [b]) (ms ++ [{ «end» := e, hour := hour }]) := by
  obtain ⟨hn, hc, hs, hh, hl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, by simp; scalar_tac⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
    intro a ha c hc hac
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_singleton] at hc
    subst hc
    exact hnew m hm hac
  · intro b' hb' e' he'
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · obtain ⟨m, hm, hme, hmh⟩ := hc b' hb' e' he'
      exact ⟨m, by simp [hm], hme, hmh⟩
    · have : e' = e := by
        unfold EndsAt at he he'
        rw [he] at he'
        simpa using he'.symm
      subst this
      exact ⟨{ «end» := e', hour := hour }, by simp, rfl, fun ht => hhour.mpr ht⟩
  · intro m hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · obtain ⟨b', hb', he'⟩ := hs m hm
      exact ⟨b', by simp [hb'], he'⟩
    · exact ⟨b, by simp, he⟩
  · intro m hm hmh
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · obtain ⟨b', hb', he', ht⟩ := hh m hm hmh
      exact ⟨b', by simp [hb'], he', ht⟩
    · exact ⟨b, by simp, he, hhour.mp hmh⟩

/-- A breakpoint at a block with a mark on it already keeps that mark,
for an hour if either asks for an hour. -/
theorem placed_merge {ends : List (Option End)} {bs : List request.Breakpoint} {ms : List Mark}
    {b : request.Breakpoint} {e : End} {hour : Bool} {j : Nat} {m : Mark}
    (h : Placed ends bs ms) (hj : ms[j]? = some m) (hme : m.end = e) (he : EndsAt ends b e)
    (hhour : hour = true ↔ b.ttl = .Hour) :
    Placed ends (bs ++ [b]) (ms.set j { m with hour := m.hour || hour }) := by
  obtain ⟨hn, hc, hs, hh, hl⟩ := h
  have hjl : j < ms.length := by
    by_contra hc'
    simp [List.getElem?_eq_none (by scalar_tac : ms.length ≤ j)] at hj
  have hnew : (ms.set j { m with hour := m.hour || hour })[j]? =
      some { m with hour := m.hour || hour } := by
    simp [List.getElem?_set_self hjl]
  -- What is at another place is as it was.
  have hother : ∀ k ≠ j, (ms.set j { m with hour := m.hour || hour })[k]? = ms[k]? := by
    intro k hk
    exact List.getElem?_set_ne (Ne.symm hk)
  have hin : ∀ x, x ∈ ms.set j { m with hour := m.hour || hour } →
      x ∈ ms ∨ x = { m with hour := m.hour || hour } := fun x hx =>
    List.mem_or_eq_of_mem_set hx
  have hm : m ∈ ms := List.mem_of_getElem? hj
  refine ⟨?_, ?_, ?_, ?_, by simp; scalar_tac⟩
  · -- the blocks are the same blocks
    have : (ms.set j { m with hour := m.hour || hour }).map (·.end) = ms.map (·.end) := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k = j
      · subst hk
        rw [List.getElem?_map, hnew, List.getElem?_map, hj]
        rfl
      · rw [List.getElem?_map, hother k hk, List.getElem?_map]
    rw [this]
    exact hn
  · intro b' hb' e' he'
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · obtain ⟨m0, hm0, hm0e, hm0h⟩ := hc b' hb' e' he'
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm0
      by_cases hkj : k = j
      · subst hkj
        rw [hj] at hk
        cases hk
        refine ⟨_, List.mem_of_getElem? hnew, hm0e, fun ht => ?_⟩
        simp [hm0h ht]
      · exact ⟨m0, List.mem_of_getElem? (by rw [hother k hkj]; exact hk), hm0e, hm0h⟩
    · have : e' = e := by
        unfold EndsAt at he he'
        rw [he] at he'
        simpa using he'.symm
      subst this
      refine ⟨_, List.mem_of_getElem? hnew, hme, fun ht => ?_⟩
      simp [hhour.mpr ht]
  · intro x hx
    rcases hin x hx with hx | rfl
    · obtain ⟨b', hb', he'⟩ := hs x hx
      exact ⟨b', by simp [hb'], he'⟩
    · obtain ⟨b', hb', he'⟩ := hs m hm
      exact ⟨b', by simp [hb'], he'⟩
  · intro x hx hxh
    rcases hin x hx with hx | rfl
    · obtain ⟨b', hb', he', ht⟩ := hh x hx hxh
      exact ⟨b', by simp [hb'], he', ht⟩
    · by_cases hmh : m.hour = true
      · obtain ⟨b', hb', he', ht⟩ := hh m hm hmh
        exact ⟨b', by simp [hb'], he', ht⟩
      · have : hour = true := by simpa [hmh] using hxh
        exact ⟨b, by simp, by simpa [hme] using he, hhour.mp this⟩

/-- Where `marks` has got to after the breakpoints `bs`: marks placed for
them all, every one after an item the request has; or one that isn't,
`a`, which ends it. -/
def Reached (ends : List (Option End)) (bs : List request.Breakpoint) :
    alloc.vec.Vec Mark × Option Usize → Prop
  | (ms, none) => (∀ b ∈ bs, b.after.val < ends.length) ∧ Placed ends bs ms.val
  | (_, some a) => ∃ b ∈ bs, b.after = a ∧ ends.length ≤ a.val

theorem reached_mono {ends : List (Option End)} {bs bs' : List request.Breakpoint}
    {ms : alloc.vec.Vec Mark} {a : Usize} (h : Reached ends bs (ms, some a))
    (hsub : ∀ b ∈ bs, b ∈ bs') : Reached ends bs' (ms, some a) := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hsub b hb, h⟩

theorem take_succ_of {α : Type _} (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

/-- The breakpoint at `i` is after an item with no block: nothing to mark. -/
theorem step_skip {ends : List (Option End)} {bps : List request.Breakpoint}
    {ms : alloc.vec.Vec Mark} {i : Nat} (hi : i < bps.length)
    (h : Reached ends (bps.take i) (ms, none)) (ha : bps[i].after.val < ends.length)
    (hn : ends[bps[i].after.val] = none) : Reached ends (bps.take (i + 1)) (ms, none) := by
  obtain ⟨hin, hp⟩ := h
  rw [take_succ_of bps i hi]
  refine ⟨?_, placed_skip hp fun e he => ?_⟩
  · intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hin b hb
    · exact ha
  · unfold EndsAt at he
    rw [List.getElem?_eq_getElem ha, hn] at he
    cases he

/-- The breakpoint at `i` ends at a block no mark is on: a mark goes there. -/
theorem step_push {ends : List (Option End)} {bps : List request.Breakpoint}
    {ms ms' : alloc.vec.Vec Mark} {i : Nat} {e : End} {hour : Bool} (hi : i < bps.length)
    (h : Reached ends (bps.take i) (ms, none)) (ha : bps[i].after.val < ends.length)
    (he : ends[bps[i].after.val] = some e) (hnew : ∀ m ∈ ms.val, m.end ≠ e)
    (hhour : hour = true ↔ bps[i].ttl = .Hour)
    (hms : ms'.val = ms.val ++ [{ «end» := e, hour := hour }]) :
    Reached ends (bps.take (i + 1)) (ms', none) := by
  obtain ⟨hin, hp⟩ := h
  rw [take_succ_of bps i hi]
  refine ⟨?_, ?_⟩
  · intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hin b hb
    · exact ha
  · rw [hms]
    exact placed_push hp hnew (by unfold EndsAt; rw [List.getElem?_eq_getElem ha, he]) hhour

/-- The breakpoint at `i` ends at a block with a mark on it: that mark stays. -/
theorem step_merge {ends : List (Option End)} {bps : List request.Breakpoint}
    {ms ms' : alloc.vec.Vec Mark} {i j : Nat} {e : End} {hour : Bool} {m : Mark}
    (hi : i < bps.length)
    (h : Reached ends (bps.take i) (ms, none)) (ha : bps[i].after.val < ends.length)
    (he : ends[bps[i].after.val] = some e) (hj : ms.val[j]? = some m) (hme : m.end = e)
    (hhour : hour = true ↔ bps[i].ttl = .Hour)
    (hms : ms'.val = ms.val.set j { m with hour := m.hour || hour }) :
    Reached ends (bps.take (i + 1)) (ms', none) := by
  obtain ⟨hin, hp⟩ := h
  rw [take_succ_of bps i hi]
  refine ⟨?_, ?_⟩
  · intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hin b hb
    · exact ha
  · rw [hms]
    exact placed_merge hp hj hme (by unfold EndsAt; rw [List.getElem?_eq_getElem ha, he]) hhour

/-- The breakpoint at `i` is after an item the request hasn't. -/
theorem step_beyond {ends : List (Option End)} {bps : List request.Breakpoint}
    {ms : alloc.vec.Vec Mark} {i : Nat} (hi : i < bps.length)
    (ha : ends.length ≤ bps[i].after.val) :
    Reached ends (bps.take (i + 1)) (ms, some bps[i].after) :=
  ⟨bps[i], by rw [take_succ_of bps i hi]; exact List.mem_append_right _ (List.mem_singleton_self _),
    rfl, ha⟩

theorem marks_loop_spec (bps : Slice request.Breakpoint) (ends : Slice (Option End))
    (marks : alloc.vec.Vec Mark) (beyond : Option Usize) (i : Usize) (hi : i.val ≤ bps.length)
    (h : Reached ends.val (bps.val.take i.val) (marks, beyond)) :
    marks_loop0 bps ends marks beyond i ⦃ r => Reached ends.val bps.val r ⦄ := by
  unfold marks_loop0
  apply loop.spec_decr_nat
    (fun x : alloc.vec.Vec Mark × Option Usize × Usize => bps.length - x.2.2.val)
    (fun x : alloc.vec.Vec Mark × Option Usize × Usize => x.2.2.val ≤ bps.length ∧
      Reached ends.val (bps.val.take x.2.2.val) (x.1, x.2.1))
  · rintro ⟨marks, beyond, i⟩ ⟨hi, h⟩
    simp only at hi h
    unfold marks_loop0.body
    pstep
    · -- no block: nothing marked
      have hil : i.val < bps.length := by scalar_tac
      have ha : b1.after.val < ends.length := by scalar_tac
      subst b1_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i4_post]
      obtain rfl : beyond = none := by simpa using ‹beyond.isNone = true›
      exact step_skip hil h ha (by rwa [← end_post])
    · obtain ⟨m, hm, _⟩ := j_post ‹_›
      exact (List.getElem?_eq_some_iff.mp hm).1
    · obtain ⟨m, hm, _⟩ := j_post ‹_›
      exact (List.getElem?_eq_some_iff.mp hm).1
    · -- on a marked block, kept for an hour already
      have hil : i.val < bps.length := by scalar_tac
      have ha : b1.after.val < ends.length := by scalar_tac
      obtain ⟨m, hm, hme⟩ := j_post ‹found = true›
      obtain ⟨_, hmj⟩ := List.getElem?_eq_some_iff.mp hm
      have hx : x = marks.val[j.val] := by assumption
      obtain rfl : beyond = none := by simpa using ‹beyond.isNone = true›
      simp only at x_post x_post1
      subst b1_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i4_post]
      apply step_merge hil h ha (by rwa [← end_post]) hm hme hour_post
      rw [x_post1, alloc.vec.Vec.set_val_eq, x_post, hmj]
      have : m.hour = true := by rw [← hmj, ← hx]; exact ‹x.hour = true›
      simp [this]
    · obtain ⟨m, hm, _⟩ := j_post ‹_›
      exact (List.getElem?_eq_some_iff.mp hm).1
    · -- on a marked block, kept for five minutes so far
      have hil : i.val < bps.length := by scalar_tac
      have ha : b1.after.val < ends.length := by scalar_tac
      obtain ⟨m, hm, hme⟩ := j_post ‹found = true›
      obtain ⟨_, hmj⟩ := List.getElem?_eq_some_iff.mp hm
      have hx : x = marks.val[j.val] := by assumption
      obtain rfl : beyond = none := by simpa using ‹beyond.isNone = true›
      simp only at x_post x_post1
      subst b1_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i4_post]
      apply step_merge hil h ha (by rwa [← end_post]) hm hme hour_post
      rw [x_post1, alloc.vec.Vec.set_val_eq, x_post, hmj]
      have : m.hour = false := by rw [← hmj, ← hx]; simpa using ‹¬x.hour = true›
      simp [this]
    · -- room for one more mark
      obtain rfl : beyond = none := by simpa using ‹beyond.isNone = true›
      have hl : marks.val.length ≤ (bps.val.take i.val).length := h.2.2.2.2.2
      simp only [List.length_take] at hl
      scalar_tac
    · -- on a block no mark is on
      have hil : i.val < bps.length := by scalar_tac
      have ha : b1.after.val < ends.length := by scalar_tac
      obtain rfl : beyond = none := by simpa using ‹beyond.isNone = true›
      subst b1_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i4_post]
      exact step_push hil h ha (by rwa [← end_post])
        (j_post1 (by simpa using ‹¬found = true›)) hour_post marks1_post
    · -- after an item the request hasn't
      have hil : i.val < bps.length := by scalar_tac
      have ha : ends.length ≤ b1.after.val := by scalar_tac
      subst b1_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i4_post]
      exact step_beyond hil ha
    · -- every breakpoint looked at
      obtain rfl : beyond = none := by simpa using ‹beyond.isNone = true›
      have : i.val = bps.length := by scalar_tac
      rw [this, List.take_length] at h
      exact h
    · -- stopped at one beyond
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp (by simpa using ‹¬beyond.isNone = true›)
      exact reached_mono h fun b hb => List.mem_of_mem_take hb
  · exact ⟨hi, h⟩

@[step]
theorem marks_loop_start (bps : Slice request.Breakpoint) (ends : Slice (Option End)) :
    marks_loop0 bps ends (alloc.vec.Vec.new Mark) none 0#usize ⦃ r => Reached ends.val bps.val r ⦄ :=
  marks_loop_spec bps ends _ none 0#usize (by simp) ⟨by simp, by simpa using placed_nil ends.val⟩

/-! ## What `marks` gives back -/

/-- What `marks` gives back, of breakpoints `bps` over a request whose
items' last blocks are `ends`:
- the marks, when every breakpoint is after an item the request has, the
  marks are the ones the breakpoints make (`Placed`), there are at most
  four, and none kept for five minutes comes before one kept for an hour;
- `Beyond a` only when a breakpoint is after the item `a`, which the
  request hasn't;
- `TooMany n` only when the breakpoints end at `n` blocks, more than four;
- `HourAfterShort` only when one block the breakpoints end at, none of
  which asks for an hour, comes before a block one of them asks an hour of.
-/
def Outcome (ends : List (Option End)) (bps : List request.Breakpoint) :
    core.result.Result (alloc.vec.Vec Mark) Refused → Prop
  | .Ok ms =>
    (∀ b ∈ bps, b.after.val < ends.length) ∧ Placed ends bps ms.val ∧ ms.length ≤ 4 ∧
    ∀ a ∈ ms.val, ∀ b ∈ ms.val, ¬HourAfterShort a b
  | .Err (.Beyond a) => ∃ b ∈ bps, b.after = a ∧ ends.length ≤ a.val
  | .Err (.TooMany n) =>
    4 < n.val ∧ ∃ es : List End, es.length = n.val ∧ es.Nodup ∧
      ∀ e ∈ es, ∃ b ∈ bps, EndsAt ends b e
  | .Err .HourAfterShort =>
    ∃ e1 e2, Precedes e1 e2 ∧
      (∃ b ∈ bps, EndsAt ends b e1) ∧ (∀ b ∈ bps, EndsAt ends b e1 → b.ttl ≠ .Hour) ∧
      ∃ b ∈ bps, EndsAt ends b e2 ∧ b.ttl = .Hour

theorem too_many_of {ends : List (Option End)} {bps : List request.Breakpoint} {ms : List Mark}
    (h : Placed ends bps ms) :
    ∃ es : List End, es.length = ms.length ∧ es.Nodup ∧ ∀ e ∈ es, ∃ b ∈ bps, EndsAt ends b e := by
  refine ⟨ms.map (·.end), by simp, h.1, fun e he => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact h.2.2.1 m hm

theorem hour_after_short_of {ends : List (Option End)} {bps : List request.Breakpoint}
    {ms : List Mark} (h : Placed ends bps ms) {a b : Mark} (ha : a ∈ ms) (hb : b ∈ ms)
    (hab : HourAfterShort a b) :
    ∃ e1 e2, Precedes e1 e2 ∧
      (∃ bp ∈ bps, EndsAt ends bp e1) ∧ (∀ bp ∈ bps, EndsAt ends bp e1 → bp.ttl ≠ .Hour) ∧
      ∃ bp ∈ bps, EndsAt ends bp e2 ∧ bp.ttl = .Hour := by
  obtain ⟨hn, hc, hs, hh, _⟩ := h
  obtain ⟨hah, hbh, hp⟩ := hab
  refine ⟨a.end, b.end, hp, hs a ha, fun bp hbp he ht => ?_, hh b hb hbh⟩
  obtain ⟨m, hm, hme, hmh⟩ := hc bp hbp a.end he
  have : m = a := List.inj_on_of_nodup_map hn hm ha hme
  subst this
  rw [hmh ht] at hah
  cases hah

theorem none_bad {ms : List Mark} (h : ∀ k < ms.length, ∀ l < ms.length, Fine ms k l) :
    ∀ a ∈ ms, ∀ b ∈ ms, ¬HourAfterShort a b := by
  intro a ha b hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hb
  exact h k hk l hl _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hl)

theorem deref_val {α : Type _} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem marks_spec (bps : Slice request.Breakpoint) (ends : Slice (Option End)) :
    marks bps ends ⦃ r => Outcome ends.val bps.val r ⦄ := by
  unfold messages.marks.marks
  pstep
  · -- more blocks to mark than the API takes
    obtain rfl : beyond = none := by assumption
    obtain ⟨_, hp⟩ := marks_post
    have h4 : 4 < marks.len.val := by
      have := ‹marks.len > MAX_MARKS›
      simp only [MAX_MARKS] at this
      scalar_tac
    obtain ⟨es, hl, hn, he⟩ := too_many_of hp
    exact ⟨h4, es, by simp [hl], hn, he⟩
  · -- a five-minute mark before an hour-long one
    obtain rfl : beyond = none := by assumption
    obtain ⟨_, hp⟩ := marks_post
    simp only [Slice.length, deref_val] at b_post1
    obtain ⟨k, _, l, _, a, b, hka, hlb, hab⟩ := b_post1 ‹b = true›
    exact hour_after_short_of hp (List.mem_of_getElem? hka) (List.mem_of_getElem? hlb) hab
  · -- the marks
    obtain rfl : beyond = none := by assumption
    obtain ⟨hin, hp⟩ := marks_post
    have h4 : marks.length ≤ 4 := by
      have := ‹¬marks.len > MAX_MARKS›
      simp only [MAX_MARKS] at this
      scalar_tac
    simp only [Slice.length, deref_val] at b_post
    exact ⟨hin, hp, h4, none_bad (b_post (by simpa using ‹¬b = true›))⟩
  · -- a breakpoint after an item the request hasn't
    obtain rfl : beyond = some after := by assumption
    exact marks_post

end AvouchVerify
