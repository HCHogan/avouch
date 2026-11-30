import AvouchVerify.Think.Scan

/-!
# `Think` as a function of lists

`St` is a `Think` and the `out` it writes to, with lists for vectors.
`stepL` is `Think::byte` on it and `finishL` is `Think::finish`: each Rust
function returns what the list function gives, as long as nothing grows
past `usize::MAX`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open avouch chat.think

namespace AvouchVerify.Think

structure St where
  state : State
  buf : List U8
  inline : Bool
  said : Bool
  out : List U8

/-- A `Think` and its `out`, as an `St`. -/
def abs (t : Think) (out : alloc.vec.Vec U8) : St :=
  ⟨t.state, t.buf.val, t.inline, t.said, out.val⟩

/-- `</think>`. -/
def unthink : List U8 := [60#u8, 47#u8, 116#u8, 104#u8, 105#u8, 110#u8, 107#u8, 62#u8]

def sayL (s : St) (b : U8) : St :=
  if s.said || !isSpace b then { s with out := s.out ++ [b], said := true } else s

noncomputable def applyL (s : St) : Verdict → St
  | .Wait => s
  | .Think => { s with state := .Inside, buf := [], inline := true }
  | .Aloud => { s with state := .Aloud, buf := [] }
  | .Answer => s.buf.foldl sayL { s with state := .Outside, buf := [] }

noncomputable def stepL (s : St) (b : U8) : St :=
  match s.state with
  | .Undecided => applyL { s with buf := s.buf ++ [b] } (verdict (s.buf ++ [b]) false)
  | .Inside =>
    let v := s.buf ++ [b]
    if 8 ≤ v.length ∧ unthink <+: v.drop (v.length - 8) then
      { s with state := .Outside, buf := v.take (v.length - 8) }
    else { s with buf := v }
  | .Aloud => s
  | .Outside => sayL s b

noncomputable def finishL (s : St) : St :=
  match s.state with
  | .Undecided => applyL s (verdict s.buf true)
  | _ => s

/-- What a `Think` holds: the bytes it keeps and has given out. -/
def size (s : St) : Nat := s.buf.length + s.out.length

@[step]
theorem say_spec (t : Think) (b : U8) (out : alloc.vec.Vec U8) (h : out.length < Usize.max) :
    chat.think.Think.say t b out ⦃ r => abs r.1 r.2 = sayL (abs t out) b ⦄ := by
  unfold chat.think.Think.say
  step*
  all_goals simp_all [abs, sayL]

theorem list_clone_ok {α : Type} (clone : α → Result α) (h : ∀ x, clone x = ok x) (l : List α) :
    List.clone clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.clone] at ih ⊢
    rw [List.mapM_with_length, ih]
    simp [h, pure]

@[step]
theorem bytes_extend_spec (v : alloc.vec.Vec U8) (t : Slice U8)
    (h : v.length + t.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v t ⦃ v' => v'.val = v.val ++ t.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  split
  · rw [list_clone_ok _ (fun _ => rfl)]
    simp [WP.spec_ok]
  · contradiction

theorem sayL_out (s : St) (b : U8) : (sayL s b).out.length ≤ s.out.length + 1 := by
  unfold sayL
  split <;> simp

theorem sayL_buf (s : St) (b : U8) : (sayL s b).buf = s.buf := by
  unfold sayL
  split <;> simp

theorem foldl_sayL_out (l : List U8) (s : St) :
    (l.foldl sayL s).out.length ≤ s.out.length + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (sayL s b)
    have := sayL_out s b
    scalar_tac

theorem foldl_sayL_buf (l : List U8) (s : St) : (l.foldl sayL s).buf = s.buf := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => simp [ih, sayL_buf]

@[step]
theorem verdict_loop_spec (t : Think) (out held : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ held.length) (hb : out.length + (held.length - i.val) ≤ Usize.max) :
    Think.verdict_loop t out held i ⦃ r =>
      abs r.1 r.2 = (held.val.drop i.val).foldl sayL (abs t out) ⦄ := by
  unfold Think.verdict_loop
  apply loop.spec_decr_nat (fun x : Think × alloc.vec.Vec U8 × Usize => held.length - x.2.2.val)
    (fun x : Think × alloc.vec.Vec U8 × Usize => x.2.2.val ≤ held.length ∧
      x.2.1.length + (held.length - x.2.2.val) ≤ Usize.max ∧
      (held.val.drop x.2.2.val).foldl sayL (abs x.1 x.2.1) =
        (held.val.drop i.val).foldl sayL (abs t out))
  · rintro ⟨t', out', j⟩ ⟨hj, hb', hf⟩
    simp only at hj hb' hf
    unfold Think.verdict_loop.body
    step*
    · have hjl : j.val < held.val.length := by scalar_tac
      have ho : out1.val.length ≤ out'.val.length + 1 := by
        have := sayL_out (abs t' out') i2
        rw [← self1_post] at this
        simpa [abs] using this
      refine ⟨by scalar_tac, by simp only [alloc.vec.Vec.length] at *; scalar_tac, ?_, by scalar_tac⟩
      rw [← hf, List.drop_eq_getElem_cons hjl, List.foldl_cons, i3_post, self1_post, i2_post]
    · rw [← hf, List.drop_eq_nil_of_le (by scalar_tac : held.val.length ≤ j.val)]
      rfl
  · exact ⟨hi, hb, rfl⟩

theorem deref_val' {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

@[step]
theorem verdict_spec (t : Think) (v : Verdict) (out : alloc.vec.Vec U8)
    (h : out.length + t.buf.length ≤ Usize.max) :
    chat.think.Think.verdict t v out ⦃ r => abs r.1 r.2 = applyL (abs t out) v ⦄ := by
  unfold chat.think.Think.verdict
  cases v
  · simp [applyL]
  · simp [applyL, abs]
  · simp [applyL, abs]
  · step*
    · simp [deref_val'] at held_post
      simp only [alloc.vec.Vec.length, held_post] at *
      scalar_tac
    · simp [deref_val'] at held_post
      rw [r_post, held_post]
      simp [applyL, abs]

theorem unthink_slice :
    (Array.make 8#usize [60#u8, 47#u8, 116#u8, 104#u8, 105#u8, 110#u8, 107#u8, 62#u8]).to_slice.val =
      unthink := by
  simp [Array.make, unthink]

@[step]
theorem byte_spec (t : Think) (b : U8) (out : alloc.vec.Vec U8)
    (h : t.buf.length + out.length + 1 ≤ Usize.max) :
    Think.byte t b out ⦃ r => abs r.1 r.2 = stepL (abs t out) b ⦄ := by
  unfold Think.byte
  have hu := unthink_slice
  split
  · step*
    · simp only [alloc.vec.Vec.length, v_post, List.length_append] at *
      simp
      scalar_tac
    · rw [r_post, verdict_post]
      simp [stepL, abs, *, deref_val']
  · have hs : (abs t out).state = .Inside := by simp [abs, *]
    simp only [stepL, hs]
    step*
    · simp [alloc.vec.Vec.deref, Slice.length] at *
      scalar_tac
    · have hc := b1_post.mp ‹_›
      simp only [s1_post, hu, Slice.length, deref_val'] at hc
      have hv : (abs t out).buf ++ [b] = v.val := by simp [abs, v_post]
      have hi : i.val = v.val.length - 8 := by simpa using i_post
      simp only [hv]
      split_ifs with hcond
      · simp [abs, text_post, s2_post, List.slice, hi]
      · exact absurd ⟨by scalar_tac, by
          rw [← hi]; exact (drop_prefix_iff v.val unthink i.val).mp hc⟩ hcond
    · have hv : (abs t out).buf ++ [b] = v.val := by simp [abs, v_post]
      have hi : i.val = v.val.length - 8 := by simpa using i_post
      simp only [hv]
      split_ifs with hcond
      · exact absurd (b1_post.mpr (by
          simp only [s1_post, hu, Slice.length, deref_val']
          rw [hi]
          exact (drop_prefix_iff v.val unthink _).mpr hcond.2)) ‹¬b1 = true›
      · simp [abs, *]
    · have hv : (abs t out).buf ++ [b] = v.val := by simp [abs, v_post]
      simp only [hv]
      split_ifs with hcond
      · exact absurd (by scalar_tac) ‹¬v.len ≥ 8#usize›
      · simp [abs, *]
  · simp [stepL, abs, *]
  · step*
    rw [r_post]
    simp [stepL, abs, *]

theorem size_applyL (s : St) (v : Verdict) : size (applyL s v) ≤ size s := by
  cases v
  · simp [applyL]
  · simp [applyL, size]
  · simp [applyL, size]
  · simp only [applyL, size, foldl_sayL_buf, List.length_nil, Nat.zero_add]
    have := foldl_sayL_out s.buf { s with state := .Outside, buf := [] }
    simp only at this
    scalar_tac

theorem size_step (s : St) (b : U8) : size (stepL s b) ≤ size s + 1 := by
  unfold stepL
  split
  · have := size_applyL { s with buf := s.buf ++ [b] } (verdict (s.buf ++ [b]) false)
    simp only [size, List.length_append, List.length_singleton] at this ⊢
    scalar_tac
  · simp only []
    split
    · simp only [size, List.length_take, List.length_append, List.length_singleton]
      scalar_tac
    · simp [size]
      scalar_tac
  · simp [size]
  · unfold sayL
    split
    · simp [size]
      scalar_tac
    · simp [size]

theorem size_finish (s : St) : size (finishL s) ≤ size s := by
  unfold finishL
  split
  · exact size_applyL _ _
  · exact le_refl _

theorem size_abs (t : Think) (out : alloc.vec.Vec U8) :
    size (abs t out) = t.buf.length + out.length := rfl

/-- `push` reads the bytes of `delta` one at a time. -/
@[step]
theorem push_spec (t : Think) (delta : Slice U8) (out : alloc.vec.Vec U8)
    (h : size (abs t out) + delta.length ≤ Usize.max) :
    Think.push t delta out ⦃ r => abs r.1 r.2 = delta.val.foldl stepL (abs t out) ⦄ := by
  unfold Think.push Think.push_loop
  apply loop.spec_decr_nat (fun x : Think × alloc.vec.Vec U8 × Usize => delta.length - x.2.2.val)
    (fun x : Think × alloc.vec.Vec U8 × Usize => x.2.2.val ≤ delta.length ∧
      size (abs x.1 x.2.1) + (delta.length - x.2.2.val) ≤ Usize.max ∧
      (delta.val.drop x.2.2.val).foldl stepL (abs x.1 x.2.1) = delta.val.foldl stepL (abs t out))
  · rintro ⟨t', out', j⟩ ⟨hj, hb', hf⟩
    simp only at hj hb' hf
    unfold Think.push_loop.body
    have hb'' := hb'
    rw [size_abs] at hb''
    step*
    · have hjl : j.val < delta.val.length := by scalar_tac
      have hs := size_step (abs t' out') i2
      rw [← self1_post] at hs
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [← hf, List.drop_eq_getElem_cons hjl, List.foldl_cons, i3_post, self1_post, i2_post]
    · rw [← hf, List.drop_eq_nil_of_le (by scalar_tac : delta.val.length ≤ j.val)]
      rfl
  · exact ⟨by simp, by simpa using h, by simp⟩

@[step]
theorem finish_spec (t : Think) (out : alloc.vec.Vec U8) (h : size (abs t out) ≤ Usize.max) :
    Think.finish t out ⦃ r => abs r.1 r.2 = finishL (abs t out) ⦄ := by
  unfold Think.finish
  have hs : (abs t out).state = t.state := rfl
  split
  · step*
    · rw [size_abs] at h
      scalar_tac
    · rw [r_post, verdict_post]
      simp [finishL, abs, *, deref_val']
  all_goals simp [finishL, abs, *]

end AvouchVerify.Think
