import AvouchVerify.Layout.Model
import AvouchVerify.Layout.Prefix
import AvouchVerify.Layout.Shape
import AvouchVerify.Layout.Check

/-!
# Which message each item goes into

`src/messages/layout.rs` works out, from what each item is alone, which
message its blocks go into, and refuses a request whose tool results
aren't where the Messages API takes them. `body` calls `layout` and then
`check` on its messages; `layout_check` says what that gives, for any
items whose blocks fit in a `usize`:

- the messages and where each item's last block went are those of the
  list model `layoutN` (`Layout/Model.lean`);
- that layout is `Wf` (`Layout/Shape.lean`): no message is empty, two
  messages in a row are never of one role, the messages hold every item
  with blocks once and in order, each in a message of its role, and each
  item's end is its own last block;
- `check` passes it exactly when it is `Paired` (`Layout/Check.lean`):
  each call is answered by a result at the start of the next message, and
  each result is at the start of its message and answers a call in the
  message before; a refusal names an item of which its reason holds.

And `prefix_spec` (`Layout/Prefix.lean`): more items only add to the
layout. The messages but the last stay as they were, the last only gains
items and blocks, and the ends so far stay; so a conversation that grows
keeps the request it had as its prefix, which is what a cache mark rests
on.
-/

open Aeneas Aeneas.Std Result
open avouch

namespace AvouchVerify.Layout

theorem layout_check (shapes : Slice Shape) (hs : (shapes.val.map blk).sum ≤ Usize.max) :
    (do
      let r ← messages.layout.layout shapes
      let c ← messages.layout.check shapes (alloc.vec.Vec.deref r.messages)
      ok (r, c)) ⦃ rc =>
      absMs rc.1.messages = (layoutN shapes.val).msgs ∧
      absE rc.1.ends.val = (layoutN shapes.val).ends ∧
      Wf shapes.val (layoutN shapes.val) ∧
      (rc.2 = .Ok () ↔ Paired shapes.val (layoutN shapes.val).msgs) ∧
      (∀ x, rc.2 = .Err x → Holds shapes.val (layoutN shapes.val).msgs x) ⦄ := by
  have w := layout_wf shapes.val
  apply WP.spec_bind (layout_spec shapes hs)
  rintro r ⟨hm, he⟩
  have hr : AllInRange shapes (alloc.vec.Vec.deref r.messages) := by
    intro x hx i hi
    have hx' : absM x ∈ (layoutN shapes.val).msgs := by
      rw [← hm]
      exact List.mem_map_of_mem (by simpa using hx)
    exact items_lt w hx' (List.mem_map_of_mem hi)
  apply WP.spec_bind (check_spec shapes _ hr)
  rintro c ⟨hok, herr⟩
  simp only [WP.spec_ok]
  have hM : (alloc.vec.Vec.deref r.messages).val.map absM = (layoutN shapes.val).msgs := by
    rw [← hm]; simp [absMs]
  rw [hM] at hok herr
  exact ⟨hm, he, w, hok, herr⟩

end AvouchVerify.Layout
