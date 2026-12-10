import Submission.FrameLeaf

/-! Leaf moves are reversible. Shrinking on the back stream, rather than the
front, allows a failed front read to be recorded at a different initial edge. -/
namespace TreeFrames548
open SimpleGraph
noncomputable section

variable {V W : Type*} [DecidableEq V] [Fintype W]
variable {T : SimpleGraph V} {G : SimpleGraph W} {o : W} {s : Finset V} {v p : V}

/-- Fixing the grown frame determines the original frame. -/
private theorem old_unique (a : Attach T s v p) {f f' : Frame T G o s}
    {g : Frame T G o (insert v s)} (h : Linked v p f g) (h' : Linked v p f' g) : f = f' := by
  obtain ⟨B, -, hf, hb⟩ := h.witness
  obtain ⟨B', -, hf', hb'⟩ := h'.witness
  obtain ⟨hB, hrest⟩ := List.cons.inj (hb.symm.trans hb')
  apply Frame.ext_raw
  apply Raw.ext
  · funext i
    by_cases hi : i = v
    · subst i; exact (f.outside v a.fresh).trans (f'.outside v a.fresh).symm
    · exact (h.image_eq i hi).symm.trans (h'.image_eq i hi)
  · funext i
    by_cases hi : i = p
    · subst i; exact hrest
    · exact (h.blocks_eq i hi).symm.trans (h'.blocks_eq i hi)
  · simp only [hf, hf', hB]
  · exact h.back_eq.symm.trans h'.back_eq

omit [Fintype W] in
private theorem first_split {P : W → Prop} {B B' R R' : List W} {y z : W}
    (hB : ∀ x ∈ B, ¬ P x) (hy : P y) (hB' : ∀ x ∈ B', ¬ P x) (hz : P z)
    (he : B ++ y :: R = B' ++ z :: R') : B = B' ∧ y = z ∧ R = R' := by
  classical
  let skip (x : W) := decide (¬ P x)
  have drop (A D : List W) (x : W) (hA : ∀ i ∈ A, ¬ P i) (hx : P x) :
      (A ++ x :: D).dropWhile skip = x :: D := by
    rw [List.dropWhile_append_of_pos (fun i hi ↦ decide_eq_true (hA i hi)),
      List.dropWhile_cons_of_neg (by simp [hx])]
  have tail_eq : y :: R = z :: R' := by
    simpa only [drop B R y hB hy, drop B' R' z hB' hz] using congrArg (List.dropWhile skip) he
  exact ⟨List.append_cancel_right (he.trans (congrArg (B' ++ ·) tail_eq.symm)),
    List.cons.inj tail_eq⟩

/-- Fixing the original frame determines the first hit, and so the grown frame. -/
private theorem new_unique (a : Attach T s v p) {f : Frame T G o s}
    {g g' : Frame T G o (insert v s)} (h : Linked v p f g) (h' : Linked v p f g') : g = g' := by
  have adj {t : Frame T G o (insert v s)} (hl : Linked v p f t) : G.Adj (f.img p) (t.img v) := by
    rw [← hl.image_eq p a.edge.ne']
    exact t.map_adj p (Finset.mem_insert_of_mem a.parent_mem) v (Finset.mem_insert_self ..) a.edge.symm
  obtain ⟨B, hn, hf, hb⟩ := h.witness
  obtain ⟨B', hn', hf', hb'⟩ := h'.witness
  obtain ⟨hB, hv, ht⟩ := first_split hn (adj h) hn' (adj h') (hf.symm.trans hf')
  apply Frame.ext_raw
  apply Raw.ext
  · funext i; by_cases hi : i = v
    · subst i; exact hv
    · exact (h.image_eq i hi).trans (h'.image_eq i hi).symm
  · funext i; by_cases hi : i = p
    · subst i; simp only [hb, hb', hB]
    · exact (h.blocks_eq i hi).trans (h'.blocks_eq i hi).symm
  · exact ht
  · exact h.back_eq.trans h'.back_eq.symm

/-- Successful front reads inject into the frames after leaf addition. -/
def growEmb (a : Attach T s v p) : {f : Frame T G o s // Hit p f} ↪ Frame T G o (insert v s) where
  toFun f := (grow_exists a f.val f.property).choose
  inj' := by
    intro f g he
    apply Subtype.ext
    have hf := (grow_exists a f.val f.property).choose_spec
    have hg := (grow_exists a g.val g.property).choose_spec
    change (grow_exists a f.val f.property).choose = (grow_exists a g.val g.property).choose at he
    rw [he] at hf
    exact old_unique a hf hg

/-- Exchanging the two unconstrained lists preserves all record conditions. -/
private def flip (f : Frame T G o s) : Frame T G o s := {
  f with front := f.back, back := f.front
         cover_names := by
           simpa only [inventory, add_comm (f.front : Multiset W) (f.back : Multiset W)] using f.cover_names }

omit [DecidableEq V] in
private theorem flip_twice (f : Frame T G o s) : flip (flip f) = f := by apply Frame.ext_raw; rfl

/-- Unplant on the back stream. Its inverse first-hits that stream, so this is injective. -/
def shrinkEmb (a : Attach T s v p) : Frame T G o (insert v s) ↪ Frame T G o s where
  toFun g := flip (shrink_exists a (flip g)).choose
  inj' := by
    intro g g' he
    have hs : (shrink_exists a (flip g)).choose = (shrink_exists a (flip g')).choose := by
      simpa only [flip_twice] using congrArg flip he
    have hg := (shrink_exists a (flip g)).choose_spec
    have hg' := (shrink_exists a (flip g')).choose_spec
    have heq := new_unique a (hs ▸ hg) hg'
    simpa only [flip_twice] using congrArg flip heq

theorem shrink_front (a : Attach T s v p) (g : Frame T G o (insert v s)) :
    (shrinkEmb a g).front = g.front := (shrink_exists a (flip g)).choose_spec.back_eq.symm

theorem shrink_image (a : Attach T s v p) (g : Frame T G o (insert v s)) {i : V} (hi : i ∈ s) :
    (shrinkEmb a g).img i = g.img i :=
  ((shrink_exists a (flip g)).choose_spec.image_eq i (fun e ↦ a.fresh (e ▸ hi))).symm

end
end TreeFrames548
