import Submission.PinRows

/-!
# Rooted successor inside the full pinned subdivision

The successor's power and the full subdivision have the same vertices. On each
copy, the successor contains every chain edge and exactly the spokes to old
nonroots. Thus the identification into `full` preserves adjacency, while the
retained rows suffice to connect every vertex in each positive power.
-/

namespace Erdos571.PinCore

open LowerTemplate SimpleGraph
open scoped Sym2

namespace Rows

variable {r a b s h : ℕ}

/-- At power level, sort the constructors of the full graph by root/nonroot,
keeping the copy tag of each nonroot. -/
private def blocks : PNode r a b s h ≃ (Fin r ⊕ Bool) ⊕ (Fin h × (Fin a ⊕ (Fin b × Fin s))) where
  toFun
    | .inl c => .inl (.inr c)
    | .inr (.inl (.inl v)) => .inl (.inl v)
    | .inr (.inl (.inr (i,w))) => .inr (i, .inl w)
    | .inr (.inr ((i,t),j)) => .inr (i, .inr (t,j))
  invFun
    | .inl (.inl v) => orig (.inl v)
    | .inl (.inr c) => .inl c
    | .inr (i, .inl w) => orig (.inr (i,w))
    | .inr (i, .inr (t,j)) => .inr (.inr ((i,t),j))
  left_inv := by rintro (c | ((v | ⟨i,w⟩) | ⟨⟨i,t⟩,j⟩)) <;> rfl
  right_inv := by rintro ((v | c) | ⟨i, (w | ⟨t,j⟩)⟩) <;> rfl

/-- Number the root and variable blocks using the same numbering as the rows. -/
noncomputable def number (r a b s h : ℕ) : PNode r a b s h ≃ Node (r+2) (a+s*b) h :=
  blocks.trans <| (roots r).sumCongr ((Equiv.refl (Fin h)).prodCongr (vars a b s))

/-- Realization of one typed vertex with a specified copy tag. -/
def atCopy (i : Fin h) : Site r a b s → PNode r a b s h
  | .pole c => .inl c
  | .old x => orig (lift i x)
  | .mid t j => .inr (.inr ((i,t),j))

theorem number_atCopy (i : Fin h) (x : Site r a b s) :
    number r a b s h (atCopy i x) = lift i (pack r a b s x) := by
  rcases x with (v | w) | c | ⟨t,j⟩ <;> rfl

private theorem atCopy_injective (i : Fin h) : Function.Injective (atCopy (r := r) (a := a) (b := b) (s := s) i) := by
  intro x y he
  apply (pack r a b s).injective
  apply lift_injective i
  simpa only [number_atCopy] using congrArg (number r a b s h) he

@[simp] theorem atCopy_line (T : Template r a b) (s : ℕ) (i : Fin h) (t : Fin b) (p : Fin (s+2)) :
    atCopy i (line T s t p) = chain T s i t p := by
  rcases pos_cases p with rfl | rfl | ⟨j,rfl⟩ <;> simp [atCopy]

private theorem row_left (I : Pattern r a b) (s : ℕ) (e : Row a b s) :
    (rowTemplate I s).left (rows a b s e) = pack r a b s (ordered I s e).1 := by simp [rowTemplate]

private theorem row_right (I : Pattern r a b) (s : ℕ) (e : Row a b s) :
    (rowTemplate I s).right (rows a b s e) = pack r a b s (ordered I s e).2 := by simp [rowTemplate]

private theorem full_adj_ends (I : Pattern r a b) (s : ℕ) (i : Fin h) (e : Row a b s) :
    (full I s h).Adj (atCopy i (ends I s e).1) (atCopy i (ends I s e).2) := by
  refine ⟨(atCopy_injective i).ne (fun he ↦ shade_ne I s e (congrArg (shade I s) he)), .inl ?_⟩
  rcases e with ⟨t,j⟩ | w
  · change Forward I s h (atCopy i (line I.T s t j.castSucc)) (atCopy i (line I.T s t j.succ))
    rw [atCopy_line, atCopy_line]
    exact .step i t j
  · exact .pole (.inr (i,w))

/-- The inverse numbering witnesses containment. No copy is needed to define
this injection, so containment itself holds even for power zero. -/
theorem row_contained (I : Pattern r a b) (s h : ℕ) : (rowTemplate I s).power h ⊑ full I s h := by
  refine ⟨((rowTemplate I s).powerHom h (number r a b s h).symm ?_).toCopy (number r a b s h).symm.injective⟩
  intro i j
  obtain ⟨e,rfl⟩ := (rows a b s).surjective j
  rw [row_left, row_right, ← number_atCopy, ← number_atCopy, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases ordered_cases I s e with he | he <;> rw [he]
  · exact full_adj_ends I s i e
  · exact (full_adj_ends I s i e).symm

/-- In the numbered successor power both ends of each row are adjacent, in
its original construction order (which need not be its final orientation). -/
private theorem row_adj_ends (I : Pattern r a b) (s : ℕ) (i : Fin h) (e : Row a b s) :
    ((rowTemplate I s).power h).Adj (number r a b s h (atCopy i (ends I s e).1))
      (number r a b s h (atCopy i (ends I s e).2)) := by
  have ha := (rowTemplate I s).lift_adj i (rows a b s e)
  rw [row_left, row_right, ← number_atCopy, ← number_atCopy] at ha
  rcases ordered_cases I s e with he | he <;> rw [he] at ha
  · exact ha
  · exact ha.symm

private theorem row_adj_chain (I : Pattern r a b) (s : ℕ) (i : Fin h) (t : Fin b) (j : Fin (s+1)) :
    ((rowTemplate I s).power h).Adj (number r a b s h (chain I.T s i t j.castSucc))
      (number r a b s h (chain I.T s i t j.succ)) := by
  simpa only [ends, atCopy_line] using row_adj_ends I s i (.inl (t,j))

/-- From the left end one reaches any position, including the right end. -/
private theorem reach_chain (I : Pattern r a b) (s : ℕ) (i : Fin h) (t : Fin b) (p : Fin (s+2)) :
    ((rowTemplate I s).power h).Reachable (number r a b s h (orig (lift i (I.T.left t))))
      (number r a b s h (chain I.T s i t p)) := by
  refine Fin.induction ?_ (fun j ih ↦ ih.trans (row_adj_chain I s i t j).reachable) p
  rw [chain_zero]

private theorem reach_old_adj (I : Pattern r a b) (s : ℕ) {x y : Node r a h}
    (hxy : (I.T.power h).Adj x y) : ((rowTemplate I s).power h).Reachable
      (number r a b s h (orig x)) (number r a b s h (orig y)) := by
  obtain ⟨idx, he⟩ := (I.T.power_adj h).mp hxy
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective idx
  rw [I.T.edgeList_finProdFinEquiv] at he
  have hr := reach_chain I s i t (Fin.last (s+1))
  rw [chain_last] at hr
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hr
  · exact hr.symm

private theorem reach_old (I : Pattern r a b) (s : ℕ) {x y : Node r a h}
    (hxy : (I.T.power h).Reachable x y) : ((rowTemplate I s).power h).Reachable
      (number r a b s h (orig x)) (number r a b s h (orig y)) := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => rfl
  | cons e _ ih => exact (reach_old_adj I s e).trans ih

private theorem anchored (I : Pattern r a b) (s : ℕ) (hh : 0 < h) (z : PNode r a b s h) :
    ∃ x : Node r a h, ((rowTemplate I s).power h).Reachable (number r a b s h (orig x))
      (number r a b s h z) := by
  rcases z with c | (v | ⟨⟨i,t⟩,j⟩)
  · obtain ⟨w, hw⟩ := I.both c
    let i : Fin h := ⟨0,hh⟩
    refine ⟨.inr (i,w), ?_⟩
    have ha := (row_adj_ends I s i (.inr w)).symm.reachable
    change ((rowTemplate I s).power h).Reachable (number r a b s h (orig (.inr (i,w))))
      (number r a b s h (.inl (I.color (.inr w)))) at ha
    rwa [hw] at ha
  · exact ⟨v, .rfl⟩
  · exact ⟨lift i (I.T.left t), by simpa only [chain_interior] using reach_chain I s i t j.castSucc.succ⟩

/-- Connectivity uses only old *nonroots* to attach each of the poles. -/
theorem row_connected (I : Pattern r a b) (s h : ℕ) (hh : 0 < h) : ((rowTemplate I s).power h).Connected := by
  obtain ⟨v, hv⟩ := (connected_iff_exists_forall_reachable _).mp (I.connected h hh)
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨number r a b s h (orig v), fun y ↦ ?_⟩
  obtain ⟨z,rfl⟩ := (number r a b s h).surjective y
  obtain ⟨w,hw⟩ := anchored I s hh z
  exact (reach_old I s (hv w)).trans hw

end Rows

open Rows

/-- Pin the old nonroots to two new roots and subdivide each old edge by `s`
private vertices. Every positive clean power embeds into the full pinned graph. -/
theorem exists_step {r a b : ℕ} (I : Pattern r a b) (s : ℕ) (hb : 0 < b) :
    ∃ J : Pattern (r+2) (a+s*b) ((s+1)*b+a), ∀ h, 0<h → J.T.power h ⊑ full I s h := by
  let J : Pattern (r+2) (a+s*b) ((s+1)*b+a) :=
    { T := rowTemplate I s
      color := rowColor I s
      left_false := row_left_false I s
      right_true := row_right_true I s
      both := row_both I s hb
      connected := row_connected I s }
  exact ⟨J, fun h _ ↦ row_contained I s h⟩

end Erdos571.PinCore
