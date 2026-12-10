import Submission.TreeFrame

/-!
# A matrix with a large charge gap

Transfer the stopping-tree determinant and separation estimates to an integer
matrix indexed by `Fin`. Here a *charge* is the sum of the output coordinates.
-/
namespace ErdosOne

open Matrix

theorem treeMass_le_one (t : HitTree) : t.mass ≤ 1 := by
  induction t with
  | good => norm_num [HitTree.mass]
  | bad => norm_num [HitTree.mass]
  | fork l r ih₁ ih₂ => simp only [HitTree.mass]; linarith

theorem gapBlock_of_tree_facts
    (hit : ∀ d : ℕ, ∃ t : HitTree, t.valid (d : ℤ) ∧ 1 / 4 ≤ t.mass)
    (det : ∀ t : HitTree, ((closeMat t).det : ℚ) =
      (2:ℚ) ^ Fintype.card (treeIdx t) * (1 - t.mass / 2))
    (sep : ∀ (t : HitTree) (d : ℕ), t.valid d → ∀ z : treeIdx t → ℤ,
      (∀ i, |(closeMat t *ᵥ z) i| ≤ 1) →
      z = 0 ∨ (d + 1 : ℤ) ≤ |∑ i, (closeMat t *ᵥ z) i|) :
    ∀ h : ℕ, ∃ m : ℕ, ∃ L : Matrix (Fin m) (Fin m) ℤ,
    0 < L.det ∧ (L.det : ℚ) ≤ (7/8 : ℚ) * (2:ℚ)^m ∧
      ∀ z : Fin m → ℤ, (∀ i, |(L *ᵥ z) i| ≤ 1) → z = 0 ∨ (h : ℤ) ≤ |∑ i, (L *ᵥ z) i| := by
  classical
  intro h
  obtain ⟨t, ht, hm⟩ := hit h
  let n := Fintype.card (treeIdx t)
  let e : treeIdx t ≃ Fin n := Fintype.equivFin (treeIdx t)
  let L := (closeMat t).submatrix e.symm e.symm
  have hd : L.det = (closeMat t).det := Matrix.det_submatrix_equiv_self ..
  have hp : 0 < (2:ℚ)^n := by positivity
  have he : (L.det : ℚ) = (2:ℚ)^n * (1-t.mass/2) := by rw [hd, det]
  refine ⟨n,L,?_,?_,?_⟩
  · have hm' := treeMass_le_one t
    have hp' : (0:ℚ) < 1-t.mass/2 := by linarith
    exact_mod_cast (he ▸ mul_pos hp hp' : (0:ℚ) < L.det)
  · rw [he, mul_comm]
    gcongr
    linarith
  · intro z hz
    let x : treeIdx t → ℤ := fun i => z (e i)
    have hs (i : treeIdx t) : (closeMat t *ᵥ x) i = (L *ᵥ z) (e i) := by
      simp only [Matrix.mulVec, dotProduct]
      simpa only [L, submatrix_apply, Equiv.symm_apply_apply, x] using
        e.sum_comp (fun j => (L (e i) j) * z j)
    rcases sep t h ht x (fun i => (hs i) ▸ hz (e i)) with hzero | hcharge
    · left
      ext i
      simpa [x] using congrFun hzero (e.symm i)
    · right
      simp_rw [hs] at hcharge
      rw [e.sum_comp (L *ᵥ z)] at hcharge
      omega

end ErdosOne
