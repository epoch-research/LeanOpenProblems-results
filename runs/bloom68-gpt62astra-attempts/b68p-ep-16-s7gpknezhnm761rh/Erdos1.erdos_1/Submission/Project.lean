import Submission.AuxDefs

/-! Project the zero-sum lattice by omitting its last coordinate. -/

namespace DSS

open Matrix

private theorem cutsCube_submatrix {ι κ : Type} [Fintype ι] [Fintype κ]
    {B : Matrix ι ι ℚ} (hb : CutsCube B) (e : κ ≃ ι) : CutsCube (B.submatrix e e) := by
  intro z hsum hsmall
  have h := hb (z ∘ e.symm) ((e.symm.sum_comp z).trans hsum) (by
    intro i
    simpa [submatrix_mulVec_equiv, Function.comp_def] using hsmall (e.symm i))
  funext j
  simpa [Function.comp_def] using congrFun h (e j)

private def projected {n : ℕ} (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  of fun i j ↦ A (.inl i) (.inl j) - A (.inl i) (.inr ())

private theorem projected_det {n : ℕ} {A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℚ}
    {s : ℚ} (hc : ColSum A s) : A.det = (projected A).det * s := by
  -- L keeps the first n coordinates and replaces the last by the total sum.
  let L := fromBlocks (1 : Matrix (Fin n) (Fin n) ℚ) 0
    (of fun (_ : Unit) (_ : Fin n) ↦ (1 : ℚ)) (1 : Matrix Unit Unit ℚ)
  let T := fromBlocks (projected A) A.toBlocks₁₂ 0 (of fun (_ _ : Unit) ↦ s)
  have h : L * A = T * L := by
    apply Matrix.ext
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · simp [L, T, mul_apply, Fintype.sum_sum_type, one_apply, ite_mul, mul_ite,
        projected, toBlocks₁₂]
    · simp [L, T, mul_apply, Fintype.sum_sum_type, one_apply, ite_mul, toBlocks₁₂]
    · simpa [L, T, mul_apply, Fintype.sum_sum_type] using hc (.inl j)
    · simpa [L, T, mul_apply, Fintype.sum_sum_type] using hc (.inr ())
  simpa [det_mul, L, T, det_unique] using congrArg Matrix.det h

private theorem projected_slab {n : ℕ} {A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℚ}
    {s : ℚ} (hc : ColSum A s) (hb : CutsCube A) : Slab (projected A) := by
  intro z hsmall hsum
  let u : Fin n ⊕ Unit → ℤ := Sum.elim z (fun _ ↦ -(∑ i, z i))
  have hu : ∑ i, u i = 0 := by simp [u, Fintype.sum_sum_type]
  let x : Fin n ⊕ Unit → ℚ := fun i ↦ u i
  have hx : ∑ i, x i = 0 := by dsimp only [x]; exact_mod_cast hu
  have htop (i : Fin n) : (A *ᵥ x) (.inl i) = (projected A *ᵥ (fun j ↦ (z j : ℚ))) i := by
    simp [mulVec, dotProduct, x, u, Fintype.sum_sum_type, projected, sub_eq_add_neg,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have htotal : ∑ i, (A *ᵥ x) i = 0 := by
    change ∑ i, ∑ j, A i j * x j = 0
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, s * x j := Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hc j]
      _ = 0 := by rw [← Finset.mul_sum, hx, mul_zero]
  have hlast : (A *ᵥ x) (.inr ()) = -(∑ i, (projected A *ᵥ (fun j ↦ (z j : ℚ))) i) := by
    apply eq_neg_of_add_eq_zero_right
    simpa only [Fintype.sum_sum_type, Fintype.sum_unique, htop] using htotal
  have hu0 := hb u hu (by
    change ∀ i, |(A *ᵥ x) i| < 1
    rintro (i | ⟨⟩)
    · simpa only [htop] using hsmall i
    · simpa only [hlast, abs_neg] using hsum)
  funext i
  exact congrFun hu0 (.inl i)

/-- In sum coordinates the restriction to the zero-sum lattice is a slab matrix,
with determinant obtained by removing the column-sum factor. -/
theorem projectSlab {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℚ} {s : ℚ}
    (hc : ColSum B s) (hb : CutsCube B) (hs : 0 < s) (hdet : 0 < B.det)
    (hn : 2 ≤ Fintype.card ι) : ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℚ),
      0 < n ∧ Slab D ∧ |D.det| = B.det / s := by
  let n := Fintype.card ι - 1
  let e : Fin n ⊕ Unit ≃ ι := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, n]
    omega)
  let A := B.submatrix e e
  have hc' : ColSum A s := fun j ↦ (e.sum_comp (fun i ↦ B i (e j))).trans (hc (e j))
  have hd : B.det = (projected A).det * s :=
    (det_submatrix_equiv_self e B).symm.trans (projected_det hc')
  have hq : (projected A).det = B.det / s := (eq_div_iff hs.ne').mpr hd.symm
  refine ⟨n, projected A, by dsimp only [n]; omega, projected_slab hc' (cutsCube_submatrix hb e), ?_⟩
  rw [hq, abs_of_pos (div_pos hdet hs)]

end DSS
