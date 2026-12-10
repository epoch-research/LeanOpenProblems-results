import Submission.Radial.Defs

/-! # Feature maps for arbitrary real positive semidefinite Gram kernels

This scalar API to Mathlib's vector-valued `RKHS.OfKernel` does not require any group action,
countability, topology, or even inhabitedness on the index type. The construction uses the
completion of a positive semidefinite pre-inner product on finitely supported vectors.
-/
noncomputable section
namespace Radial
open scoped BigOperators InnerProductSpace

universe u
variable {ι : Type u}

/-- The finite Gram form of any family of real Hilbert vectors is nonnegative.
This direction is useful for checking the positivity hypothesis before taking a limit. -/
theorem gram_nonneg {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : J → E) (a : J → ℝ) : 0 ≤ ∑ p, ∑ q, a p * a q * ⟪w p, w q⟫_ℝ := by
  simpa only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm, real_inner_comm] using (real_inner_self_nonneg (x := ∑ j, a j • w j))

private theorem sum_via_fin (s : Finset ι) (g : ι → ℝ) :
    ∑ x ∈ s, g x = ∑ i : Fin s.card, g (s.equivFin.symm i) :=
  (s.sum_coe_sort g).symm.trans (s.equivFin.symm.sum_comp (fun x : s => g x)).symm

/-- A real symmetric kernel with nonnegative finite Gram forms has a real Hilbert feature
map. Only finite scalar tests are required and the output stays in the index universe. -/
theorem exists_gram_feature (K : ι → ι → ℝ) (hsym : ∀ i j, K i j = K j i)
    (hpos : ∀ (n : ℕ) (i : Fin n → ι) (a : Fin n → ℝ),
      0 ≤ ∑ p, ∑ q, a p * a q * K (i p) (i q)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (v : ι → H), ∀ i j, ⟪v i, v j⟫_ℝ = K i j := by
  classical
  let M : Matrix ι ι (ℝ →L[ℝ] ℝ) := Matrix.of fun i j => K i j • 1
  have hM : M.PosSemidef := by
    apply ((RKHS.posSemidef_tfae (K := M)).out 2 0).mp
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      simp [M, star_smul, hsym j i]
    · intro a
      simp only [M, Matrix.of_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, Real.inner_apply, RCLike.re_to_real, Finsupp.sum]
      simp_rw [sum_via_fin a.support]
      let i (p : Fin a.support.card) : ι := a.support.equivFin.symm p
      simpa only [i, mul_assoc, mul_left_comm, mul_comm, hsym] using
        hpos a.support.card i (fun p => a (i p))
  let : Fact M.PosSemidef := ⟨hM⟩
  let H := RKHS.OfKernel M
  refine ⟨H, inferInstance, inferInstance, inferInstance, fun i => RKHS.kerFun H i (1 : ℝ), ?_⟩
  intro i j
  rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel]
  simp [M, hsym j i]

end Radial
