import Mathlib

/-!
# Hilbert realization of a radial Gram kernel

`UpGram.exists_hilbert_of_gram` realizes `p (dist x y)` as a real inner product,
without any regularity assumption on `p`. The Hilbert space is in `Type 0`, so
`UpGram.continuous_of_gram` can use a regularity implication at that universe.
-/

namespace UpGram

open scoped BigOperators InnerProductSpace

private theorem sum_via_fin (s : Finset ℂ) (g : ℂ → ℝ) :
    ∑ x ∈ s, g x = ∑ i : Fin s.card, g (s.equivFin.symm i) :=
  (s.sum_coe_sort g).symm.trans (s.equivFin.symm.sum_comp (fun x : s ↦ g x)).symm

/-- Realization of the radial kernel in a complete real inner product space of universe zero. -/
theorem exists_hilbert_of_gram {p : ℝ → ℝ}
    (HGram : ∀ (m : ℕ) (x : Fin m → ℂ) (a : Fin m → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * p (dist (x i) (x j))) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (f : ℂ → H), ∀ x y : ℂ, ⟪f x, f y⟫_ℝ = p (dist x y) := by
  classical
  let K : Matrix ℂ ℂ (ℝ →L[ℝ] ℝ) := Matrix.of fun x y ↦ p (dist x y) • 1
  have hK : K.PosSemidef := by
    apply ((RKHS.posSemidef_tfae (K := K)).out 2 0).mp
    constructor
    · apply Matrix.IsHermitian.ext
      intro x y
      simp [K, star_smul, dist_comm y x]
    · intro a
      simp only [K, Matrix.of_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, Real.inner_apply, RCLike.re_to_real, Finsupp.sum]
      simp_rw [sum_via_fin a.support]
      let x (i : Fin a.support.card) : ℂ := a.support.equivFin.symm i
      simpa only [x, mul_assoc, mul_left_comm, mul_comm, dist_comm] using
        HGram a.support.card x (fun i ↦ a (x i))
  have : Fact K.PosSemidef := ⟨hK⟩
  let H : Type := RKHS.OfKernel K
  refine ⟨H, inferInstance, inferInstance, inferInstance, fun x ↦ RKHS.kerFun H x (1 : ℝ), ?_⟩
  intro x y
  rw [← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel]
  simp [K, dist_comm y x]

/-- Apply a `Type 0` Hilbert-space regularity implication to finite Gram positivity. -/
theorem continuous_of_gram {p : ℝ → ℝ}
    (reg : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : ℂ → H), (∀ x y : ℂ, ⟪f x, f y⟫_ℝ = p (dist x y)) → ContinuousAt p 1)
    (HGram : ∀ (m : ℕ) (x : Fin m → ℂ) (a : Fin m → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * p (dist (x i) (x j))) : ContinuousAt p 1 := by
  obtain ⟨H, _, _, _, f, hf⟩ := exists_hilbert_of_gram HGram
  exact reg H f hf

end UpGram
