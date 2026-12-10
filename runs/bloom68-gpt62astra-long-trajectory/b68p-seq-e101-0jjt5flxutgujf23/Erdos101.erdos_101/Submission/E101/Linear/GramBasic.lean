import Mathlib

/-!
# A finite Gram bound over the reals

The nullity is that of ordinary matrix-vector multiplication, but the singular
value hypothesis uses the Euclidean (not the sup) norm. Bessel's inequality
applied to each error row pays for an entire orthonormal family at once.
-/

namespace E101.Gram

open Finset Matrix WithLp

noncomputable section

variable {ρ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordinary real kernel dimension. -/
abbrev nullity (J : Matrix ρ ι ℝ) := Module.finrank ℝ (LinearMap.ker J.mulVecLin)

private lemma nullity_eq_euclidean (J : Matrix ρ ι ℝ) :
    nullity J = Module.finrank ℝ (LinearMap.ker J.toEuclideanLin) := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  apply (e.ofSubmodules _ _ ?_).finrank_eq
  ext x
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  change J *ᵥ ofLp x = 0 ↔ toLp 2 (J *ᵥ ofLp x) = 0
  simp

/-- A quadratic-form lower bound implies a lower singular-value bound. The input
is written in ordinary coordinates so that block estimates can simply be summed. -/
theorem coercive_of_quadratic (D : Matrix ι ι ℝ) {c : ℝ}
    (h : ∀ x : ι → ℝ, c * (∑ j, x j ^ 2) ≤ x ⬝ᵥ (D *ᵥ x))
    (x : EuclideanSpace ℝ ι) : c * ‖x‖ ≤ ‖D.toEuclideanLin x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h' := h (ofLp x)
  change c * (∑ j, x j ^ 2) ≤ _ at h'
  rw [← EuclideanSpace.real_norm_sq_eq] at h'
  have hinner : inner ℝ (D.toEuclideanLin x) x = ofLp x ⬝ᵥ (D *ᵥ ofLp x) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLin'_apply]
  rw [← hinner] at h'
  have hx' := h'.trans (real_inner_le_norm (D.toEuclideanLin x) x)
  rw [sq, ← mul_assoc] at hx'
  exact le_of_mul_le_mul_right hx' (norm_pos_iff.mpr hx)

variable [Fintype ρ]

/-- Frobenius-squared budget for the real kernel. No invertibility, symmetry of
`D`, or sign assumption on the entries of `E` is needed. -/
theorem nullity_mul_sq_le_frobenius (J : Matrix ρ ι ℝ) (D E : Matrix ι ι ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hGram : Jᵀ * J = D + E)
    (hD : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ≤ ‖D.toEuclideanLin x‖) :
    (nullity J : ℝ) * c ^ 2 ≤ ∑ i, ∑ j, E i j ^ 2 := by
  classical
  let K := LinearMap.ker J.toEuclideanLin
  let b := stdOrthonormalBasis ℝ K
  let v : Fin (Module.finrank ℝ K) → EuclideanSpace ℝ ι := fun a => b a
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hunit (a) : c ^ 2 ≤ ‖E.toEuclideanLin (v a)‖ ^ 2 := by
    have hker : J.toEuclideanLin (v a) = 0 := (b a).property
    have heq := congrArg (fun A : Matrix ι ι ℝ => toLpLin 2 2 A (v a)) hGram
    simp only [toLpLin_mul_same, LinearMap.comp_apply, hker, map_zero, map_add,
      LinearMap.add_apply] at heq
    have hneg : D.toEuclideanLin (v a) = - E.toEuclideanLin (v a) :=
      eq_neg_of_add_eq_zero_left heq.symm
    have h := hD (v a)
    rw [hv.norm_eq_one, mul_one, hneg, norm_neg] at h
    exact pow_le_pow_left₀ hc h 2
  have hrow (i : ι) : (∑ a, (E.toEuclideanLin (v a) i) ^ 2) ≤ ∑ j, E i j ^ 2 := by
    let row : EuclideanSpace ℝ ι := toLp 2 (E i)
    have hinner (a) : inner ℝ (v a) row = E.toEuclideanLin (v a) i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, row, toLpLin_apply, mulVec]
    simpa only [hinner, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq] using
      hv.sum_inner_products_le (s := univ) row
  rw [nullity_eq_euclidean]
  calc
    _ = ∑ _a : Fin (Module.finrank ℝ K), c ^ 2 := by simp [K]
    _ ≤ ∑ a, ‖E.toEuclideanLin (v a)‖ ^ 2 := sum_le_sum fun a _ => hunit a
    _ = ∑ i, ∑ a, (E.toEuclideanLin (v a) i) ^ 2 := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => hrow i

/-- Entrywise version, with the square of the number of *scalar* coordinates. -/
theorem nullity_mul_sq_le_entries (J : Matrix ρ ι ℝ) (D E : Matrix ι ι ℝ)
    {c M : ℝ} (hc : 0 ≤ c) (hGram : Jᵀ * J = D + E)
    (hD : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ≤ ‖D.toEuclideanLin x‖)
    (hE : ∀ i j, |E i j| ≤ M) :
    (nullity J : ℝ) * c ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * M ^ 2 := by
  apply (nullity_mul_sq_le_frobenius J D E hc hGram hD).trans
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, M ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2
    _ = _ := by simp [sq, mul_assoc]

end

end E101.Gram
