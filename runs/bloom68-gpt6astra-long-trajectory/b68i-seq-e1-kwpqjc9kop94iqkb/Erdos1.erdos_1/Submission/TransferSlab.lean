import Submission.TransferConstruction

/-! Turning the integral short-charge gap into a rational slab with strict
slack, while keeping its half-determinant below the original density. -/

open scoped BigOperators
open Matrix Filter

namespace Erdos1Disproof

/-- Arbitrarily small rational expansions can be chosen with denominator a
positive natural number. -/
theorem exists_transfer_slack (d : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (((m : ℝ) + 1) / (m : ℝ)) ^ d < 2 := by
  have ht : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ d) atTop (nhds 1) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow d
  obtain ⟨m, hm, hm0⟩ := ((ht.eventually_lt_const (by norm_num : (1 : ℝ) < 2)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨m, hm0, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm0
  have he : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp
  rwa [he]

/-- Integrality turns the ternary charge condition into a bound on the entire
nonzero lattice, not merely its short generators. -/
theorem scaled_charge_gap {d : ℕ} (P : AddSubgroup (Fin d → ℤ))
    (hgap : HasChargeGap P) (v : Fin d → ℤ) (hv : v ∈ P) (hne : v ≠ 0)
    (r theta : ℝ) (hr : 0 ≤ r) (htheta : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    2 * r * theta ≤ max ‖r • transferRealVec v‖
      |(fun _ : Fin d => theta) ⬝ᵥ (r • transferRealVec v)| := by
  by_cases ht : Ternary v
  · have hh : (2 : ℝ) ≤ |((∑ i, v i : ℤ) : ℝ)| := by
      exact_mod_cast hgap v hv ht hne
    have hdot : (fun _ : Fin d => theta) ⬝ᵥ (r • transferRealVec v) =
        (theta * r) * ((∑ i, v i : ℤ) : ℝ) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, transferRealVec,
        Int.cast_sum, Finset.mul_sum, mul_assoc]
    apply le_trans _ (le_max_right _ _)
    rw [hdot, abs_mul, abs_of_nonneg (mul_nonneg htheta hr)]
    have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg htheta hr)
    nlinarith
  · obtain ⟨i, hi⟩ := not_forall.mp ht
    have hi2 : (2 : ℤ) ≤ |v i| := by omega
    have hiR : (2 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast hi2
    have hn := norm_le_pi_norm (r • transferRealVec v) i
    simp only [Pi.smul_apply, smul_eq_mul, transferRealVec, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hr] at hn
    have hm := mul_le_mul_of_nonneg_left hiR hr
    have htheta' := mul_le_mul_of_nonneg_left htheta1 (by positivity : 0 ≤ 2 * r)
    apply le_trans _ (le_max_left _ _)
    nlinarith

/-- Multiplying a Smith diagonal by a scalar gives precisely the intended
physical rational dilation. -/
theorem smithRealMatrix_scaled_mulVec {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (A : Fin (n + 1) → ℕ) (p a : ℕ) (w : Fin (n + 1) → ℤ) :
    smithRealMatrix U (fun i => p * A i) a *ᵥ transferRealVec w =
      ((p : ℝ) / (a : ℝ)) • transferRealVec (U *ᵥ (fun i => (A i : ℤ) * w i)) := by
  have hd : Matrix.diagonal (fun i => ((p * A i : ℕ) : ℝ)) *ᵥ transferRealVec w =
      (p : ℝ) • transferRealVec (fun i => (A i : ℤ) * w i) := by
    ext i
    simp [Matrix.mulVec_diagonal, transferRealVec, mul_assoc]
  rw [smithRealMatrix, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hd,
    Matrix.mulVec_smul, smul_smul, inv_mul_eq_div, ← transferRealVec_mulVec]

theorem smith_lattice_vector_ne_zero {n : ℕ}
    (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hVU : V * U = 1)
    (A : Fin (n + 1) → ℕ) (hA : ∀ i, 0 < A i)
    (w : Fin (n + 1) → ℤ) (hw : w ≠ 0) :
    U *ᵥ (fun i => (A i : ℤ) * w i) ≠ 0 := by
  intro hz
  apply hw
  have hh := congrArg (fun x => V *ᵥ x) hz
  rw [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  funext i
  have hi := congrFun hh i
  change (A i : ℤ) * w i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast ne_of_gt (hA i))

/-- The explicit rational dilation has the required strict half-determinant
budget; the loss is less than the factor recovered by binary expansion. -/
theorem transfer_slack_budget {n : ℕ} (P : AddSubgroup (Fin (n + 1) → ℤ))
    (hP : P.FiniteIndex) (A : Fin (n + 1) → ℕ) (hindex : P.index = ∏ i, A i)
    (m : ℕ) (hm : 0 < m) (hc : (((m : ℝ) + 1) / (m : ℝ)) ^ (n + 1) < 2) :
    ((∏ i, (m + 1) * A i : ℕ) : ℝ) /
      (2 * ((2 * m : ℕ) : ℝ) ^ (n + 1)) < latticeDensity P := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hidx : (0 : ℝ) < P.index := by
    exact_mod_cast Nat.pos_of_ne_zero hP.index_ne_zero
  have hden : 0 < latticeDensity P := div_pos hidx (pow_pos (by norm_num) _)
  have hprod : (∏ i, (m + 1) * A i : ℕ) = (m + 1) ^ (n + 1) * P.index := by
    rw [Finset.prod_mul_distrib, ← hindex]
    simp
  have he : ((∏ i, (m + 1) * A i : ℕ) : ℝ) /
        (2 * ((2 * m : ℕ) : ℝ) ^ (n + 1)) =
      ((((m : ℝ) + 1) / (m : ℝ)) ^ (n + 1) / 2) * latticeDensity P := by
    rw [hprod]
    simp only [latticeDensity, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, div_pow, mul_pow]
    field_simp
  rw [he]
  have hh : (((m : ℝ) + 1) / (m : ℝ)) ^ (n + 1) / 2 < 1 := by linarith
  simpa only [one_mul] using mul_lt_mul_of_pos_right hh hden

end Erdos1Disproof
