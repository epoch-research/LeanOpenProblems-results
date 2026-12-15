import Submission.GPY.EndpointCharacters
import Submission.GPY.PrimeMertens

/-!
# Removing higher prime powers from character discrepancies

The standard Vaughan/BV literature works with von Mangoldt sums `ψ`, whereas
the GPY detector uses prime-log sums `θ`.  This file proves a uniform finite
comparison for all characters and all endpoints, then sums it over moduli.
Mathlib's elementary `ψ - θ = O(√x)` bound controls the entire difference.
No prime-number theorem or BV assertion is used.
-/

open Finset
open scoped BigOperators ArithmeticFunction

set_option maxHeartbeats 1000000

namespace GPY.PrimePowersCharacters

open GPY.Detector GPY.EndpointCharacters GPY.PrimeMertens

/-- The von Mangoldt character sum. -/
noncomputable def psiCharacterSum (q y : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 y, (Λ n : ℂ) * χ (n : ZMod q)

noncomputable def psiCharacterError (q y : ℕ) (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact psiCharacterSum q y χ - if χ = 1 then (y : ℂ) else 0

/-- Total contribution of higher prime powers up to `T`. -/
noncomputable def higherPrefix (T : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 T, higherPrimePowerWeight n

theorem higherPrefix_nonneg (T : ℕ) : 0 ≤ higherPrefix T :=
  Finset.sum_nonneg (fun n hn => higherPrimePowerWeight_nonneg n)

theorem higherPrefix_mono {y T : ℕ} (hy : y ≤ T) : higherPrefix y ≤ higherPrefix T := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hy)
  intro n hn hnot
  exact higherPrimePowerWeight_nonneg n

theorem higherPrefix_eq_psi_sub_theta (T : ℕ) :
    higherPrefix T = Chebyshev.psi (T : ℝ) - Chebyshev.theta (T : ℝ) := by
  have hs : Finset.Ioc 0 T = Finset.Icc 1 T := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [higherPrefix, hs, higherPrimePowerWeight_sum]

/-- A global elementary square-root bound for higher prime powers. -/
theorem higherPrefix_le_sqrt :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, higherPrefix T ≤ C * Real.sqrt (T : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 1, by positivity, ?_⟩
  intro T
  rw [higherPrefix_eq_psi_sub_theta]
  exact (hC (T : ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

theorem theta_sub_vonMangoldt (n : ℕ) :
    theta n - Λ n = -higherPrimePowerWeight n := by
  by_cases hp : n.Prime
  · simp [theta, higherPrimePowerWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [theta, higherPrimePowerWeight, hp]

/-- Uniform character-by-character comparison of the two centered sums. -/
theorem norm_thetaError_sub_psiError_le (q y : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖characterError q y χ - psiCharacterError q y χ‖ ≤ higherPrefix y := by
  classical
  have heq : characterError q y χ - psiCharacterError q y χ =
      ∑ n ∈ Finset.Ioc 0 y, ((theta n - Λ n : ℝ) : ℂ) * χ (n : ZMod q) := by
    unfold characterError psiCharacterError thetaCharacterSum psiCharacterSum
    simp only [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, ← sub_mul, Complex.ofReal_sub]
  rw [heq, higherPrefix]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 y, ‖((theta n - Λ n : ℝ) : ℂ) * χ (n : ZMod q)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 y, higherPrimePowerWeight n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [theta_sub_vonMangoldt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg (higherPrimePowerWeight_nonneg n)]
      have hχ := χ.norm_le_one (n : ZMod q)
      have h0 := higherPrimePowerWeight_nonneg n
      nlinarith

/-- Maximal von Mangoldt character discrepancy up to `T`. -/
noncomputable def psiCharacterMax (T q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.Icc 0 T).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    (fun y => ‖psiCharacterError q y χ‖)

theorem psiCharacterMax_nonneg (T q : ℕ) (χ : DirichletCharacter ℂ q) :
    0 ≤ psiCharacterMax T q χ := by
  have h := Finset.le_sup' (fun y => ‖psiCharacterError q y χ‖)
    (show 0 ∈ Finset.Icc 0 T by simp)
  exact (norm_nonneg _).trans h

theorem psiCharacterError_le_max {T q y : ℕ} (χ : DirichletCharacter ℂ q) (hy : y ≤ T) :
    ‖psiCharacterError q y χ‖ ≤ psiCharacterMax T q χ := by
  simpa only [psiCharacterMax] using
    (Finset.le_sup' (fun t => ‖psiCharacterError q t χ‖)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy⟩))

/-- The theta maximum differs from the psi maximum by at most the total
higher-prime-power contribution, uniformly in the character. -/
theorem characterMax_le_psiMax_add (T q : ℕ) (χ : DirichletCharacter ℂ q) :
    characterMax T q χ ≤ psiCharacterMax T q χ + higherPrefix T := by
  unfold characterMax
  apply Finset.sup'_le
  intro y hy
  have hyt : y ≤ T := (Finset.mem_Icc.mp hy).2
  have htri : ‖characterError q y χ‖ ≤
      ‖characterError q y χ - psiCharacterError q y χ‖ + ‖psiCharacterError q y χ‖ := by
    have heq : characterError q y χ =
        (characterError q y χ - psiCharacterError q y χ) + psiCharacterError q y χ := by ring
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  have hdiff := (norm_thetaError_sub_psiError_le q y χ).trans (higherPrefix_mono hyt)
  have hpsi := psiCharacterError_le_max χ hyt
  linarith

/-- At each positive modulus the `1/φ(q)`-weighted character mean of the
higher-prime-power error is at most `higherPrefix T`. -/
theorem characterMean_le_psiMean_add (T q : ℕ) (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q, characterMax T q χ) / (q.totient : ℝ) ≤
      (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ) +
        higherPrefix T := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ q)))
    (fun χ hχ => characterMax_le_psiMax_add T q χ)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul] at hsum
  calc
    _ ≤ ((∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) +
        (q.totient : ℝ) * higherPrefix T) / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right hsum hφ.le
    _ = _ := by field_simp

/-- Uniform comparison after summing over moduli. -/
theorem characterMean_sum_le_psiMean_add (T Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (∑ χ : DirichletCharacter ℂ q, characterMax T q χ) / (q.totient : ℝ)) ≤
    (∑ q ∈ Finset.Icc 1 Q,
      (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ)) +
      (Q : ℝ) * higherPrefix T := by
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 Q) (fun q hq =>
    characterMean_le_psiMean_add T q (by have := (Finset.mem_Icc.mp hq).1; omega))
  have hcard : (Finset.Icc 1 Q).card = Q := by simp
  simpa only [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul] using hsum

#print axioms higherPrefix_eq_psi_sub_theta
#print axioms higherPrefix_le_sqrt
#print axioms norm_thetaError_sub_psiError_le
#print axioms characterMax_le_psiMax_add
#print axioms characterMean_sum_le_psiMean_add

end GPY.PrimePowersCharacters
