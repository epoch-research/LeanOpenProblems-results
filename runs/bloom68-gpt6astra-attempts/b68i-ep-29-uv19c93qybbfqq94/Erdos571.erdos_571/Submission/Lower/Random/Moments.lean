import Mathlib

/-!
# Finite-sum second moments

These lemmas use only finite sums. Equal one-point probabilities and independent
two-point probabilities bound the variance of a sum of indicators. A set of at
most half the coefficient space cannot contain all sufficiently dense samples.
-/

open scoped BigOperators

namespace Submission.Lower.Random

/-- Pairwise-independent finite indicators have variance at most their mean.
The unnormalized form avoids introducing a probability space. -/
theorem variance_sum_indicators {Ω I : Type*} [Fintype Ω] [Fintype I]
    (X : Ω → I → ℝ) (p : ℝ)
    (hid : ∀ ω i, X ω i * X ω i = X ω i)
    (hone : ∀ i, ∑ ω, X ω i = (Fintype.card Ω : ℝ) * p)
    (htwo : ∀ i j, i ≠ j →
      ∑ ω, X ω i * X ω j = (Fintype.card Ω : ℝ) * p ^ 2) :
    ∑ ω, ((∑ i, X ω i) - (Fintype.card I : ℝ) * p) ^ 2 ≤
      (Fintype.card Ω : ℝ) * ((Fintype.card I : ℝ) * p) := by
  classical
  let M : ℝ := Fintype.card Ω
  let m : ℝ := Fintype.card I
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hfirst : ∑ ω, ∑ i, X ω i = M * (m * p) := by
    rw [Finset.sum_comm]
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [M, m]
    ring
  have hpair (i j : I) : ∑ ω, X ω i * X ω j ≤
      M * p ^ 2 + if i = j then M * p else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [hid, hone, if_true]
      exact le_add_of_nonneg_left (mul_nonneg hM (sq_nonneg p))
    · rw [htwo i j hij, if_neg hij, add_zero]
  have hsecond : ∑ ω, (∑ i, X ω i) ^ 2 ≤ M * (m * p) + M * (m * p) ^ 2 := by
    calc
      _ = ∑ ω, ∑ i, ∑ j, X ω i * X ω j := by
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i, ∑ ω, ∑ j, X ω i * X ω j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ ω, X ω i * X ω j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ ≤ ∑ i, ∑ j, (M * p ^ 2 + if i = j then M * p else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = M * (m * p) + M * (m * p) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        dsimp [m]
        ring
  change ∑ ω, ((∑ i, X ω i) - m * p) ^ 2 ≤ M * (m * p)
  calc
    _ = (∑ ω, (∑ i, X ω i) ^ 2) -
        2 * (m * p) * (∑ ω, ∑ i, X ω i) + M * (m * p) ^ 2 := by
      simp_rw [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [M]
      ring
    _ ≤ M * (m * p) + M * (m * p) ^ 2 -
        2 * (m * p) * (∑ ω, ∑ i, X ω i) + M * (m * p) ^ 2 := by
      linarith
    _ = M * (m * p) := by rw [hfirst]; ring

/-- A variance bound and a bad set of at most half the sample space leave a
nonbad choice with at least half the mean. -/
theorem exists_large_off_bad {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → ℝ) (bad : Finset Ω) (μ : ℝ) (hμ : 8 < μ)
    (hbad : (bad.card : ℝ) ≤ (Fintype.card Ω : ℝ) / 2)
    (hvar : ∑ ω, (E ω - μ) ^ 2 ≤ (Fintype.card Ω : ℝ) * μ) :
    ∃ ω, ω ∉ bad ∧ μ / 2 ≤ E ω := by
  classical
  by_contra! h
  let good := Finset.univ \ bad
  have hcard : good.card + bad.card = Fintype.card Ω := by
    dsimp [good]
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  have hcardR : (good.card : ℝ) + bad.card = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hcard
  have hgood : (Fintype.card Ω : ℝ) / 2 ≤ good.card := by linarith
  have hμpos : 0 < μ := by linarith
  have hpoint (ω : Ω) (hω : ω ∈ good) : (μ / 2) ^ 2 ≤ (E ω - μ) ^ 2 := by
    have hnot : ω ∉ bad := (Finset.mem_sdiff.mp hω).2
    have hE := h ω hnot
    nlinarith [sq_nonneg (E ω - μ / 2)]
  have hsum : (good.card : ℝ) * (μ / 2) ^ 2 ≤ ∑ ω, (E ω - μ) ^ 2 := by
    calc
      _ = ∑ _ω ∈ good, (μ / 2) ^ 2 := by simp
      _ ≤ ∑ ω ∈ good, (E ω - μ) ^ 2 := Finset.sum_le_sum hpoint
      _ ≤ ∑ ω, (E ω - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
          (fun ω _ _ => sq_nonneg (E ω - μ))
  have hN : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsquare : 2 * μ < (μ / 2) ^ 2 := by nlinarith
  have hstrict := mul_lt_mul_of_pos_left hsquare (half_pos hN)
  have hweak := mul_le_mul_of_nonneg_right hgood (sq_nonneg (μ / 2))
  nlinarith

end Submission.Lower.Random
