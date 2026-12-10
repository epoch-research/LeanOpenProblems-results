import Submission.ConverseDefs

/-!
# A finite upper bound for rough candidate primes

A rough predecessor has a prime divisor `q` with `p < q ^ r`. Writing
`p - 1 = a * q` bounds `a` by `q ^ (r - 1)`. We overcount by these pairs
and use a telescoping estimate for finite sums of negative real powers.
-/

namespace Erdos821Converse

open Erdos821Upper
open scoped BigOperators

/-- The finite power-sum estimate, obtained from concavity and telescoping. -/
lemma rough_sum_Icc_rpow_le (A : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∑ a ∈ Finset.Icc 1 A, (a : ℝ) ^ (-s)) ≤ (A : ℝ) ^ (1 - s) / (1 - s) := by
  have ht : 0 < 1 - s := sub_pos.mpr hs1
  have hstep (a : ℕ) :
      (1 - s) * ((a + 1 : ℕ) : ℝ) ^ (-s) ≤
        ((a + 1 : ℕ) : ℝ) ^ (1 - s) - (a : ℝ) ^ (1 - s) := by
    have h := (Real.concaveOn_rpow ht.le (by linarith : 1 - s ≤ 1)).le_slope_of_hasDerivAt
      (x := (a : ℝ)) (y := ((a + 1 : ℕ) : ℝ))
      (by simp) (by exact show 0 ≤ ((a + 1 : ℕ) : ℝ) from Nat.cast_nonneg _) (by simp)
      (Real.hasDerivAt_rpow_const (Or.inl (by positivity)))
    simpa only [slope_def_field, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      div_one, sub_sub_cancel_left] using h
  have hmul : (1 - s) * (∑ a ∈ Finset.Icc 1 A, (a : ℝ) ^ (-s)) ≤
      (A : ℝ) ^ (1 - s) := by
    induction A with
    | zero => simp [Real.zero_rpow ht.ne']
    | succ A ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h := hstep A
      nlinarith
  exact (le_div_iff₀ ht).mpr (by nlinarith [hmul])

/-- Every rough candidate is represented by one of the overcounted pairs. -/
lemma rough_pair_exists {n r p : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    (hp : p ∈ roughCandidates n r) :
    ∃ q ∈ n.primeFactors, ∃ a ∈ Finset.Icc 1 (q ^ (r - 1)), p = a * q + 1 := by
  classical
  obtain ⟨hpC, hpR⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, hpD⟩ := (mem_candidatePrimes hn).mp hpC
  obtain ⟨q, hqP, hqD, hqR⟩ : ∃ q, Nat.Prime q ∧ q ∣ p - 1 ∧ p < q ^ r := by
    simpa only [SmoothPred, not_forall, Classical.not_imp, not_le, exists_prop] using hpR
  obtain ⟨a, ha⟩ := hqD
  have hp2 := hpP.two_le
  have ha1 : 1 ≤ a := by
    by_contra h
    have haz : a = 0 := by omega
    simp [haz] at ha
    omega
  have haq : a * q = p - 1 := by simpa [Nat.mul_comm] using ha.symm
  have hpow : q ^ (r - 1) * q = q ^ r := by
    simpa only [pow_one] using Nat.pow_sub_mul_pow q hr
  have hau : a ≤ q ^ (r - 1) := by
    exact (Nat.mul_le_mul_right_iff hqP.pos).mp (by rw [haq, hpow]; omega)
  exact ⟨q, hqP.mem_primeFactors ((show q ∣ p - 1 from ⟨a, ha⟩).trans hpD) hn.ne', a,
    Finset.mem_Icc.mpr ⟨ha1, hau⟩, by omega⟩

/-- The exact cancellation of the exponent at the chosen cutoff. -/
lemma rough_scale_eq (q r : ℕ) (hq : 0 < q) (hr : 1 ≤ r) :
    (q : ℝ) ^ (-exponent r) *
      (((q ^ (r - 1) : ℕ) : ℝ) ^ (1 - exponent r) / (1 - exponent r)) =
    (2 * (r : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hqR.le, ← mul_div_assoc,
    ← Real.rpow_add hqR]
  have hexp : -exponent r + ((r - 1 : ℕ) : ℝ) * (1 - exponent r) = -(1 / 2 : ℝ) := by
    rw [Nat.cast_sub hr, Nat.cast_one]
    unfold exponent
    field_simp
    ring
  rw [hexp]
  have hdenom : 1 - exponent r = (2 * (r : ℝ))⁻¹ := by
    unfold exponent
    ring
  rw [hdenom, div_inv_eq_mul]
  ring

/-- The entire overcount associated with one prime factor has mass at most
`2 * r * q ^ (-1/2)`. -/
lemma rough_pair_sum_le (q r : ℕ) (hq : 0 < q) (hr : 1 ≤ r) :
    (∑ a ∈ Finset.Icc 1 (q ^ (r - 1)), ((a * q : ℕ) : ℝ) ^ (-exponent r)) ≤
      (2 * (r : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  calc
    (∑ a ∈ Finset.Icc 1 (q ^ (r - 1)), ((a * q : ℕ) : ℝ) ^ (-exponent r)) =
        (q : ℝ) ^ (-exponent r) *
          ∑ a ∈ Finset.Icc 1 (q ^ (r - 1)), (a : ℝ) ^ (-exponent r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg q), mul_comm]
    _ ≤ (q : ℝ) ^ (-exponent r) *
        (((q ^ (r - 1) : ℕ) : ℝ) ^ (1 - exponent r) / (1 - exponent r)) :=
      mul_le_mul_of_nonneg_left
        (rough_sum_Icc_rpow_le _ (exponent_pos hr) (exponent_lt_one hr))
        (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    _ = (2 * (r : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := rough_scale_eq q r hq hr

/-- A finite bound for the total weight of nonsmooth candidate primes.
The coefficient is exactly `2 * r`. -/
theorem rough_sum_le (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    (∑ p ∈ roughCandidates n r, weight r p) ≤
      (2 * (r : ℝ)) * ∑ q ∈ n.primeFactors, (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  let pairs : Finset (Σ _ : ℕ, ℕ) :=
    n.primeFactors.sigma (fun q => Finset.Icc 1 (q ^ (r - 1)))
  let toPrime : (Σ _ : ℕ, ℕ) → ℕ := fun qa => qa.2 * qa.1 + 1
  have hcover : roughCandidates n r ⊆ pairs.image toPrime := by
    intro p hp
    obtain ⟨q, hq, a, ha, hpa⟩ := rough_pair_exists hn hr hp
    exact Finset.mem_image.mpr
      ⟨⟨q, a⟩, Finset.mem_sigma.mpr ⟨hq, ha⟩, hpa.symm⟩
  have hw (p : ℕ) : 0 ≤ weight r p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    (∑ p ∈ roughCandidates n r, weight r p) ≤
        ∑ p ∈ pairs.image toPrime, weight r p :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => hw p)
    _ ≤ ∑ qa ∈ pairs, weight r (toPrime qa) :=
      Finset.sum_image_le_of_nonneg (fun p _ => hw p)
    _ = ∑ q ∈ n.primeFactors,
        ∑ a ∈ Finset.Icc 1 (q ^ (r - 1)), ((a * q : ℕ) : ℝ) ^ (-exponent r) := by
      rw [Finset.sum_sigma]
      simp [toPrime, weight]
    _ ≤ ∑ q ∈ n.primeFactors, (2 * (r : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Finset.sum_le_sum fun q hq =>
        rough_pair_sum_le q r (Nat.pos_of_mem_primeFactors hq) hr
    _ = (2 * (r : ℝ)) * ∑ q ∈ n.primeFactors, (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (Finset.mul_sum _ _ _).symm

end Erdos821Converse
