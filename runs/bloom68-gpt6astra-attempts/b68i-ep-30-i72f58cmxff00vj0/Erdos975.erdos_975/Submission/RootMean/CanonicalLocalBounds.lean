import Submission.RootMean.IdealLocalPolynomial
import Submission.RootMean.RootLifting
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
Uniform prime-power estimates and strict local positivity for the canonical
correction.  These statements are purely local and do not assert an infinite
Euler-product or a global summability theorem.
-/

open Polynomial Finset

namespace RootMean975

namespace CanonicalLocal

lemma mul_apply_prime_pow (a b : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (a * b) (p ^ k) = ∑ i ∈ range (k + 1), a (p ^ i) * b (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => a i * b j),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  change a (p ^ i) * b (p ^ k / p ^ i) = _
  rw [Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.pos]

lemma sum_range_truncate {a : ℕ → ℝ} {n : ℕ} (ha : ∀ i, n < i → a i = 0) (k : ℕ) :
    ∑ i ∈ range (k + 1), a i = ∑ i ∈ range (n + 1), if i ≤ k then a i else 0 := by
  have hleft : ∑ i ∈ range (k + 1), a i =
      ∑ i ∈ range (k + 1), if i ≤ k then a i else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [hleft]
  by_cases hkn : k ≤ n
  · apply sum_subset (range_mono (Nat.succ_le_succ hkn))
    intro i _ hi
    rw [if_neg (by simpa only [mem_range, Nat.lt_succ_iff] using hi)]
  · symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    have hin : n < i := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hi
    simp [ha i hin]

/-- A bounded sequence has an absolutely convergent local series at every prime. -/
lemma summable_norm_div_prime_pow {a : ℕ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖a k / (p : ℝ) ^ k‖) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).mul_left C
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgeom
  intro k
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hp0.le k),
    div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (inv_nonneg.mpr hp0.le) k)

lemma rhoReal_nonneg (f : ℤ[X]) (d : ℕ) : 0 ≤ rhoReal f d := by
  change (0 : ℝ) ≤ (rhoArithmetic f d : ℝ)
  positivity

end CanonicalLocal

variable (K : Type*) [Field K] [NumberField K]

/-- Only `[K:ℚ]+1` terms of the local convolution can survive. -/
theorem correction_prime_pow_finite_sum (f : ℤ[X]) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    correction K f (p ^ k) =
      ∑ i ∈ range (Module.finrank ℚ K + 1),
        if i ≤ k then idealCoeffInv K (p ^ i) * rhoReal f (p ^ (k - i)) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [correction, mul_comm, CanonicalLocal.mul_apply_prime_pow _ _ hp]
  apply CanonicalLocal.sum_range_truncate
  intro i hi
  rw [idealCoeffInv_prime_pow_eq_zero K p i hi, zero_mul]

/-- An explicit prime-power bound, from any uniform root bound at that prime. -/
theorem correction_prime_pow_abs_le_of_rho_bound (f : ℤ[X]) {p : ℕ} (hp : p.Prime)
    {B : ℝ} (hB : 0 ≤ B) (hroot : ∀ k : ℕ, (rho f (p ^ k) : ℝ) ≤ B) (k : ℕ) :
    |correction K f (p ^ k)| ≤
      ((Module.finrank ℚ K + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ Module.finrank ℚ K * B) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [correction_prime_pow_finite_sum K f hp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ (range (Module.finrank ℚ K + 1)).card • ((2 : ℝ) ^ Module.finrank ℚ K * B) := by
      apply sum_le_card_nsmul
      intro i _
      split_ifs
      · have hr : |rhoReal f (p ^ (k - i))| = (rho f (p ^ (k - i)) : ℝ) := by
          rw [rhoReal_apply f (pow_ne_zero _ hp.ne_zero)]
          exact abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul, hr]
        exact mul_le_mul (idealCoeffInv_prime_pow_abs_le K p i) (hroot _)
          (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
      · rw [abs_zero]
        exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hB
    _ = _ := by simp [nsmul_eq_mul]

/-- Each prime, including every bad prime, has a uniform bound in the exponent. -/
theorem correction_prime_pow_bounded_of_separable {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, |correction K f (p ^ k)| ≤ C := by
  obtain ⟨B, hB⟩ := rho_prime_pow_bounded_of_separable hf hp
  let C : ℝ := ((Module.finrank ℚ K + 1 : ℕ) : ℝ) *
    ((2 : ℝ) ^ Module.finrank ℚ K * ((B : ℝ) + 1))
  refine ⟨C, by dsimp [C]; positivity, fun k => ?_⟩
  apply correction_prime_pow_abs_le_of_rho_bound K f hp (by positivity)
  intro j
  exact (Nat.cast_le.mpr (hB j)).trans (by linarith)

theorem correction_prime_pow_bounded_of_irreducible {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) {p : ℕ} (hp : p.Prime) :
    ∃ C > (0 : ℝ), ∀ k : ℕ, |correction K f (p ^ k)| ≤ C :=
  correction_prime_pow_bounded_of_separable K (separable_rat_map hf hd) hp

/-- Local absolute convergence at every prime. -/
theorem summable_norm_correction_prime_pow_div {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖correction K f (p ^ k) / (p : ℝ) ^ k‖) := by
  obtain ⟨C, _, hC⟩ := correction_prime_pow_bounded_of_separable K hf hp
  exact CanonicalLocal.summable_norm_div_prime_pow hC hp

namespace CanonicalLocal

lemma mul_apply_prime_pow_div (a b : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (a * b) (p ^ k) / (p : ℝ) ^ k =
      ∑ i ∈ range (k + 1),
        (a (p ^ i) / (p : ℝ) ^ i) * (b (p ^ (k - i)) / (p : ℝ) ^ (k - i)) := by
  rw [mul_apply_prime_pow a b hp, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma tsum_mul_prime_pow_div (a b : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (ha : Summable (fun k : ℕ => ‖a (p ^ k) / (p : ℝ) ^ k‖))
    (hb : Summable (fun k : ℕ => ‖b (p ^ k) / (p : ℝ) ^ k‖)) :
    (∑' k : ℕ, (a * b) (p ^ k) / (p : ℝ) ^ k) =
      (∑' k : ℕ, a (p ^ k) / (p : ℝ) ^ k) *
        (∑' k : ℕ, b (p ^ k) / (p : ℝ) ^ k) := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb]
  exact tsum_congr (mul_apply_prime_pow_div a b hp)

/-- Removing a zero linear term improves the local absolute sum to `O(p⁻²)`. -/
lemma tsum_norm_div_prime_pow_succ_le {a : ℕ → ℝ} {C : ℝ} (ha : ∀ k, |a k| ≤ C)
    (ha1 : a 1 = 0) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, ‖a (k + 1) / (p : ℝ) ^ (k + 1)‖) ≤ 2 * C / (p : ℝ) ^ 2 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
  have hr1 : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hC : 0 ≤ C := (abs_nonneg (a 0)).trans (ha 0)
  have hmajor := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (C / (p : ℝ) ^ 2)
  have htail : Summable (fun k : ℕ => ‖a (k + 2) / (p : ℝ) ^ (k + 2)‖) :=
    (summable_nat_add_iff 2).mpr (summable_norm_div_prime_pow ha hp)
  have hbound (k : ℕ) : ‖a (k + 2) / (p : ℝ) ^ (k + 2)‖ ≤
      C / (p : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ k := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hp0.le _)]
    calc
      _ ≤ C / (p : ℝ) ^ (k + 2) :=
        div_le_div_of_nonneg_right (ha _) (pow_nonneg hp0.le _)
      _ = _ := by simp [pow_add, div_eq_mul_inv, mul_comm, mul_left_comm, inv_pow]
  have hsum := Summable.tsum_le_tsum hbound htail hmajor.summable
  rw [hmajor.tsum_eq] at hsum
  have hrhalf : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    apply (inv_le_iff_one_le_mul₀ hp0).mpr
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hinv : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (sub_pos.mpr hr1)).mpr (by linarith)
  have hlast : C / (p : ℝ) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 * C / (p : ℝ) ^ 2 := by
    calc
      _ ≤ C / (p : ℝ) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hinv (div_nonneg hC (pow_nonneg hp0.le _))
      _ = _ := by ring
  have hs : Summable (fun k : ℕ => ‖a (k + 1) / (p : ℝ) ^ (k + 1)‖) :=
    (summable_nat_add_iff 1).mpr (summable_norm_div_prime_pow ha hp)
  rw [hs.tsum_eq_zero_add]
  simpa [ha1, Nat.add_assoc] using hsum.trans hlast

end CanonicalLocal

theorem summable_norm_rhoReal_prime_pow_div {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖rhoReal f (p ^ k) / (p : ℝ) ^ k‖) := by
  obtain ⟨B, hB⟩ := rho_prime_pow_bounded_of_separable hf hp
  apply CanonicalLocal.summable_norm_div_prime_pow (C := (B : ℝ)) _ hp
  intro k
  rw [abs_of_nonneg (CanonicalLocal.rhoReal_nonneg f _),
    rhoReal_apply f (pow_ne_zero _ hp.ne_zero)]
  exact_mod_cast hB k

lemma tsum_rhoReal_prime_pow_div_pos {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    0 < ∑' k : ℕ, rhoReal f (p ^ k) / (p : ℝ) ^ k := by
  have hs := (summable_norm_rhoReal_prime_pow_div hf hp).of_norm
  have h := hs.le_tsum 0 (fun j _ =>
    div_nonneg (CanonicalLocal.rhoReal_nonneg f _) (pow_nonneg (Nat.cast_nonneg p) j))
  have h1 : (1 : ℝ) ≤ ∑' k : ℕ, rhoReal f (p ^ k) / (p : ℝ) ^ k := by
    simpa [rhoReal_apply f one_ne_zero] using h
  exact lt_of_lt_of_le zero_lt_one h1

/-- Exact local factorization at `s = 1`, with all convergence obligations discharged. -/
theorem tsum_correction_prime_pow_div_eq {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, correction K f (p ^ k) / (p : ℝ) ^ k) =
      (∑' k : ℕ, rhoReal f (p ^ k) / (p : ℝ) ^ k) *
        (∑' k : ℕ, idealCoeffInv K (p ^ k) / (p : ℝ) ^ k) := by
  let : Fact p.Prime := ⟨hp⟩
  exact CanonicalLocal.tsum_mul_prime_pow_div (rhoReal f) (idealCoeffInv K) hp
    (summable_norm_rhoReal_prime_pow_div hf hp) (summable_norm_idealCoeffInv_prime_pow_div K p)

/-- Every local correction sum is strictly positive, including the bad primes. -/
theorem tsum_correction_prime_pow_div_pos {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    0 < ∑' k : ℕ, correction K f (p ^ k) / (p : ℝ) ^ k := by
  let : Fact p.Prime := ⟨hp⟩
  rw [tsum_correction_prime_pow_div_eq K hf hp]
  exact mul_pos (tsum_rhoReal_prime_pow_div_pos hf hp)
    (tsum_idealCoeffInv_prime_pow_div_pos K p)

/-- The usable quadratic local absolute-sum estimate. -/
theorem correction_prime_pow_tsum_norm_le (f : ℤ[X]) {p : ℕ} (hp : p.Prime)
    {C : ℝ} (hC : ∀ k : ℕ, |correction K f (p ^ k)| ≤ C)
    (hzero : correction K f p = 0) :
    (∑' k : ℕ, ‖correction K f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ≤
      2 * C / (p : ℝ) ^ 2 :=
  CanonicalLocal.tsum_norm_div_prime_pow_succ_le hC (by simpa using hzero) hp

theorem summable_norm_correction_prime_pow_succ_div {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖correction K f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) :=
  (summable_nat_add_iff 1).mpr (summable_norm_correction_prime_pow_div K hf hp)

/-- The equivalent `1 +` positive-exponent version used in Euler products. -/
theorem one_add_tsum_correction_prime_pow_succ_div_pos {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {p : ℕ} (hp : p.Prime) :
    0 < 1 + ∑' k : ℕ, correction K f (p ^ (k + 1)) / (p : ℝ) ^ (k + 1) := by
  have h := (summable_norm_correction_prime_pow_div K hf hp).of_norm.tsum_eq_zero_add
  simp only [pow_zero, correction_one, div_one] at h
  rw [← h]
  exact tsum_correction_prime_pow_div_pos K hf hp

end RootMean975
