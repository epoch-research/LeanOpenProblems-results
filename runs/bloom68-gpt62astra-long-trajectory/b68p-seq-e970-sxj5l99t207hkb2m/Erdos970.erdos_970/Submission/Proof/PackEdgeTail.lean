import Submission.Proof.HighTailMertens
import Mathlib.Analysis.PSeries

/-! # Reciprocal-square tails for the conflict estimate -/

namespace Erdos970.Research.Brun.Pack
open Finset Real

/-- A single dyad: use the bounded-error Mertens estimate for one reciprocal,
and the lower endpoint for the other. -/
private theorem prime_sq_dyad {y : ℕ} (hy : 1 < y) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < p ∧ p ≤ 2*y) :
    (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ 10 / ((y : ℝ) * log y) := by
  have hy' : 1 < (y : ℝ) := Nat.one_lt_cast.mpr hy
  have hy₀ := zero_lt_one.trans hy'
  have hL := log_pos hy'
  have h := HighTail.log_mul_prime_mass_le (by omega : 1 ≤ y) (by omega : y ≤ 2*y) hP
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hy₀.ne'] at h
  have hrec : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 10 / log y := by
    apply (le_div_iff₀ hL).mpr
    linarith only [h, log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)),
      log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))]
  calc
    _ ≤ ∑ p ∈ P, (y : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      rw [sq, mul_inv]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hy₀ (Nat.cast_le.mpr (hP p hp).2.1.le)) (by positivity)
    _ = (y : ℝ)⁻¹ * ∑ p ∈ P, (p : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ (y : ℝ)⁻¹ * (10 / log y) := mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = _ := by ring

/-- Induct on the number of doublings remaining. After the first dyad the
same estimate with lower endpoint `2*y` costs at most half the allowance. -/
private theorem prime_sq_doublings (n : ℕ) {y : ℕ} (hy : 1 < y) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < p ∧ p ≤ 2^n*y) :
    (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ 20 / ((y : ℝ) * log y) := by
  induction n generalizing y P with
  | zero =>
    have hnil : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨_, hlo, hhi⟩ := hP p hp
      simpa using (not_le.mpr hlo) (by simpa using hhi)
    rw [hnil, sum_empty]
    exact div_nonneg (by norm_num) (mul_nonneg y.cast_nonneg (log_natCast_nonneg y))
  | succ n ih =>
    let A := P.filter (· ≤ 2*y)
    let B := P.filter (fun p => ¬p ≤ 2*y)
    have hA := prime_sq_dyad hy (P := A) (fun p hp =>
      ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩)
    have hB := ih (y := 2*y) (P := B) (by omega) (by
      intro p hp
      obtain ⟨hpP, hgt⟩ := mem_filter.mp hp
      refine ⟨(hP p hpP).1, lt_of_not_ge hgt, ?_⟩
      simpa only [pow_succ, mul_assoc] using (hP p hpP).2.2)
    have hy' : 1 < (y : ℝ) := Nat.one_lt_cast.mpr hy
    have hy₀ := zero_lt_one.trans hy'
    have hL := log_pos hy'
    have hlog : log y ≤ log (2 * (y : ℝ)) := log_le_log hy₀ (by linarith)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hB
    have hB' : (∑ p ∈ B, ((p : ℝ)^2)⁻¹) ≤ 10 / ((y : ℝ) * log y) := calc
      _ ≤ _ := hB
      _ ≤ 20 / (2 * (y : ℝ) * log y) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = _ := by ring
    have hsplit : (∑ p ∈ A, ((p : ℝ)^2)⁻¹) + (∑ p ∈ B, ((p : ℝ)^2)⁻¹) = _ :=
      sum_filter_add_sum_filter_not P (· ≤ 2*y) (fun p => ((p : ℝ)^2)⁻¹)
    rw [← hsplit]
    exact (add_le_add hA hB').trans_eq (by ring)

/-- Uniform tail bound for *any* finite set of primes above `y`. -/
theorem prime_inv_sq_tail {y : ℕ} (hy : 1 < y) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ y < p) :
    (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ 20 / ((y : ℝ) * log y) := by
  let n := P.sup id
  apply prime_sq_doublings n hy
  intro p hp
  have hpn : p ≤ n := le_sup (f := id) hp
  exact ⟨(hP p hp).1, (hP p hp).2, (hpn.trans n.lt_two_pow_self.le).trans
    (Nat.le_mul_of_pos_right _ (by omega))⟩

/-- No primality is needed beyond the large row cutoff. -/
theorem integer_inv_sq_tail {z : ℝ} (hz : 0 < z) {N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, z < p ∧ p < N) : (∑ p ∈ P, ((p : ℝ)^2)⁻¹) ≤ 2 / z := by
  calc
    _ ≤ ∑ p ∈ Ioo ⌊z⌋₊ N, ((p : ℝ)^2)⁻¹ := sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_Ioo.mpr ⟨(Nat.floor_lt hz.le).mpr (hP p hp).1, (hP p hp).2⟩) (by intros; positivity)
    _ ≤ _ := sum_Ioo_inv_sq_le (α := ℝ) _ _
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hz (Nat.lt_floor_add_one z).le

end Erdos970.Research.Brun.Pack
