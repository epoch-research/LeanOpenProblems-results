import FormalConjecturesUtil

/-! # Finite inequalities for the extremal book bound -/

open Finset
open scoped BigOperators
namespace E713

/-- Weighted harmonic-degree bound; zero weights need no positive denominator. -/
theorem weightedHarmonic_aux {V : Type*} (s : Finset V) (d z : V → ℝ) {t : ℝ}
    (hd : ∀ v ∈ s, 0 ≤ d v) (hz : ∀ v ∈ s, 0 ≤ z v)
    (hpos : ∀ v ∈ s, 0 < d v → 0 < z v)
    (ht : 0 ≤ t) (hav : (∑ v ∈ s, d v * z v) ≤ t * ∑ v ∈ s, d v) :
    (∑ v ∈ s, d v) ^ 2 ≤ (s.card : ℝ) * t * ∑ v ∈ s, d v ^ 2 / z v := by
  let S := ∑ v ∈ s, d v
  let A := ∑ v ∈ s, Real.sqrt (d v)
  let P := ∑ v ∈ s, d v * Real.sqrt (d v)
  let B := ∑ v ∈ s, d v * z v
  let H := ∑ v ∈ s, d v ^ 2 / z v
  have hS : 0 ≤ S := sum_nonneg hd
  have hA : 0 ≤ A := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hP : 0 ≤ P := sum_nonneg fun v hv => mul_nonneg (hd v hv) (Real.sqrt_nonneg _)
  have hH : 0 ≤ H := sum_nonneg fun v hv => div_nonneg (sq_nonneg _) (hz v hv)
  have h1 : A^2 ≤ (s.card : ℝ) * S := by
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) s (r := fun i => Real.sqrt (d i))
      (f := fun _ => 1) (g := d) (fun i _ => by norm_num) hd (fun i hi => by simp [hd i hi])
    simpa only [sum_const, nsmul_eq_mul, mul_one, A, S] using hc
  have h2 : S^2 ≤ A * P := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := d) (f := fun v => Real.sqrt (d v))
      (g := fun v => d v * Real.sqrt (d v)) (fun _ _ => Real.sqrt_nonneg _)
      (fun v hv => mul_nonneg (hd v hv) (Real.sqrt_nonneg _))
    intro v hv
    nlinarith [Real.sq_sqrt (hd v hv)]
  have h3 : P^2 ≤ H * B := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun v => d v * Real.sqrt (d v)) (f := fun v => d v ^ 2 / z v)
      (g := fun v => d v * z v) (fun v hv => div_nonneg (sq_nonneg _) (hz v hv))
      (fun v hv => mul_nonneg (hd v hv) (hz v hv))
    intro v hv
    rcases (hd v hv).eq_or_lt with he | h
    · simp [← he]
    · rw [mul_pow, Real.sq_sqrt h.le]
      exact le_of_eq (by field_simp [(hpos v hv h).ne'])
  change S^2 ≤ (s.card : ℝ) * t * H
  rcases hS.eq_or_lt with h0 | hS'
  · simp only [← h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · apply le_of_mul_le_mul_right (a := S^2) _ (by positivity)
    calc
      _ = (S^2)^2 := by ring
      _ ≤ (A * P)^2 := by gcongr
      _ = A^2 * P^2 := mul_pow ..
      _ ≤ ((s.card : ℝ) * S) * (H * B) := mul_le_mul h1 h3 (sq_nonneg _) (by positivity)
      _ ≤ ((s.card : ℝ) * S) * (H * (t * S)) := by gcongr
      _ = _ := by ring

/-- Division form, convenient when inserting the edge count by the handshake lemma. -/
theorem weightedHarmonic {V : Type*} (s : Finset V) (d z : V → ℝ) {t : ℝ}
    (hd : ∀ v ∈ s, 0 ≤ d v) (hz : ∀ v ∈ s, 0 ≤ z v)
    (hpos : ∀ v ∈ s, 0 < d v → 0 < z v)
    (ht : 0 ≤ t) (hav : (∑ v ∈ s, d v * z v) ≤ t * ∑ v ∈ s, d v) :
    (∑ v ∈ s, d v) ^ 2 / ((s.card : ℝ) * t) ≤ ∑ v ∈ s, d v ^ 2 / z v := by
  exact div_le_of_le_mul₀ (by positivity) (Finset.sum_nonneg fun v hv =>
    div_nonneg (sq_nonneg _) (hz v hv)) (by
      rw [mul_comm]
      exact weightedHarmonic_aux s d z hd hz hpos ht hav)

end E713
