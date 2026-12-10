import Submission.E773.GramDefs

/-! Common-denominator major approximations for the coefficients of an ordered atom pair. -/

namespace E773.Gram

/-- Passing to a positive multiple of the denominator does not change the error:
if `Q = q * k`, multiply the integer numerator by `k` as well. -/
private lemma clear_factor {q Q : ℕ} {a : ℤ} {x w K : ℝ} (hQ : 0 < Q) (hd : q ∣ Q)
    (h : |x - a / (q : ℝ)| * w ≤ K) : ∃ A : ℤ, |x - A / (Q : ℝ)| * w ≤ K := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by rintro rfl; simp at hQ
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  refine ⟨a * (k : ℤ), ?_⟩
  simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ hk'] using h

/-- On a common denominator, the error budgets add for both signs. -/
private lemma err_add_sub {Q : ℕ} {a b : ℤ} {x y w K L : ℝ} (hw : 0 ≤ w)
    (hx : |x - a / (Q : ℝ)| * w ≤ K) (hy : |y - b / (Q : ℝ)| * w ≤ L) :
    |(x + y) - ((a + b : ℤ) : ℝ) / Q| * w ≤ K + L ∧
    |(x - y) - ((a - b : ℤ) : ℝ) / Q| * w ≤ K + L := by
  have h : (|x - a / (Q : ℝ)| + |y - b / (Q : ℝ)|) * w ≤ K + L := by
    rw [add_mul]
    exact add_le_add hx hy
  constructor
  · rw [Int.cast_add, add_div, add_sub_add_comm]
    exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) hw).trans h
  · rw [Int.cast_sub, sub_div, sub_sub_sub_comm]
    exact (mul_le_mul_of_nonneg_right (abs_sub _ _) hw).trans h

/-- Three individual major approximations for the coefficients in `fits` can be
put over the product of their denominators, of height at most `H ^ 3`. -/
theorem fits_of_maj {Y H : ℕ} {b : Pair} (hs : Maj Y H 2 (sig b))
    (hp : Maj Y H 1 (linP b)) (hh : Maj Y H 1 (linH b)) : ∃ r, fits Y (H ^ 3) b r := by
  obtain ⟨qS, hS, leS, s, es⟩ := hs
  obtain ⟨qP, hP, leP, p, ep⟩ := hp
  obtain ⟨qH, hH, leH, h, eh⟩ := hh
  let Q := qS * qP * qH
  have hQ : 0 < Q := Nat.mul_pos (Nat.mul_pos hS hP) hH
  have leQ : Q ≤ H ^ 3 := by
    simpa [Q, pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul leS leP) leH
  obtain ⟨A, eA⟩ := clear_factor (q := qS) hQ ⟨qP * qH, by dsimp [Q]; ac_rfl⟩ es
  obtain ⟨B, eB⟩ := clear_factor (q := qP) hQ ⟨qS * qH, by dsimp [Q]; ac_rfl⟩ ep
  obtain ⟨C, eC⟩ := clear_factor (q := qH) hQ ⟨qS * qP, by dsimp [Q]; ac_rfl⟩ eh
  have hbudget : (H : ℝ) ≤ (H ^ 3 : ℕ) := by
    exact_mod_cast (Nat.le_pow (a := H) (b := 3) (by decide))
  simp only [pow_one] at eB eC
  exact ⟨⟨Q, A, B, C, hQ⟩, leQ, eA.trans hbudget, eB.trans hbudget, eC.trans hbudget⟩

/-- The numerator for `tau` can use the very same denominator as the three
numerators in `fits`: take the product of the four atomic denominators. -/
theorem pair_fits_common_of_atomMaj {Y H : ℕ} {b : Pair} (hH : 2 ≤ H)
    (ha : Maj Y H 2 b.1.1) (hb : Maj Y H 1 b.1.2)
    (hc : Maj Y H 2 b.2.1) (hd : Maj Y H 1 b.2.2) :
    ∃ r, fits Y (H ^ 4) b r ∧
      ∃ t : ℤ, |tau b - t / (r.q : ℝ)| * (rootN Y : ℝ) ^ 2 ≤ (H ^ 4 : ℕ) := by
  obtain ⟨qA, hA, leA, a, ea⟩ := ha
  obtain ⟨qB, hB, leB, a', eb⟩ := hb
  obtain ⟨qC, hC, leC, c, ec⟩ := hc
  obtain ⟨qD, hD, leD, c', ed⟩ := hd
  let Q := qA * qB * qC * qD
  have hQ : 0 < Q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA hB) hC) hD
  have leQ : Q ≤ H ^ 4 := by
    simpa [Q, pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul leA leB) leC) leD
  obtain ⟨A, eA⟩ := clear_factor (q := qA) hQ ⟨qB * qC * qD, by dsimp [Q]; ac_rfl⟩ ea
  obtain ⟨B, eB⟩ := clear_factor (q := qB) hQ ⟨qA * qC * qD, by dsimp [Q]; ac_rfl⟩ eb
  obtain ⟨C, eC⟩ := clear_factor (q := qC) hQ ⟨qA * qB * qD, by dsimp [Q]; ac_rfl⟩ ec
  obtain ⟨D, eD⟩ := clear_factor (q := qD) hQ ⟨qA * qB * qC, by dsimp [Q]; ac_rfl⟩ ed
  simp only [pow_one] at eB eD
  obtain ⟨es, eδ⟩ := err_add_sub (sq_nonneg (rootN Y : ℝ)) eA eC
  obtain ⟨ep, eh⟩ := err_add_sub (Nat.cast_nonneg (rootN Y)) eB eD
  have et := (err_add_sub (sq_nonneg (rootN Y : ℝ)) eδ eδ).1
  have h4 : 4 * H ≤ H ^ 4 := calc
    4 * H ≤ 2 ^ 3 * H := Nat.mul_le_mul_right H (by decide)
    _ ≤ H ^ 3 * H := Nat.mul_le_mul_right H (Nat.pow_le_pow_left hH 3)
    _ = H ^ 4 := (pow_succ H 3).symm
  have hfour : (H : ℝ) + H + ((H : ℝ) + H) ≤ (H ^ 4 : ℕ) := by
    exact_mod_cast (show H + H + (H + H) ≤ H ^ 4 by omega)
  have htwo : (H : ℝ) + H ≤ (H ^ 4 : ℕ) := (le_add_of_nonneg_right (by positivity)).trans hfour
  refine ⟨⟨Q, A + C, B + D, B - D, hQ⟩, ⟨leQ, es.trans htwo, ep.trans htwo, eh.trans htwo⟩,
    2 * (A - C), ?_⟩
  simpa only [tau, two_mul] using et.trans hfour

/-- Atomic major bounds imply a simultaneous fit and a major bound on the cross coefficient. -/
theorem pair_fits_of_atomMaj {Y H : ℕ} {b : Pair} (hH : 2 ≤ H)
    (ha : Maj Y H 2 b.1.1) (hb : Maj Y H 1 b.1.2)
    (hc : Maj Y H 2 b.2.1) (hd : Maj Y H 1 b.2.2) :
    (∃ r, fits Y (H ^ 4) b r) ∧ Maj Y (H ^ 4) 2 (tau b) := by
  obtain ⟨r, hr, t, ht⟩ := pair_fits_common_of_atomMaj hH ha hb hc hd
  exact ⟨⟨r, hr⟩, r.q, r.q_pos, hr.1, t, ht⟩

end E773.Gram
