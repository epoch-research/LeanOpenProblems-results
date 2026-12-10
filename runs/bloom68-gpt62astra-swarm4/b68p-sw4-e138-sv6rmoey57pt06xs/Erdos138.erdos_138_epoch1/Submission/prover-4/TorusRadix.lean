import FormalConjecturesUtil

/-! # Radix coordinates for the torus construction in Erdős problem 138 -/

namespace Torus138

/-- The `i`-th coordinate of the radix direction. -/
noncomputable def radixTheta (D R : ℕ) (i : Fin D) : ℝ :=
  1 / (R : ℝ) ^ (i.val + 1)

/-- The shift before dilating the torus by `q`. -/
noncomputable def radixShift (D R q : ℕ) : ℝ :=
  1 / (2 * (q : ℝ) * (R : ℝ) ^ D)

/-- A nonintegral fraction with denominator `d` is at least `1/d` from every integer. -/
private theorem div_dist_of_not_dvd {d m : ℕ} (hd : 0 < d) (hm : ¬ d ∣ m) (z : ℤ) :
    1 / (d : ℝ) ≤ |(m : ℝ) / d - (z : ℝ)| := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hne : (m : ℤ) - (d : ℤ) * z ≠ 0 := fun heq ↦
    hm (Int.natCast_dvd_natCast.mp ⟨z, sub_eq_zero.mp heq⟩)
  rw [div_sub' hd'.ne', abs_div, abs_of_pos hd']
  apply div_le_div_of_nonneg_right _ hd'.le
  exact_mod_cast Int.one_le_abs hne

/-- Every positive step smaller than `R^D` has a coordinate at distance at least `1/R`
from every integer. The coordinate is the largest `j` for which `R^j ∣ l`. -/
theorem radixTheta_separation {D R l : ℕ} (hR : 2 ≤ R) (hl : 0 < l) (hbound : l < R ^ D) :
    ∃ i : Fin D, ∀ z : ℤ, 1 / (R : ℝ) ≤ |(l : ℝ) * radixTheta D R i - (z : ℝ)| := by
  obtain ⟨j, t, ht, hlt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hl.ne' R (by omega)
  have hj : j < D := by
    by_contra! hDj
    exact hbound.not_ge ((pow_le_pow_right₀ (by omega : 1 ≤ R) hDj).trans
      (Nat.le_of_dvd hl ⟨t, hlt⟩))
  refine ⟨⟨j, hj⟩, fun z ↦ ?_⟩
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have hcoord : (l : ℝ) * radixTheta D R ⟨j, hj⟩ = (t : ℝ) / R := by
    simp only [hlt, Nat.cast_mul, Nat.cast_pow, radixTheta, pow_succ, mul_one_div]
    exact mul_div_mul_left _ _ (pow_ne_zero j hR')
  rw [hcoord]
  exact div_dist_of_not_dvd (by omega) ht z

section Fract

variable {α : Type*} [Ring α] [LinearOrder α] [IsOrderedRing α] [FloorRing α]

/-- Taking a fractional part before a natural dilation does not change the result modulo one. -/
theorem fract_nat_mul_fract (q : ℕ) (x : α) :
    Int.fract ((q : α) * Int.fract x) = Int.fract ((q : α) * x) := by
  change Int.fract ((q : α) * (x - (⌊x⌋ : α))) = _
  simpa only [mul_sub, Int.cast_mul, Int.cast_natCast] using
    Int.fract_sub_intCast ((q : α) * x) ((q : ℤ) * ⌊x⌋)

/-- An affine progression modulo one can use fractional representatives for both inputs. -/
theorem fract_add_nat_mul_fract (t : ℕ) (x β : α) :
    Int.fract (Int.fract x + (t : α) * Int.fract β) = Int.fract (x + (t : α) * β) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-⌊x⌋ - (t : ℤ) * ⌊β⌋, ?_⟩
  simp only [Int.fract, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast, mul_sub]
  abel

end Fract

/-- The `i`-th shifted coordinate at time `n`, after dilation by `q` modulo one. -/
noncomputable def radixHeight (D R q n : ℕ) (i : Fin D) : ℝ :=
  Int.fract ((q : ℝ) * Int.fract (radixShift D R q + (n : ℝ) * radixTheta D R i))

private theorem fract_bounds_of_dist {x ε : ℝ} (h : ∀ z : ℤ, ε ≤ |x - (z : ℝ)|) :
    ε ≤ Int.fract x ∧ ε ≤ 1 - Int.fract x := by
  constructor
  · simpa only [Int.self_sub_floor, Int.abs_fract] using h ⌊x⌋
  · simpa only [Int.cast_add, Int.cast_one, ← sub_sub, Int.self_sub_floor,
      abs_sub_comm (Int.fract x) 1, Int.abs_one_sub_fract] using h (⌊x⌋ + 1)

/-- Each shifted coordinate stays at least `1/(2 R^D)` from both ends of the unit interval. -/
theorem radixHeight_bounds {D R q : ℕ} (hR : 0 < R) (hq : 0 < q) (n : ℕ) (i : Fin D) :
    1 / (2 * (R : ℝ) ^ D) ≤ radixHeight D R q n i ∧
    1 / (2 * (R : ℝ) ^ D) ≤ 1 - radixHeight D R q n i := by
  let A := R ^ D
  let k := D - (i.val + 1)
  let m := q * n * R ^ k
  have hpow : (R : ℝ) ^ D = (R : ℝ) ^ (i.val + 1) * (R : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt i.isLt)]
  -- With common denominator `2*A`, the shift contributes `1` and the step contributes `2*m`.
  have hrepr : (q : ℝ) * (radixShift D R q + (n : ℝ) * radixTheta D R i) =
      ((2 * m + 1 : ℕ) : ℝ) / (2 * A : ℕ) := by
    have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp only [radixShift, radixTheta, A, m, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, hpow]
    field_simp [hR', hq']
    ring
  have hd : 0 < 2 * A := by dsimp [A]; positivity
  have hm : ¬ 2 * A ∣ 2 * m + 1 := by
    intro h
    have : 2 ∣ 2 * m + 1 := dvd_trans (dvd_mul_right 2 A) h
    omega
  rw [radixHeight, fract_nat_mul_fract, hrepr]
  simpa only [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    fract_bounds_of_dist (div_dist_of_not_dvd hd hm)

end Torus138
