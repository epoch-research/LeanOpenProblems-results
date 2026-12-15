import FormalConjecturesUtil

/-!
# The two-branch rational orbit

Starting at `1 / 2`, the left and right fractional-linear maps generate exactly
those rational numbers in the open interval `(0, 1)`.  The completeness proof
uses strong induction on the reduced denominator.
-/

namespace E571Orbit

/-- Finite closure of `1/2` under the two stated transformations. -/
inductive Orbit : ℚ → Prop
  | seed : Orbit (1 / 2)
  | left {x : ℚ} : Orbit x → Orbit (x / (1 + x))
  | right {x : ℚ} : Orbit x → Orbit (1 / (2 - x))

/-- Inverting a rational in `(0,1)` strictly lowers its reduced denominator. -/
lemma den_inv_lt_den {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    x⁻¹.den < x.den := by
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
  have hden_pos : 0 < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hnum_lt_q : (x.num : ℚ) < (x.den : ℚ) := by
    calc
      (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      _ < 1 * x.den := mul_lt_mul_of_pos_right hx1 hden_pos
      _ = x.den := one_mul _
  have hnum_lt : x.num < (x.den : ℤ) := by exact_mod_cast hnum_lt_q
  rw [Rat.den_inv_of_ne_zero (ne_of_gt hx0)]
  have h : (x.num.natAbs : ℤ) < (x.den : ℤ) := by
    rw [Int.natAbs_of_nonneg hnum_pos.le]
    exact hnum_lt
  exact_mod_cast h

/-- An algebraic form of the left inverse, valid whenever `x < 1`. -/
lemma left_inverse_eq_inv_sub_one {x : ℚ} (hx1 : x < 1) :
    x / (1 - x) = (1 - x)⁻¹ - 1 := by
  have hne : 1 - x ≠ 0 := by linarith
  field_simp
  ring

/-- Taking the complement preserves the reduced denominator and subtracts the numerator. -/
lemma num_one_sub (x : ℚ) : (1 - x).num = (x.den : ℤ) - x.num := by
  have h := Rat.substr_num_den' (1 : ℚ) x
  simp only [Rat.one_den, Rat.one_num, Nat.cast_one, one_mul, mul_one] at h
  have hden : (1 - x).den = x.den := by simp
  rw [hden] at h
  have hd : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  exact mul_right_cancel₀ hd h

/-- For reduced `x = p/q` in `(0,1)`, the left inverse has denominator `q-p`. -/
lemma den_left_inverse_eq {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x / (1 - x)).den = x.den - x.num.natAbs := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
  have hnum_nat_lt : x.num.natAbs < x.den := by
    have h := den_inv_lt_den hx0 hx1
    rwa [Rat.den_inv_of_ne_zero (ne_of_gt hx0)] at h
  have hnum_lt : x.num < (x.den : ℤ) := by
    have h := Int.ofNat_lt.mpr hnum_nat_lt
    rw [Int.natAbs_of_nonneg hnum_pos.le] at h
    exact h
  rw [left_inverse_eq_inv_sub_one hx1]
  have hden : ((1 - x)⁻¹ - 1).den = ((1 - x)⁻¹).den := by simp
  rw [hden, Rat.den_inv_of_ne_zero (ne_of_gt h1x_pos), num_one_sub]
  apply Int.ofNat_inj.mp
  rw [Int.natAbs_of_nonneg (by omega), Nat.cast_sub (Nat.le_of_lt hnum_nat_lt),
    Int.natAbs_of_nonneg hnum_pos.le]

/-- For reduced nonzero `x = p/q`, the right inverse has denominator `|p|`. -/
lemma den_right_inverse_eq {x : ℚ} (hx : x ≠ 0) :
    (2 - 1 / x).den = x.num.natAbs := by
  simp [one_div, Rat.den_inv_of_ne_zero hx]

/-- The denominator of the left inverse is strictly smaller. -/
lemma den_left_inverse_lt_den {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x / (1 - x)).den < x.den := by
  rw [den_left_inverse_eq hx0 hx1]
  exact Nat.sub_lt x.den_pos (Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hx0)))

/-- The denominator of the right inverse is strictly smaller. -/
lemma den_right_inverse_lt_den {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    (2 - 1 / x).den < x.den := by
  rw [den_right_inverse_eq (ne_of_gt hx0)]
  have h := den_inv_lt_den hx0 hx1
  rwa [Rat.den_inv_of_ne_zero (ne_of_gt hx0)] at h

/-- Every rational strictly between zero and one belongs to the finite orbit. -/
theorem all_rationals_in_unit_interval :
    ∀ x : ℚ, 0 < x → x < 1 → Orbit x := by
  have main (n : ℕ) : ∀ x : ℚ, x.den = n → 0 < x → x < 1 → Orbit x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hden hx0 hx1
      rcases lt_trichotomy x (1 / 2 : ℚ) with hleft | heq | hright
      · have h1x : 0 < 1 - x := by linarith
        have hy0 : 0 < x / (1 - x) := div_pos hx0 h1x
        have hy1 : x / (1 - x) < 1 := by
          apply (div_lt_one₀ h1x).2
          linarith
        have hsmall : (x / (1 - x)).den < n := by
          simpa [← hden] using den_left_inverse_lt_den hx0 hx1
        have hy : Orbit (x / (1 - x)) :=
          ih _ hsmall _ rfl hy0 hy1
        have hrec : (x / (1 - x)) / (1 + x / (1 - x)) = x := by
          have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x
          have hy_ne : 1 + x / (1 - x) ≠ 0 := by linarith
          field_simp
          ring
        rw [← hrec]
        exact Orbit.left hy
      · rw [heq]
        exact Orbit.seed
      · have hdiv_lt : 1 / x < 2 := by
          apply (div_lt_iff₀ hx0).2
          linarith
        have hdiv_gt : 1 < 1 / x := by
          apply (lt_div_iff₀ hx0).2
          linarith
        have hy0 : 0 < 2 - 1 / x := by linarith
        have hy1 : 2 - 1 / x < 1 := by linarith
        have hsmall : (2 - 1 / x).den < n := by
          simpa [← hden] using den_right_inverse_lt_den hx0 hx1
        have hy : Orbit (2 - 1 / x) := ih _ hsmall _ rfl hy0 hy1
        have hrec : 1 / (2 - (2 - 1 / x)) = x := by
          simp [one_div]
        rw [← hrec]
        exact Orbit.right hy
  intro x hx0 hx1
  exact main x.den x rfl hx0 hx1

/-- Every rational in the generated orbit stays in the open unit interval. -/
theorem Orbit.mem_unit_interval {x : ℚ} (h : Orbit x) : 0 < x ∧ x < 1 := by
  induction h with
  | seed => norm_num
  | @left x h ih =>
    have hden : 0 < 1 + x := by linarith [ih.1]
    constructor
    · exact div_pos ih.1 hden
    · apply (div_lt_one₀ hden).2
      linarith
  | @right x h ih =>
    have hden : 0 < 2 - x := by linarith [ih.2]
    constructor
    · exact div_pos (by norm_num) hden
    · apply (div_lt_one₀ hden).2
      linarith [ih.2]

/-- A rational is generated by the two maps if and only if it lies in `(0,1)`. -/
theorem orbit_iff (x : ℚ) : Orbit x ↔ 0 < x ∧ x < 1 := by
  constructor
  · exact Orbit.mem_unit_interval
  · rintro ⟨hx0, hx1⟩
    exact all_rationals_in_unit_interval x hx0 hx1


end E571Orbit
