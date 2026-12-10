import FormalConjecturesUtil

/-!
# Negative continued fraction induction for the short-pole digits

This is an arithmetic reduction: `P` need not descend to reduced fractions.
The endpoint `α = 1` comes from a positive diagonal pair; a positive digit
acts on the increment `β = (b - a) / b` by `β ↦ 1 / (L + 1 - β)`.
-/

namespace Erdos571.Reduction

/-- The required closure holds for every digit, including `L = 1`. -/
def NCDigitClosed (P : ℕ → ℕ → Prop) : Prop :=
  ∀ {a b L : ℕ}, 0 < a → a ≤ b → 1 ≤ L → P a b →
    P (a + (L - 1) * b) (L * b + a)

/-- Combine ordinary densification (digit one) with the longer-digit construction. -/
theorem NCDigitClosed.of_one_and_ge_two {P : ℕ → ℕ → Prop}
    (one : ∀ {a b : ℕ}, 0 < a → a ≤ b → P a b → P a (b + a))
    (long : ∀ {a b L : ℕ}, 0 < a → a ≤ b → 2 ≤ L → P a b →
      P (a + (L - 1) * b) (L * b + a)) : NCDigitClosed P := by
  intro a b L ha hab hL hP
  rcases eq_or_lt_of_le hL with rfl | h
  · simpa using one ha hab hP
  · exact long ha hab h hP

/-- The new numerator of the increment is the entire old denominator. -/
theorem nc_digit_gap (a b : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (L * b + a) - (a + (L - 1) * b) = b := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
  omega

/-- The digit action on increments, also valid at `a = b` and `L = 1`. -/
theorem nc_digit_increment {a b L : ℕ} (ha : 0 < a) (hab : a ≤ b) (hL : 1 ≤ L) :
    (((L * b + a) - (a + (L - 1) * b) : ℕ) : ℝ) / (L * b + a : ℕ) =
      1 / ((L : ℝ) + 1 - ((b - a : ℕ) : ℝ) / b) := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (ha.trans_le hab).ne'
  rw [nc_digit_gap a b hL, Nat.cast_sub hab, Nat.cast_add, Nat.cast_mul]
  have he : (L : ℝ) + 1 - ((b : ℝ) - a) / b = (L * (b : ℝ) + a) / b := by
    field_simp [hb]
    ring
  rw [he, one_div_div]

/-- A natural-number form of the induction. For any `0 < u ≤ q`, the
witness need only have ratio `u / q`; no coprimality or scaling rule for `P`
is required. -/
theorem nc_digits_ratio {P : ℕ → ℕ → Prop} {A : ℕ}
    (hA : 0 < A) (base : P A A) (step : NCDigitClosed P)
    (u q : ℕ) (hu : 0 < u) (huq : u ≤ q) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ a * q = u * b := by
  induction q using Nat.strong_induction_on generalizing u with
  | h q ih =>
    rcases eq_or_lt_of_le huq with rfl | hlt
    · exact ⟨A, A, hA, le_rfl, base, Nat.mul_comm ..⟩
    · -- The positive increment has numerator `p = q - u`; recurse at denominator `p < q`.
      let p := q - u
      have hp : 0 < p := Nat.sub_pos_of_lt hlt
      have hpq : p < q := Nat.sub_lt (hu.trans hlt) hu
      -- Write `q = (k + 1) * p + r`, with `1 ≤ r ≤ p`. Thus `L = k + 1` is positive,
      -- and exact divisibility gives `r = p`, a diagonal predecessor, not an invalid zero.
      let k := (u - 1) / p
      let r := (u - 1) % p + 1
      have hr : 0 < r := Nat.succ_pos _
      have hrp : r ≤ p := Nat.mod_lt _ hp
      have hu' : u = r + k * p := by
        dsimp [r, k]
        have hm := Nat.mod_add_div' (u - 1) p
        omega
      have hq' : q = (k + 1) * p + r := by
        have hpu : p + u = q := Nat.sub_add_cancel huq
        rw [Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨a, b, ha, hab, hP, he⟩ := ih p hpq r hr hrp
      refine ⟨a + k * b, (k + 1) * b + a, by omega, ?_, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · simpa only [Nat.add_sub_cancel] using step (L := k + 1) ha hab (Nat.succ_pos k) hP
      · rw [hu', hq']
        nlinarith only [he]

/-- No digit closure is needed at the endpoint `α = 1`. -/
theorem nc_digits_endpoint {P : ℕ → ℕ → Prop} {A : ℕ} (hA : 0 < A) (base : P A A) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ ((1 : ℚ) : ℝ) = 2 - (a : ℝ) / b := by
  refine ⟨A, A, hA, le_rfl, base, ?_⟩
  have hn : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  norm_num [div_self hn]

/-- General diagonal-base reduction for all rational exponents in `[1,2)`. -/
theorem of_nc_digits {P : ℕ → ℕ → Prop} {A : ℕ}
    (hA : 0 < A) (base : P A A) (step : NCDigitClosed P)
    (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ (α : ℝ) = 2 - (a : ℝ) / b := by
  let x : ℚ≥0 := ⟨2 - α, sub_nonneg.mpr h₂.le⟩
  have hx : (x.num : ℚ) / x.den = 2 - α := (NNRat.cast_def (K := ℚ) x).symm
  have hu : 0 < x.num := NNRat.num_pos.mpr (show 0 < 2 - α from sub_pos.mpr h₂)
  have hq : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have huq : x.num ≤ x.den := by
    exact_mod_cast (div_le_one₀ hq).mp (show (x.num : ℚ) / x.den ≤ 1 by rw [hx]; linarith)
  obtain ⟨a, b, ha, hab, hP, he⟩ := nc_digits_ratio hA base step x.num x.den hu huq
  refine ⟨a, b, ha, hab, hP, ?_⟩
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (ha.trans_le hab).ne'
  have hdiv : (a : ℚ) / b = (x.num : ℚ) / x.den :=
    (div_eq_div_iff hb hq.ne').mpr (by exact_mod_cast he)
  have hα : α = 2 - (a : ℚ) / b := by rw [hdiv, hx]; ring
  simpa only [Rat.cast_sub, Rat.cast_ofNat, Rat.cast_div, Rat.cast_natCast] using
    congrArg ((↑) : ℚ → ℝ) hα

/-- Specialization for the base pair `(2, 2)`. -/
theorem of_nc_digits_two {P : ℕ → ℕ → Prop} (base : P 2 2) (step : NCDigitClosed P)
    (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ (α : ℝ) = 2 - (a : ℝ) / b :=
  of_nc_digits (by decide : 0 < 2) base step α h₁ h₂

end Erdos571.Reduction
