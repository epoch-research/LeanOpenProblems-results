import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Euclidean induction for rational Turán exponents

A state `(a, b)` has exponent `2 - a/b`, or equivalently defect `ε = 1 - a/b`
above exponent `1`. Subdividing with length `k = l + 1` sends the defect to
`1 / (l + 2 - ε)`. The inverse step on a positive fraction `p/q` is ceiling
Euclidean division, with a strictly smaller numerator. None of the induction
assumptions refer to a particular graph construction.
-/

namespace Erdos571
namespace RationalStep

/-- The defect update for the positive-length subdivision step. -/
theorem epsilon_step (a b l : ℕ) (hb : 0 < b) :
    1 - ((a + l * b : ℕ) : ℝ) / (a + (l + 1) * b : ℕ) =
      1 / ((l : ℝ) + 2 - (1 - (a : ℝ) / b)) := by
  push_cast
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hden : 0 < (a : ℝ) + ((l : ℝ) + 1) * b := by positivity
  have he : (l : ℝ) + 2 - (1 - (a : ℝ) / b) = ((a : ℝ) + ((l : ℝ) + 1) * b) / b := by
    field_simp
    ring
  rw [he, one_div_div]
  field_simp [hden.ne']
  ring

/-- For defect `p/q > 0`, the previous defect is `r/p`, with
`r = ⌈q/p⌉ * p - q`. Exact division returns the zero defect. -/
theorem exists_predecessor {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∃ l r : ℕ, l + 2 = q ⌈/⌉ p ∧ r < p ∧ r + q = (l + 2) * p ∧ (r = 0 ↔ p ∣ q) := by
  have hceil (t : ℕ) : q ⌈/⌉ p ≤ t ↔ q ≤ t * p := by
    rw [ceilDiv_le_iff_le_mul hp, Nat.mul_comm]
  have hm : 2 ≤ q ⌈/⌉ p := by
    by_contra! h
    exact hpq.not_ge <| by simpa using (hceil 1).mp (by omega)
  let l := q ⌈/⌉ p - 2
  have hl : l + 2 = q ⌈/⌉ p := Nat.sub_add_cancel hm
  have hhi := (hceil _).mp hl.ge
  have hlo : (l + 1) * p < q := by
    by_contra! h
    have := (hceil _).mpr h
    omega
  let r := (l + 2) * p - q
  have hr : r + q = (l + 2) * p := Nat.sub_add_cancel hhi
  have hlt : r < p := by
    rw [Nat.succ_mul] at hr
    omega
  refine ⟨l, r, hl, hlt, hr, ?_⟩
  constructor
  · intro h
    rw [h, zero_add] at hr
    rw [hr]
    exact Nat.dvd_mul_left p _
  · intro h
    exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub (Nat.dvd_mul_left p _) h) hlt

/-- Natural-number form of the induction. The last equality encodes
`p/q = 1 - a/b` without division; `p/q` need not be reduced. -/
theorem realize_fraction (P : ℕ → ℕ → Prop) (base : P 2 2)
    (step : ∀ a b l : ℕ, P a b → P (a + l * b) (a + (l + 1) * b))
    {p q : ℕ} (hpq : p < q) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ p * b + q * a = q * b := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨2, 2, by decide, le_rfl, base, by simp⟩
    obtain ⟨l, r, _, hr, hsplit, _⟩ := exists_predecessor (Nat.pos_of_ne_zero hp) hpq
    obtain ⟨a, b, ha, _, hP, he⟩ := ih r hr hr
    refine ⟨_, _, ?_, ?_, step a b l hP, ?_⟩
    · omega
    · rw [Nat.succ_mul]; omega
    · linear_combination he - b * hsplit

/-- Arithmetic in the all-light case. Comparing the count of length-`k + 2`
paths with the old upper bound, and absorbing constant factors into `C`, gives
`d^(k+2) ≤ C * n * d^(1+ε)`. The degree exponent is therefore `1/(k+1-ε)`. -/
theorem degree_le_of_all_light_count {k : ℕ} {ε C n d : ℝ} (hε : ε < 1)
    (hC : 0 ≤ C) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (hcount : d ^ (k + 2) ≤ (C * n) * d ^ (1 + ε)) :
    d ≤ C ^ (1 / ((k : ℝ) + 1 - ε)) * n ^ (1 / ((k : ℝ) + 1 - ε)) := by
  rw [← Real.mul_rpow hC hn, one_div]
  have he : 0 < (k : ℝ) + 1 - ε := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rcases hd.eq_or_lt with h0 | hdpos
  · rw [← h0]
    positivity
  apply (Real.le_rpow_inv_iff_of_pos hd (mul_nonneg hC hn) he).mpr
  apply le_of_mul_le_mul_right (a := d ^ (1 + ε)) ?_ (Real.rpow_pos_of_pos hdpos _)
  rw [← Real.rpow_add hdpos, show (k : ℝ) + 1 - ε + (1 + ε) = (k + 2 : ℕ) by push_cast; ring,
    Real.rpow_natCast]
  exact hcount

end RationalStep

/-- Any predicate true of the base state and closed under every positive-length
subdivision step realizes every rational exponent in `[1, 2)`. -/
theorem rational_exponent_induction (P : ℕ → ℕ → Prop) (base : P 2 2)
    (step : ∀ a b l : ℕ, P a b → P (a + l * b) (a + (l + 1) * b))
    (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ P a b ∧ (α : ℝ) = 2 - (a : ℝ) / b := by
  let ε := α - 1
  have hnum : 0 ≤ ε.num := Rat.num_nonneg.mpr (sub_nonneg.mpr h₁)
  have hpq : ε.num.toNat < ε.den := (Int.toNat_lt hnum).mpr <|
    Rat.num_lt_denom_iff.mpr (by dsimp [ε]; linarith)
  obtain ⟨a, b, ha, hab, hP, h⟩ := RationalStep.realize_fraction P base step hpq
  refine ⟨a, b, ha, hab, hP, ?_⟩
  have he : (ε.num.toNat : ℝ) * b + (ε.den : ℝ) * a = (ε.den : ℝ) * b := by
    exact_mod_cast h
  have hn : (ε.num.toNat : ℝ) = ε.num := by exact_mod_cast Int.toNat_of_nonneg hnum
  rw [hn] at he
  have hden : 0 < (ε.den : ℝ) := by exact_mod_cast ε.den_pos
  have hb : 0 < (b : ℝ) := by exact_mod_cast ha.trans_le hab
  have he' : (ε : ℝ) = 1 - (a : ℝ) / b := by
    rw [Rat.cast_def]
    field_simp
    linear_combination he
  change ((α - 1 : ℚ) : ℝ) = _ at he'
  push_cast at he'
  linarith

end Erdos571
