import FormalConjecturesUtil

/-!
# Exponential tail estimates for the parameters of Erdős 138

The cutoffs are explicit and uniform in the family size. The floor in the
second estimate is handled in `ℕ` before any comparison of real exponentials.
-/

namespace AP138.Numeric

open Filter

/-- Two extra units in the decay exponent absorb both the prefactor `2` and
    the factor `1/2` on the right, since `2 < exp 1`. -/
private theorem dyadic_exp_bound {a X : ℕ} {y : ℝ} (hX : X ≤ 2 ^ a)
    (hy : ((a + 2 : ℕ) : ℝ) ≤ y) : 2 * (X : ℝ) * Real.exp (-y) < 1 / 2 := by
  have hXR : (X : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast hX
  have h4 : 4 * (X : ℝ) ≤ (2 : ℝ) ^ (a + 2) := calc
    _ ≤ 4 * (2 : ℝ) ^ a := mul_le_mul_of_nonneg_left hXR (by norm_num)
    _ = _ := by rw [pow_add]; ring
  have he : (2 : ℝ) ^ (a + 2) < Real.exp ((a + 2 : ℕ) : ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by omega : a + 2 ≠ 0)
  have hlt := h4.trans_lt (he.trans_le (Real.exp_le_exp.mpr hy))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith only [hlt]

/-- Cutoff for the dominant-word bound. -/
def Cdom : ℕ := 192

theorem dom_term (n P : ℕ) (hn : Cdom ≤ n) (hP : P ≤ 2 ^ (n ^ 14)) :
    2 * (P : ℝ) * Real.exp (-((n ^ 30 : ℕ) : ℝ) / (64 * ((n ^ 15 : ℕ) : ℝ))) < 1 := by
  have hn' : 192 ≤ n := hn
  have hn0 : 0 < n := by omega
  have h14 : 0 < n ^ 14 := pow_pos hn0 _
  have h : (n ^ 14 + 2) * (64 * n ^ 15) ≤ n ^ 30 := calc
    _ ≤ (3 * n ^ 14) * (64 * n ^ 15) := Nat.mul_le_mul_right _ (by omega)
    _ = (n ^ 14 * 192) * n ^ 15 := by ring
    _ ≤ (n ^ 14 * n) * n ^ 15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn')
    _ = n ^ 30 := by ring
  rw [neg_div]
  refine lt_trans (dyadic_exp_bound hP ?_) (by norm_num)
  apply (le_div_iff₀ (by positivity)).2
  exact_mod_cast h

theorem eventually_dom_term : ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, P ≤ 2 ^ (n ^ 14) →
    2 * (P : ℝ) * Real.exp (-((n ^ 30 : ℕ) : ℝ) / (64 * ((n ^ 15 : ℕ) : ℝ))) < 1 :=
  (eventually_ge_atTop Cdom).mono fun n hn P hP => dom_term n P hn hP

/-- Allow `B * n ^ s` to cover the dyadic exponent plus the two-unit margin. -/
private theorem exp_term_of_scale {a B u s n X : ℕ} (hu0 : 0 < u)
    (hn : 16 * u ^ 2 * B ≤ n) (hB : a + 2 ≤ B * n ^ s) (hX : X ≤ 2 ^ a) :
    2 * (X : ℝ) * Real.exp (-((n ^ (s + 1) / 2 : ℕ) : ℝ) / (8 * (u : ℝ) ^ 2)) < 1 / 2 := by
  have hhalf : (a + 2) * (8 * u ^ 2) ≤ n ^ (s + 1) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    calc
      _ ≤ (B * n ^ s) * (8 * u ^ 2) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ hB)
      _ = n ^ s * (16 * u ^ 2 * B) := by ring
      _ ≤ n ^ s * n := Nat.mul_le_mul_left _ hn
      _ = n ^ (s + 1) := (pow_succ n s).symm
  rw [neg_div]
  apply dyadic_exp_bound hX
  apply (le_div_iff₀ (by positivity)).2
  exact_mod_cast hhalf

/-- A cutoff independent of `s` and `X` for the bound `X ≤ 2 ^ (C0 * n ^ s)`. -/
def expThreshold (C0 u : ℕ) : ℕ := 16 * u ^ 2 * (C0 + 2)

theorem exp_term_general (C0 u s n X : ℕ) (hu : 2 ≤ u) (hn : expThreshold C0 u ≤ n)
    (hX : X ≤ 2 ^ (C0 * n ^ s)) :
    2 * (X : ℝ) * Real.exp (-((n ^ (s + 1) / 2 : ℕ) : ℝ) / (8 * (u : ℝ) ^ 2)) < 1 / 2 := by
  have hu0 : 0 < u := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by unfold expThreshold; positivity) hn
  have hpow : 1 ≤ n ^ s := Nat.one_le_pow s n hn0
  apply exp_term_of_scale (B := C0 + 2) hu0 hn ?_ hX
  rw [add_mul]; omega

/-- Uniform in the family size `X`, which can be chosen after `n`. -/
theorem eventually_exp_term (C0 u s : ℕ) (hu : 2 ≤ u) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, X ≤ 2 ^ (C0 * n ^ s) →
      2 * (X : ℝ) * Real.exp (-((n ^ (s + 1) / 2 : ℕ) : ℝ) / (8 * (u : ℝ) ^ 2)) < 1 / 2 :=
  (eventually_ge_atTop (expThreshold C0 u)).mono fun n hn X hX =>
    exp_term_general C0 u s n X hu hn hX

/-- Cutoff for coefficient `16` and `s > 0`: here one extra copy of `n ^ s`
    already covers the two-unit margin. -/
def C (u : ℕ) : ℕ := 16 * u ^ 2 * 17

theorem exp_term (u s n X : ℕ) (hu : 2 ≤ u) (hn : C u ≤ n) (hs : 0 < s)
    (hX : X ≤ 2 ^ (16 * n ^ s)) :
    2 * (X : ℝ) * Real.exp (-((n ^ (s + 1) / 2 : ℕ) : ℝ) / (8 * (u : ℝ) ^ 2)) < 1 / 2 := by
  have hu0 : 0 < u := by omega
  have hu1 := Nat.one_le_pow 2 u hu0
  have hn2 : 2 ≤ n := by unfold C at hn; omega
  have hpow : 2 ≤ n ^ s := hn2.trans (Nat.le_self_pow hs.ne' n)
  exact exp_term_of_scale (B := 17) hu0 hn (by omega) hX

end AP138.Numeric
