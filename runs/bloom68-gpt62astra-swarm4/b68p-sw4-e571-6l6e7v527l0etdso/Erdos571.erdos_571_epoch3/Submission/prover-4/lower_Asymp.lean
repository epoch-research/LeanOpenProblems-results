import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Data.Nat.Log

/-!
# Interpolating geometric samples of an extremal number

A lower bound on `ex((p^k)^b, H)` for every sufficiently large `k` gives a lower
bound at every sufficiently large order `n`. Use the sample just *above* `n`:
extremal edge density is antitone on orders at least two. This avoids padding a
graph with isolated vertices, which need not preserve `H`-freeness.

`isBigO_extremalNumber_of_samples` accepts a rational bound on the sampled
extremal numbers. `isBigO_extremalNumber_of_free_samples` accepts explicit
`H`-free graph witnesses on `Fin ((p^k)^b)`. Neither needs any assumption on `H`.
-/

namespace Erdos571.LowerAsymp

open Asymptotics Filter SimpleGraph

/-- Direct interval comparison: below the next sample `(q*p)^b`, the ratio to
`q^(2*b-a)` is bounded by the constant `p^(2*b-a)` (in multiplicative form). -/
theorem rpow_le_scaled_pow_of_le_next_sample {a b p q n : ℕ} (hb : 0 < b) (ha : a ≤ 2 * b)
    (hn : n ≤ (q * p) ^ b) :
    (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / b) ≤ (p : ℝ) ^ (2 * b - a) * (q : ℝ) ^ (2 * b - a) := by
  have hnonneg : 0 ≤ (2 : ℝ) - (a : ℝ) / b := by
    apply sub_nonneg.mpr ((div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr ?_)
    exact_mod_cast ha
  have hmul : (b : ℝ) * (2 - (a : ℝ) / b) = ((2 * b - a : ℕ) : ℝ) := by
    rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'), Nat.cast_sub ha,
      Nat.cast_mul, Nat.cast_ofNat, mul_comm (b : ℝ) 2]
  calc
    _ ≤ (((q : ℝ) * p) ^ b) ^ ((2 : ℝ) - (a : ℝ) / b) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hnonneg
    _ = ((q : ℝ) * p) ^ (2 * b - a) := by
      rw [← Real.rpow_natCast_mul (by positivity), hmul, Real.rpow_natCast]
    _ = _ := by rw [mul_pow, mul_comm]

variable {W : Type*} (H : SimpleGraph W)

/-- Transfer a lower bound on edge density from a larger order to a smaller one. -/
private theorem descend_density {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) {d : ℝ}
    (h : (m.choose 2 : ℝ) / d ≤ extremalNumber m H) :
    (n.choose 2 : ℝ) / d ≤ extremalNumber n H := by
  have pos {s : ℕ} (hs : 2 ≤ s) : (0 : ℝ) < s.choose 2 := by exact_mod_cast Nat.choose_pos hs
  have hm : d⁻¹ ≤ (extremalNumber m H : ℝ) / m.choose 2 := by
    rw [le_div_iff₀ (pos (hn.trans hnm))]
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hd := hm.trans (antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnm) hnm)
  simpa only [div_eq_mul_inv, mul_comm] using (le_div_iff₀ (pos hn)).mp hd

/-- On `q^b ≤ n ≤ (q*p)^b`, the sample at `(q*p)^b` costs at most the constant
`8 * p^a`. The two losses are `n² ≤ 4 * n.choose 2` and `(q*p)^a ≤ p^a * n^(a/b)`. -/
private theorem interval_bound {a b p q n : ℕ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hn : 2 ≤ n) (hlo : q ^ b ≤ n) (hhi : n ≤ (q * p) ^ b)
    (h : (((q * p) ^ b).choose 2 : ℚ) / ((q * p : ℕ) : ℚ) ^ a / 2 ≤
      (extremalNumber ((q * p) ^ b) H : ℚ)) :
    (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / b) ≤ 8 * (p : ℝ) ^ a * extremalNumber n H := by
  have hreal : (((q * p) ^ b).choose 2 : ℝ) / ((q * p : ℕ) : ℝ) ^ a / 2 ≤
      (extremalNumber ((q * p) ^ b) H : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr h
  rw [div_div] at hreal
  have hdown := descend_density H hn hhi hreal
  rw [div_le_iff₀ (by positivity), Nat.cast_mul, mul_pow] at hdown
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_two hn₂
  have hchoose : (n : ℝ) ^ 2 ≤ 4 * n.choose 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn₂)]
  have hqa : (q : ℝ) ^ a ≤ (n : ℝ) ^ ((a : ℝ) / b) := calc
    (q : ℝ) ^ a = ((q : ℝ) ^ b) ^ ((a : ℝ) / b) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) (by positivity)
  rw [Real.rpow_sub hn₀, Real.rpow_two, div_le_iff₀ (Real.rpow_pos_of_pos hn₀ _)]
  calc
    (n : ℝ) ^ 2 ≤ 4 * n.choose 2 := hchoose
    _ ≤ 4 * ((extremalNumber n H : ℝ) * (((q : ℝ) ^ a * (p : ℝ) ^ a) * 2)) :=
      mul_le_mul_of_nonneg_left hdown (by norm_num)
    _ = (8 * (p : ℝ) ^ a * extremalNumber n H) * (q : ℝ) ^ a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hqa (by positivity)

/-- A sampled rational lower bound implies an eventual real bound with explicit constant
`8 * p^a`. For the interpolation only `0 < b` and `1 < p` are needed. -/
theorem eventually_rpow_le_extremalNumber {a b p : ℕ} (hb : 0 < b) (hp : 1 < p)
    (hsample : ∀ᶠ k : ℕ in atTop, let q := p ^ k
      ((q ^ b).choose 2 : ℚ) / (q : ℚ) ^ a / 2 ≤ (extremalNumber (q ^ b) H : ℚ)) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / b) ≤ 8 * (p : ℝ) ^ a * extremalNumber n H := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hsample
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((p ^ b) ^ K)] with n hn hnK
  let k := Nat.log (p ^ b) n
  have hbase : 1 < p ^ b := one_lt_pow₀ hp hb.ne'
  have hk : K ≤ k := Nat.le_log_of_pow_le hbase hnK
  have hlo : (p ^ k) ^ b ≤ n := by
    rw [pow_right_comm]
    exact Nat.pow_log_le_self _ (by omega)
  have hhi : n ≤ (p ^ k * p) ^ b := calc
    n ≤ (p ^ b) ^ (k + 1) := (Nat.lt_pow_succ_log_self hbase n).le
    _ = (p ^ k * p) ^ b := by rw [pow_right_comm p b (k + 1), pow_succ p k]
  have hp₀ : 0 < p := by omega
  apply interval_bound H hb hp₀ (pow_pos hp₀ k) hn hlo hhi
  simpa only [pow_succ p k] using hK (k + 1) (by omega)

/-- Numerical wrapper: it suffices to prove the lower bound for the sampled extremal numbers. -/
theorem isBigO_extremalNumber_of_samples {a b p : ℕ} (hb : 0 < b) (hp : 1 < p)
    (hsample : ∀ᶠ k : ℕ in atTop, let q := p ^ k
      ((q ^ b).choose 2 : ℚ) / (q : ℚ) ^ a / 2 ≤ (extremalNumber (q ^ b) H : ℚ)) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / b)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  refine isBigO_iff.mpr ⟨8 * (p : ℝ) ^ a, ?_⟩
  filter_upwards [eventually_rpow_le_extremalNumber H hb hp hsample] with n hn
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.norm_natCast]
    using hn

open scoped Classical in
/-- Graph wrapper for prime powers: the *same* graph witnesses both freeness and the edge
bound. The denominator `2 * q^a` matches the half-expectation bound from sampling. -/
theorem isBigO_extremalNumber_of_free_samples {a b p : ℕ} (hab : a < b) (hp : p.Prime)
    (hsample : ∀ᶠ k : ℕ in atTop, let q := p ^ k
      ∃ G : SimpleGraph (Fin (q ^ b)), H.Free G ∧
        ((q ^ b).choose 2 : ℚ) / (2 * (q : ℚ) ^ a) ≤ (G.edgeFinset.card : ℚ)) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - (a : ℝ) / b)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  apply isBigO_extremalNumber_of_samples H (Nat.zero_lt_of_lt hab) hp.one_lt
  filter_upwards [hsample] with k hk
  obtain ⟨G, hfree, hcount⟩ := hk
  have hle : G.edgeFinset.card ≤ extremalNumber ((p ^ k) ^ b) H := by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
  dsimp only
  rw [div_div, mul_comm _ (2 : ℚ)]
  exact hcount.trans (by exact_mod_cast hle)

end Erdos571.LowerAsymp
