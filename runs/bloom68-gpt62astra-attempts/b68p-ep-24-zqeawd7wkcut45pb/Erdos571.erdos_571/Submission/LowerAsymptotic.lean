import Submission.PowerLower
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.NumberTheory.Bertrand

/-! # Asymptotic lower bound for clean rooted powers

We interpolate `Root.powerLower` downwards from `2 * p ^ b` vertices using
antitonicity of extremal edge density, not monotonicity of the extremal number.
-/

namespace E571
open SimpleGraph

/-- Bertrand applied to the floor of the `b`th root of `n` puts the next
prime power above `n`, but no further than a factor `2 ^ b` away. -/
private theorem exists_prime_pow_bounds {N b n : ℕ} (hb : 0 < b) (hn : (N + 1) ^ b ≤ n) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ n < p ^ b ∧ p ^ b ≤ 2 ^ b * n := by
  let r := Nat.nthRoot b n
  have hr : N + 1 ≤ r := (Nat.le_nthRoot_iff hb.ne').2 hn
  obtain ⟨p, hp, hrp, hpr⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  refine ⟨p, hp, by omega, (Nat.nthRoot_lt_iff hb.ne').1 hrp, ?_⟩
  calc
    p ^ b ≤ (2 * r) ^ b := Nat.pow_le_pow_left hpr b
    _ = 2 ^ b * r ^ b := mul_pow ..
    _ ≤ 2 ^ b * n := Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le (.inl hb.ne'))

/-- Shrinking from `m` to `n ≥ 2` loses at most a factor `2 * K ^ 2` in the
edge count when `m ≤ K * n`. This applies even when `H` has isolated vertices. -/
private theorem extremalNumber_le_scale {W : Type*} (H : SimpleGraph W) {n m K : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ m) (hm : m ≤ K * n) :
    (extremalNumber m H : ℝ) ≤ (2 * (K : ℝ) ^ 2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ (K : ℝ) * n := by exact_mod_cast hm
  have hpred : (m : ℝ) - 1 ≤ K * (2 * ((n : ℝ) - 1)) := calc
    (m : ℝ) - 1 ≤ m := sub_le_self _ zero_le_one
    _ ≤ (K : ℝ) * n := hm'
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hn']) (Nat.cast_nonneg K)
  have hchoose : (m.choose 2 : ℝ) ≤ (2 * (K : ℝ) ^ 2) * (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith only [mul_le_mul hm' hpred (sub_nonneg.2 hm₁) (by positivity)]
  have hc : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hc' : 0 < (m.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnm)
  apply (mul_le_mul_iff_left₀ hc).mp
  calc
    _ ≤ (extremalNumber n H : ℝ) * (m.choose 2 : ℝ) :=
      (div_le_div_iff₀ hc' hc).mp (antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnm) hnm)
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (K : ℝ) ^ 2) * (n.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem rpow_le_host_pow {a b n p : ℕ} (hb : 0 < b) (hab : a ≤ b) (hnp : n ≤ p ^ b) :
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ (p : ℝ) ^ (2 * b - a) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha₂ : a ≤ 2 * b := by omega
  have ha₂' : (a : ℝ) ≤ 2 * b := by exact_mod_cast ha₂
  have hs : 0 ≤ 2 - (a : ℝ) / b := sub_nonneg.2 ((div_le_iff₀ hb').2 ha₂')
  have he : (b : ℝ) * (2 - (a : ℝ) / b) = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha₂, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hb'.ne']
  calc
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ ((p : ℝ) ^ b) ^ (2 - (a : ℝ) / b) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnp) hs
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), he, Real.rpow_natCast]

/-- Every sufficiently large clean power has extremal number
`Ω(n ^ (2 - card U / card E))` on all sufficiently large vertex counts. -/
theorem Root.powerBigOmega {R U E : Type} [Fintype R] [Fintype U] [Fintype E]
    (P : Root R U E) (ha : 0 < Fintype.card U) (hab : Fintype.card U ≤ Fintype.card E) :
    ∃ h₀ : ℕ, ∀ h ≥ h₀, Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card U : ℝ) / (Fintype.card E : ℝ)))
      (fun n : ℕ => (SimpleGraph.extremalNumber n (P.power h).graph : ℝ)) := by
  obtain ⟨h₀, N, hlower⟩ := P.powerLower ha hab
  refine ⟨h₀, fun h hh => ?_⟩
  let b := Fintype.card E
  let K : ℕ := 2 * 2 ^ b
  have hb : 0 < b := ha.trans_le hab
  apply Asymptotics.IsBigO.of_bound (2 * (K : ℝ) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop ((N + 1) ^ b)] with n hn hnN
  obtain ⟨p, hp, hpN, hnp, hpn⟩ := exists_prime_pow_bounds hb hnN
  have hm : 2 * p ^ b ≤ K * n := calc
    2 * p ^ b ≤ 2 * (2 ^ b * n) := Nat.mul_le_mul_left 2 hpn
    _ = K * n := (mul_assoc ..).symm
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (p : ℝ) ^ (2 * b - Fintype.card U) := rpow_le_host_pow hb hab hnp.le
    _ ≤ (extremalNumber (2 * p ^ b) (P.power h).graph : ℝ) := by
      exact_mod_cast hlower h hh p hpN hp
    _ ≤ _ := extremalNumber_le_scale (P.power h).graph hn (by omega) hm

end E571
