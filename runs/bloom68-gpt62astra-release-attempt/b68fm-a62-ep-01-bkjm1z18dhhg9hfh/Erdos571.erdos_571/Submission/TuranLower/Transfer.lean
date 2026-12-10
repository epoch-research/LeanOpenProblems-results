import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Elementary passage from field orders to all orders. We thin a larger
host (via the library double count on pairs), which also works with isolated
vertices in the forbidden graph. -/

namespace TuranLower
open SimpleGraph

/-- Decreasing the host size by a bounded factor loses at most a bounded
factor in its ordinary extremal number. -/
theorem thin_order {W : Type*} (H : SimpleGraph W) {n N C : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ N) (hC : N ≤ C*n) :
    (extremalNumber N H : ℝ) ≤ 2*(C:ℝ)^2*extremalNumber n H := by
  have hratio := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnN) hnN
  have hn' : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hN' : (0:ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hnN)
  have hcross := (div_le_div_iff₀ hN' hn').mp hratio
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hC' : (N:ℝ) ≤ C*n := by exact_mod_cast hC
  have hbin : (N.choose 2 : ℝ) ≤ 2*(C:ℝ)^2*(n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have hsq := mul_self_le_mul_self (Nat.cast_nonneg N) hC'
    have hpoly : (n:ℝ)^2 / 2 ≤ n*(n-1:ℝ) := by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn2)]
    nlinarith only [hsq, (show (0:ℝ) ≤ N by positivity), mul_le_mul_of_nonneg_left hpoly (sq_nonneg (C:ℝ))]
  apply le_of_mul_le_mul_right _ hn'
  exact hcross.trans <| (mul_le_mul_of_nonneg_left hbin (Nat.cast_nonneg _)).trans_eq (by ring)

/-- A fixed binary characteristic gives a geometric net of host orders.
Here `D` is a threshold on the field size. -/
theorem choose_field_scale {n b D : ℕ} (hb : 0 < b) (hn : 2 ≤ n) (hD : D^b ≤ n) :
    ∃ j : ℕ, j ≠ 0 ∧ D ≤ 2^j ∧ n ≤ (2^j)^b ∧ 2*(2^j)^b ≤ (2*2^b)*n := by
  let j := (Nat.log (2^b) n).succ
  have hpow : (2^j)^b = (2^b)^j := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hlow : n < (2^j)^b := hpow ▸ Nat.lt_pow_succ_log_self (Nat.one_lt_pow hb.ne' (by decide)) n
  have hupp : (2^j)^b ≤ 2^b*n := by
    rw [hpow, show j = (Nat.log (2^b) n).succ from rfl, Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  refine ⟨j, Nat.succ_ne_zero _, ?_, hlow.le, ?_⟩
  · by_contra! h
    exact hlow.not_ge ((Nat.pow_le_pow_left h.le b).trans hD)
  · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hupp

/-- Conversion of the field exponent to the desired real exponent. -/
theorem scale_exponent {a b q n : ℕ} (hb : 0 < b) (ha : a ≤ 2*b) (hn : n ≤ q^b) :
    (n:ℝ)^(2-(a:ℝ)/b) ≤ (q:ℝ)^(2*b-a) := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have har : (a:ℝ) ≤ 2*b := by exact_mod_cast ha
  have hα : 0 ≤ 2 - (a:ℝ)/b := sub_nonneg.mpr ((div_le_iff₀ hbr).mpr har)
  have he : (b:ℝ)*(2-(a:ℝ)/b) = ((2*b-a:ℕ):ℝ) := by
    rw [Nat.cast_sub ha]; push_cast; field_simp
  calc (n:ℝ)^(2-(a:ℝ)/b) ≤ ((q:ℝ)^b)^(2-(a:ℝ)/b) :=
        Real.rpow_le_rpow n.cast_nonneg (by exact_mod_cast hn) hα
    _ = (q:ℝ)^(2*b-a) := by rw [← Real.rpow_natCast_mul q.cast_nonneg, he, Real.rpow_natCast]

end TuranLower
