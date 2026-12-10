import Submission.E713.Interface
import Submission.E713.MildRecord

/-! # Preliminary edge bound at all suborders for the double-square graph

`MildProof.polylog_bound` gives the stronger, explicit finite bound with the
third power of `1 + Nat.log 2 (n^2)`. Here we absorb that factor into `n^δ`. -/
namespace E713
open SimpleGraph

namespace MildProof

lemma levels_sq_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    (levels (n^2) : ℝ) ≤ (1 + 2/(a*Real.log 2))*(n : ℝ)^a := by
  have h1 : 1 ≤ (n : ℝ)^a := Real.one_le_rpow (by exact_mod_cast hn) ha.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.natLog_le_logb (n^2) 2
  simp only [Real.logb,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  calc
    _ = (Nat.log 2 (n^2) : ℝ) + 1 := by simp [levels]
    _ ≤ 2 * Real.log n / Real.log 2 + 1 := by linarith only [hl]
    _ ≤ 2 * ((n : ℝ)^a / a) / Real.log 2 + (n : ℝ)^a := by
      gcongr; exact Real.log_natCast_le_rpow_div n ha
    _ = _ := by ring

end MildProof

open MildProof in
/-- Every positive power loss over exponent `3/2` suffices, uniformly in the order. -/
theorem mild : Mild := by
  intro δ hδ
  let a := δ/3
  have ha : 0 < a := by dsimp [a]; positivity
  let c := 1 + 2/(a*Real.log 2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨32000000*c^3,by positivity,?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [extremal_zero,Nat.cast_zero]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hB : (levels (n^2) : ℝ) ≤ c*(n : ℝ)^a := levels_sq_le hn ha
  have hpow : ((n : ℝ)^a)^3 = (n : ℝ)^δ := by
    rw [← Real.rpow_mul_natCast hn'.le,show a*(↑(3 : ℕ):ℝ) = δ by dsimp [a]; ring]
  have hs : (n : ℝ)*Real.sqrt n = (n : ℝ)^((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add hn',Real.rpow_one]
  calc
    _ ≤ _ := polylog_bound n
    _ ≤ 32000000*(c*(n : ℝ)^a)^3*((n : ℝ)*Real.sqrt n) := by gcongr
    _ = _ := by rw [mul_pow,hpow,hs,Real.rpow_add hn']; ring

end E713
