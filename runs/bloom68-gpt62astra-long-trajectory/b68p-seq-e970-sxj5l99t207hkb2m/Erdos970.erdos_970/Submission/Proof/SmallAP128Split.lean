import Submission.Proof.EdgePrime
import Mathlib

/-! A hyperbola split with an absolute loss `O(log q)` in the long-divisor part.
Mean values of Λ, not of Λ in residue classes, suffice. -/
namespace Erdos970.Research.SmallAP128
open Finset Real
open scoped ArithmeticFunction
noncomputable section

theorem mangoldt_small {X q : ℕ} (hX : 0<X) (hq : 0<q) :
    ∑ d∈Ioc 0 (X/q), (Λ d/(d:ℝ))*(2*q/(X/d+1:ℕ)) ≤ 16 := by
  have xr : (0:ℝ)<X := Nat.cast_pos.mpr hX
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have cap (d : ℕ) (hd : d∈Ioc 0 (X/q)) : (Λ d/(d:ℝ))*(2*q/(X/d+1:ℕ)) ≤ Λ d*(2*q/X) := by
    have dp := (mem_Ioc.mp hd).1; have dr : (0:ℝ)<d := Nat.cast_pos.mpr dp
    have h : X < (X/d+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
    have rr : (X:ℝ) ≤ (X/d+1:ℕ)*(d:ℝ) := by exact_mod_cast h.le
    rw [div_mul_div_comm,show Λ d * (2*q) / (↑d * (↑(X/d+1:ℕ):ℝ)) = (Λ d*(2*q))/(↑(X/d+1:ℕ)*(d:ℝ)) by ring]
    rw [←mul_div_assoc]; exact div_le_div_of_nonneg_left (by positivity) xr rr
  have box : (∑ d∈Ioc 0 (X/q),Λ d) ≤ 8*(X/q:ℕ) := by
    have hh := Chebyshev.psi_le_const_mul_self (x:=((X/q:ℕ):ℝ)) (Nat.cast_nonneg _)
    change Chebyshev.psi _ ≤ _ at hh
    simp only [Chebyshev.psi,Nat.floor_natCast] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]) (Nat.cast_nonneg _))
  refine (sum_le_sum cap).trans ?_; rw [←sum_mul]
  have lim : (X/q:ℕ)*(q:ℝ)≤X := by exact_mod_cast Nat.div_mul_le_self X q
  rw [mul_div_assoc',div_le_iff₀ xr]; nlinarith only [mul_le_mul_of_nonneg_right box (show (0:ℝ)≤2*q by positivity),lim]

theorem mangoldt_large {X q : ℕ} (hq : 0<q) : ∑ d∈Ioc (X/q) X, Λ d/(d:ℝ) ≤ log q+12 := by
  let Y := X/q
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have cut : X/q≤X := Nat.div_le_self ..
  have mag : (4:ℝ).log ≤ 3 := by linarith only [log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))]
  rcases Nat.eq_zero_or_pos Y with hy|hy
  · change X/q=0 at hy; rw [hy]
    rcases Nat.eq_zero_or_pos X with rfl|hp
    · simp; linarith only [log_natCast_nonneg q]
    have e := Brun.HighTail.mangoldt_interval_estimate (u:=1) (v:=X) le_rfl hp
    have split := sum_Ioc_consecutive (fun i : ℕ => Λ i/(i:ℝ)) (Nat.zero_le 1) hp
    simp only [show Ioc (0:ℕ) 1={1} by decide,sum_singleton,ArithmeticFunction.vonMangoldt_apply_one,zero_div,zero_add] at split
    have l := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr ((Nat.div_eq_zero_iff.mp hy).resolve_left hq.ne').le)
    simp only [Nat.cast_one,log_one,sub_zero] at e
    linarith only [(abs_le.mp e).2,split,l,mag]
  · have yy : (0:ℝ)<Y := Nat.cast_pos.mpr hy
    have e := (abs_le.mp (Brun.HighTail.mangoldt_interval_estimate hy cut)).2
    have h : X < (Y+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
    have up : (X:ℝ) ≤ (2*(Y:ℝ))*(q:ℝ) := by exact_mod_cast (h.le.trans (Nat.mul_le_mul_right _ (by omega : Y+1≤2*Y)))
    have xp : 0<X := hy.trans_le cut
    have l := log_le_log (Nat.cast_pos.mpr xp) up
    rw [log_mul (by positivity) qr.ne',log_mul (by norm_num) yy.ne'] at l
    linarith only [e,l,mag,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]

end
end Erdos970.Research.SmallAP128
