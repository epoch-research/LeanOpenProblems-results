import Submission.Proof.ClassSmooth126

/-! Real signed low modes of the finite smoothed physical-class transform.
The `s=0` branch merely makes finite sums total outside their index support. -/
namespace Erdos970.Research.Surplus127
open Finset ClassSmooth126
noncomputable section

def mode (N b k R s : ℕ) (h : ℤ) : ℂ := if hs : s=0 then 0 else by
  let _ : NeZero s := ⟨hs⟩
  exact ZMod.stdAddChar ((h:ZMod s)*(R:ZMod s)) * numerical N b k h (s:ℝ)⁻¹

theorem mode_eq {s : ℕ} [NeZero s] (N b k R : ℕ) (h : ℤ) : mode N b k R s h =
    ZMod.stdAddChar ((h:ZMod s)*(R:ZMod s)) * numerical N b k h (s:ℝ)⁻¹ := by rw [mode,dif_neg (NeZero.ne s)]

def lowSum (N b k H R s : ℕ) : ℝ := ∑ h ∈ (band H).erase 0, (mode N b k R s h).re
def dev (N b k R s : ℕ) : ℝ := cell N b k (R:ZMod s) - (width N b k:ℝ)/s

theorem drop_price {s N : ℕ} (hs : 0<s) (k R : ℕ) {L W V : ℝ} (hN : 0<N) (hL : 1 ≤ L) (hV : 0<V)
    (hk : 1≤k) (small : (s:ℝ) ≤ 8*N*W^2/V) : |dev N (radius N L) k R s| ≤ 4*(8*L^3*W^2/V)^k := by
  let _ : NeZero s := ⟨hs.ne'⟩
  let b := radius N L
  have eqn : ((dev N b k R s:ℝ):ℂ) = ∑ h ∈ univ.erase (0:ZMod s),
      ZMod.stdAddChar (h*(R:ZMod s))*numerical N b k h.valMinAbs (s:ℝ)⁻¹ := by
    simp only [dev,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,cell_main]; ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,eqn]; apply (norm_sum_le ..).trans
  simpa only [norm_mul,show ∀ z : ZMod s, ‖ZMod.stdAddChar z‖ = 1 from fun _ => Circle.norm_coe _,one_mul,b] using dropped_budget k hN hL hV hk small

theorem keep_price {s N H : ℕ} (hs : 0<s) (k R : ℕ) {L W : ℝ} (hN : 0<N) (hL : 1 ≤ L) (hW : 0<W)
    (hk : 1≤k) (hH : 1≤H) (sep : 2*H < s) (cap : (s:ℝ) ≤ 8*N*W^2) (cut : W^4/2 ≤ H) :
    |dev N (radius N L) k R s - lowSum N (radius N L) k H R s| ≤ 2*(16*L^3/W^2)^k := by
  let _ : NeZero s := ⟨hs.ne'⟩
  let b := radius N L
  let z : ℂ := ((dev N b k R s:ℝ):ℂ) - ∑ h ∈ (band H).erase 0, mode N b k R s h
  have re : z.re = dev N b k R s - lowSum N b k H R s := by simp [z,lowSum,Complex.re_sum]
  have h := retained N b k H sep (R:ZMod s) hk hH
  have ub : ‖z‖ ≤ 2*((s:ℝ)/(((b:ℝ)+1)*H))^k := by simpa only [z,dev,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,mode_eq] using h
  rw [← re]; apply (Complex.abs_re_le_norm z).trans (ub.trans ?_)
  have nn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  gcongr 2
  rw [← div_div]
  calc _ ≤ ((s:ℝ)/N*L^3)/(W^4/2) := div_le_div₀ (by positivity) (radius_price hN hL) (by positivity) cut
       _ ≤ ((8*N*W^2)/N*L^3)/(W^4/2) := by gcongr
       _ = _ := by field_simp; ring

end
end Erdos970.Research.Surplus127
