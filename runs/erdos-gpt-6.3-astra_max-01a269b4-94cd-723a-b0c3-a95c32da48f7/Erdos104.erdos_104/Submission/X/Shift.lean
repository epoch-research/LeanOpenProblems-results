import Submission.X.Jet
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

-- After rescaling both arguments, the shift error starts in degree four.
private def shiftPoly (x y e : ℝ) : ℝ :=
  -27/8 * x*y * (x^2 + y^2 + 3/2*x*y * (1 - e*(x+y) + e^2*x*y/2))

private lemma shift_eq (t x y E D : ℝ) (hE : 0 < E) (hD : 0 < D) :
    (warp t - warp x - warp y)/(E^2 * D) - E/D * E * shiftPoly (x/E) (y/E) E =
      (warp t - warp (x + speed x * y))/(E^2 * D) := by
  unfold warp speed shiftPoly
  field_simp
  ring

lemma warp_shift (b : Blend z) {H w Z : ℕ → ℝ} {r u c : ℝ}
    (hh : Tendsto H z.U (𝓝 0)) (hw : Tendsto (fun i => w i/gapScale z i) z.U (𝓝 r))
    (hz : Tendsto (fun i => Z i / gapScale z i) z.U (𝓝 u))
    (he : Tendsto (fun i => (warp (H i) - w i - warp (Z i))/distance z i) z.U (𝓝 c)) :
    Tendsto (fun i => (H i - (undo (w i) + speed (undo (w i)) * Z i))/distance z i) z.U (𝓝 c) := by
  have hx := undo_limit (zlim hw) hw
  have hx₀ := zlim hx
  have hs := hx₀.add (((hx₀.const_mul (3/2)).const_sub 1).mul (zlim hz))
  rw [mul_zero, add_zero] at hs
  refine warp_diff (d := distance z) hh hs ?_
  have hp : Continuous (fun p : (ℝ × ℝ) × ℝ => shiftPoly p.1.1 p.1.2 p.2) := by
    unfold shiftPoly
    fun_prop
  have hpoly := (hp.tendsto ((r,u),0)).comp ((hx.prodMk_nhds hz).prodMk_nhds (gap_zero z))
  have h := he.sub ((b.jlim.mul (gap_zero z)).mul hpoly)
  rw [mul_zero, zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards with i
  simpa only [warp_undo] using! shift_eq (H i) (undo (w i)) (Z i) _ _ (gapPos z i) (depthPos z i)

end Erdos104.Flex
