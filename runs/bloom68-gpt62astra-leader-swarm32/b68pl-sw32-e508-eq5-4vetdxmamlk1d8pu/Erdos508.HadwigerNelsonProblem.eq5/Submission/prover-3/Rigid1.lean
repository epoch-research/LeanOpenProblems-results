import Submission.Reach1
import Submission.DensityTransport21
/-! # A dense family of binary shell palettes forces its ternary trace to vanish -/
namespace HN.AngleShell1
open MeasureTheory Set Metric Filter Real
open scoped Topology

theorem forced_zero {Good : ℂ → Prop} {g : ℂ → ℝ}
    (hg : Measurable g) (rangeg : ∀x, g x=1 ∨ g x= -1 ∨ g x=0)
    (hn : EdgeNeg Good g) {p : ℂ} (hp : GoodAt Good p)
    (hdense : closure {q|GoodAt Good q} ∈ 𝓝 p) : ∀ᵐ s : ℝ, g (p+e s)=0 := by
  classical
  let S : Finset ℝ := {1,-1,0}
  let G (s : ℝ) := g (p+e s)
  have hG (s : ℝ) : G s∈S := by
    simpa [S, G] using rangeg (p+e s)
  let L (s : ℝ) : S := ⟨G s,hG s⟩
  have hm : Measurable G := hg.comp (continuous_const.add e_smooth.continuous).measurable
  have hL (i : S) : MeasurableSet {s | L s = i} := by
    simpa only [L,Subtype.ext_iff] using (measurableSet_eq_fun hm (measurable_const (a:=i.val)))
  obtain ⟨k,hk⟩ := DensityTransport.ae_const_of_local_transports L hL (by
    intro w
    obtain ⟨ε,hε,h⟩ := reach_shell hn hp hdense w
    refine ⟨ball w ε,ball_mem_nhds _ hε,isOpen_ball,?_⟩
    intro x hx y hy r hr
    obtain ⟨f, hhit, hLip, heq⟩ := h x hx y hy r hr
    refine ⟨f,hhit.le,hLip,?_⟩
    filter_upwards [heq] with z hz hz'
    exact Subtype.ext (hz hz'))
  have hconst : ∀ᵐ s : ℝ, G s = k.val := hk.mono fun _ h => congrArg Subtype.val h
  filter_upwards [shell_anti hn hp,hconst,(quasiMeasurePreserving_add_right volume (π/3)).ae hconst] with s hs h h'
  change G s = -G (s+π/3) at hs
  change G (s+π/3) = k.val at h'
  change G s = 0
  linarith
end HN.AngleShell1
#print axioms HN.AngleShell1.forced_zero
