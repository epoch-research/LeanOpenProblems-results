import Submission.Proof.FlagRefit
import Submission.Proof.ChartGeometry
import Submission.Proof.SeamScale

/-! # Closing the robust-rate bootstrap

The refit uses the old robust coloring only on the sparse seam. The punctured
phase detector and the arithmetic norm labels control all ordinary rows outside
it. The radix is chosen after the fixed chart parameters have been determined.
-/
namespace Erdos138.Bootstrap
open Filter Finset FiberTransfer Guide

theorem refitting {A v : ℝ} (hA : 1 < A) (hv : 1 < v) (h : HasRate A) : HasRefits A v := by
  classical
  obtain ⟨γ,hγ,hrate⟩ := h
  intro δ hδ
  let ε := γ/4
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨ζ,hζ,μ,hμ,hflag⟩ := eventual_flag_refit.{0} hA hε hδ
  obtain ⟨m,hm,-,ξ,hξ,-,hscale⟩ := eventual_seam_scale hA (show 1 < 1+ζ by linarith) hδ 6 2
  obtain ⟨Λ,hΛ,C,e,hchart⟩ := eventual_chart_geometry m hm ε ξ hε hξ
  have hpoly := eventually_polynomial_le_pow hv (C:ℝ) e
  refine ⟨μ,hμ,?_⟩
  filter_upwards [hrate,hflag,hscale Λ hΛ C e,hchart,hpoly] with k hf hflag hs hch hc
  let L := ⌈A^k⌉₊
  obtain ⟨L',f,hlarge,hmargin⟩ := hf
  have hle : L ≤ L' := Nat.ceil_le.mpr hlarge
  have hm' : Margin L k ⌊4*ε*(k:ℝ)⌋₊ f := by
    have heq : 4*ε=γ := by dsimp [ε]; ring
    rw [heq]; intro a d hw c
    exact hmargin a d ⟨hw.1,fun j ↦ Icc_subset_Icc_right hle (hw.2 j)⟩ c
  obtain ⟨R,hR,hspan,hcap,hseam⟩ := hs
  obtain ⟨h,T,cert⟩ := hch R L hR hspan
  have hL : (L:ℝ) ≤ 2*A^k := by
    dsimp only [L]; have ht := Nat.ceil_lt_add_one (show 0≤A^k by positivity)
    linarith only [ht, one_le_pow₀ hA.le (n:=k)]
  obtain ⟨g,hg,herr⟩ := hflag L f h (chartOutside m Λ R ξ) (chartTag m Λ R k) T hL hm' hseam
    cert.two ((Nat.cast_le.mpr cert.size).trans hcap) cert.cases
  refine ⟨L,g,h,Nat.le_ceil _,hg,herr,fun w ↦ ?_⟩
  have ht := cert.skew k w
  exact (Nat.cast_le.mpr ht).trans (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hc)

/-- The robust rates are unbounded: each refit and lift multiplies an
already attained rate by `9/8`. The number of iterations is fixed before `k` grows. -/
theorem unbounded_rates (C : ℕ) : ∃ A : ℝ, (C:ℝ) ≤ A ∧ HasRate A := by
  let u : ℝ := 9/8
  have hu : 1<u := by norm_num [u]
  have hgrow {A : ℝ} (h1 : 1<A) (hR : HasRate A) : HasRate (u*A) := by
    apply refits_gain h1.le (one_lt_mul_of_lt_of_le hu h1.le) (v:=9/8) (by norm_num) (by norm_num) _
      (refitting h1 (by norm_num) hR)
    dsimp [u]; linarith
  have hr (n : ℕ) : HasRate (u^(n+1)) := by
    induction n with
    | zero => simpa using initial_rate hu (by norm_num [u])
    | succ n ih =>
      have h1 : 1<u^(n+1) := one_lt_pow₀ hu (by omega)
      simpa only [pow_succ' u (n+1)] using hgrow h1 ih
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hu).eventually_gt_atTop (C:ℝ)).exists
  exact ⟨_,hn.le.trans (pow_le_pow_right₀ hu.le (by omega)),hr n⟩

end Erdos138.Bootstrap
