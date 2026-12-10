import FormalConjecturesUtil

/-! Comparing supports of perturbed angular states on two radial caps. -/
open Filter Real
open scoped Topology
namespace ChipsAsym
noncomputable section

def R (a z : ℝ) := 1/2+z^2*a

theorem tendsto_R (a : ℝ) : Tendsto (R a) (𝓝 0) (𝓝 (1/2 : ℝ)) := by
  have h : Continuous (R a) := by unfold R; fun_prop
  simpa [R] using h.continuousAt (x := 0) |>.tendsto

theorem radial_pos (a : ℝ) : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < R a z :=
  (tendsto_R a).eventually_const_lt (by norm_num)

/-- First-order phase variation gives a second-order support gain of d²/4. -/
theorem same_core {a b d : ℝ} {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : HasDerivAt f d 0)
    (hm : 0 < a-b+(d/2)^2) : ∀ᶠ z in 𝓝[≠] (0:ℝ), R b z * cos (f z) < R a z := by
  have hs : HasDerivAt (fun z => sin (f z / 2)) (d/2) 0 := by
    simpa [h0] using (hf.div_const (2:ℝ)).sin
  have hl : Tendsto (fun z : ℝ => sin (f z / 2) / z) (𝓝[≠] 0) (𝓝 (d/2)) := by
    simpa [slope_fun_def_field, h0] using hs.tendsto_slope
  have hR := (tendsto_R b).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 _)
  have hlim : Tendsto (fun z : ℝ => a-b+2*R b z * (sin (f z/2)/z)^2) (𝓝[≠] 0)
      (𝓝 (a-b+(d/2)^2)) := by
    convert tendsto_const_nhds (x := a-b) |>.add ((tendsto_const_nhds (x := (2:ℝ))).mul hR |>.mul (hl.pow 2)) using 1
    ring_nf
  filter_upwards [hlim.eventually_const_lt hm, self_mem_nhdsWithin] with z hp hz
  have hz' : z ≠ 0 := hz
  have ht : cos (f z) = 1 - 2*sin (f z/2)^2 := by
    calc
      _ = cos (2 * (f z/2)) := by congr 1; ring
      _ = _ := by rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq (f z/2)]
  rw [ht]
  have hpos := mul_pos hp (sq_pos_of_ne_zero hz')
  field_simp [hz'] at hpos
  unfold R at hpos ⊢
  nlinarith only [hpos]

theorem same {a b x : ℝ} {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : HasDerivAt f (2*sqrt 2*x) 0) (hm : b-a < 2*x^2) :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), R b z * cos (f z) < R a z := by
  apply same_core h0 hf
  nlinarith [show (2 * sqrt 2 * x / 2)^2 = 2 * x^2 by
    calc _ = (sqrt 2)^2*x^2 := by ring
         _ = _ := by rw [sq_sqrt (by norm_num)]]

theorem opp {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hc : cos (f 0) < 1) :
    ∀ᶠ z in 𝓝 (0:ℝ), R b z * cos (f z) < R a z := by
  exact (tendsto_R b |>.mul (Real.continuous_cos.continuousAt.comp hf).tendsto).eventually_lt (tendsto_R a) (by simp only [Function.comp_apply]; linarith)

end
end ChipsAsym
