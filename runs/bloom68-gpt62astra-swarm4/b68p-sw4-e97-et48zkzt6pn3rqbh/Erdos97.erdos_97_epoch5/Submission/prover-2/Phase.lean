import FormalConjecturesUtil

/-! # Local phase for a pair of perturbed radii -/

open Filter
open scoped Topology

namespace E97

noncomputable def radius (h e : ℝ) : ℝ := 1 / 2 + e^2 * h / 8

-- Four times the product of the two radii; its value at zero is one.
private noncomputable def phaseDen (h k e : ℝ) : ℝ :=
  (1 + e^2 * h / 4) * (1 - e^2 * k / 4)

private noncomputable def phaseArg (h k a e : ℝ) : ℝ :=
  (e * a / 2) * Real.sqrt ((1 + e^2 * a^2 / 16) / phaseDen h k e)

noncomputable def phase (h k a e : ℝ) : ℝ := 2 * Real.arcsin (phaseArg h k a e)

theorem phase_zero (h k a : ℝ) : phase h k a 0 = 0 := by
  simp [phase, phaseArg]

private theorem phaseArg_deriv (h k a : ℝ) : HasDerivAt (phaseArg h k a) (a / 2) 0 := by
  let s (e : ℝ) := Real.sqrt ((1 + e^2 * a^2 / 16) / phaseDen h k e)
  have hs : DifferentiableAt ℝ s 0 := by
    dsimp [s, phaseDen]
    fun_prop (disch := norm_num)
  -- The derivative of the square-root factor is multiplied by zero in the product rule.
  have hp := ((hasDerivAt_mul_const (x := (0 : ℝ)) a).div_const 2).fun_mul hs.hasDerivAt
  change HasDerivAt (fun e => (e * a / 2) * s e) (a / 2) 0
  simpa [s, phaseDen] using hp

theorem phase_deriv (h k a : ℝ) : HasDerivAt (phase h k a) a 0 := by
  have ha : HasDerivAt Real.arcsin 1 (phaseArg h k a 0) := by
    simpa [phaseArg] using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  convert! (ha.comp 0 (phaseArg_deriv h k a)).const_mul 2 using 1
  ring

theorem phase_bar (h k a : ℝ) (hh : h - k = a^2) :
    ∀ᶠ e in 𝓝 (0 : ℝ), (radius h e)^2 + (radius (-k) e)^2 +
      2 * radius h e * radius (-k) e * Real.cos (phase h k a e) = 1 := by
  have hd : ContinuousAt (phaseDen h k) 0 := by
    unfold phaseDen
    fun_prop
  have hpos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < phaseDen h k e :=
    hd.tendsto.eventually_const_lt (by norm_num [phaseDen])
  have harg : ∀ᶠ e in 𝓝 (0 : ℝ), phaseArg h k a e ∈ Set.Icc (-1 : ℝ) 1 :=
    (phaseArg_deriv h k a).continuousAt.eventually_mem
      (Icc_mem_nhds (by norm_num [phaseArg]) (by norm_num [phaseArg]))
  filter_upwards [hpos, harg] with e he hu
  have hsq : phaseDen h k e * (phaseArg h k a e)^2 =
      (e * a / 2)^2 * (1 + e^2 * a^2 / 16) := by
    have hr : 0 ≤ (1 + e^2 * a^2 / 16) / phaseDen h k e :=
      div_nonneg (by positivity) he.le
    rw [phaseArg, mul_pow, Real.sq_sqrt hr, mul_left_comm, mul_div_cancel₀ _ he.ne']
  rw [phase, Real.cos_two_mul_eq_one_sub, Real.sin_arcsin' hu]
  calc
    _ = (1 + e^2 * (h - k) / 8)^2 - phaseDen h k e * (phaseArg h k a e)^2 := by
      unfold radius phaseDen
      ring
    _ = 1 := by rw [hsq, hh]; ring

end E97
