import Submission.HN.TransitionChord

/-! # A quantitative intermediate-mass inequality at the critical exponent

`energy` uses the nonnegative Lebesgue integral, so a nonintegrable kernel
has energy `∞`, not zero. Its value on the diagonal is immaterial (we use
real division, giving zero there). Counting oriented switches, rather than
all squared increments, is sufficient since each switch costs exactly one.
-/

namespace HN.Transition
open MeasureTheory Metric Set Filter
open scoped ENNReal

noncomputable def kernel (g : Plane → ℝ) (p : Plane × Plane) : ℝ :=
  (g p.1 - g p.2)^2 / dist p.1 p.2 ^ 3

/-- The squared `H^(1/2)` seminorm on the unit disk in two real dimensions. -/
noncomputable def energy (g : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ p in pairs, ENNReal.ofReal (kernel g p) ∂vol₂

/-- Fubini presentation in the usual two disk variables. -/
theorem energy_eq_lintegral {g : Plane → ℝ} (hg : Measurable g) : energy g =
    ∫⁻ z in unitD, ∫⁻ y in unitD, ENNReal.ofReal ((g z - g y)^2 / dist z y ^ 3) :=
  setLIntegral_prod (fun p ↦ ENNReal.ofReal (kernel g p)) (by unfold kernel; fun_prop)

/-- Closed and open planar disks give identical restrictions of area measure. -/
theorem restrict_closedBall_eq_ball (x : Plane) (r : ℝ) :
    volume.restrict (closedBall x r) = volume.restrict (ball x r) := by
  apply Measure.restrict_congr_set
  filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume x r)] with z hz
  apply propext
  change dist z x ≤ r ↔ dist z x < r
  exact ⟨fun h ↦ h.lt_of_ne hz, le_of_lt⟩

/-- In particular the fractional seminorm may be supplied on the *open* disk. -/
theorem energy_eq_lintegral_open {g : Plane → ℝ} (hg : Measurable g) : energy g =
    ∫⁻ z in ball (0 : Plane) 1, ∫⁻ y in ball (0 : Plane) 1,
      ENNReal.ofReal ((g z - g y)^2 / dist z y ^ 3) := by
  simp only [energy_eq_lintegral hg, unitD, restrict_closedBall_eq_ball]

/-- Bridge from an ordinary real iterated integral. The integrability
hypothesis is essential because Lean's Bochner integral is zero off `L¹`. -/
theorem energy_eq_ofReal_integral {g : Plane → ℝ} (hi : IntegrableOn (kernel g) pairs vol₂) :
    energy g = ENNReal.ofReal (∫ z in unitD, ∫ y in unitD, (g z - g y)^2 / dist z y ^ 3) := by
  have h := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p ↦
    show 0 ≤ kernel g p by unfold kernel; positivity)
  rw [setIntegral_prod (kernel g) hi] at h
  exact h.symm

private theorem dyadic_kernel (d : ℝ) (hd : 0 < d) (L : ℕ) :
    ∑ h ∈ Finset.range L, (if d ≤ 2 / (2:ℝ)^h then ((2:ℝ)^h)^3 else 0) ≤
      64 / (7*d^3) := by
  have he (h : ℕ) : ((2:ℝ)^h)^3 = (8:ℝ)^h := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  induction L with
  | zero => simp; positivity
  | succ L ih =>
    rw [Finset.sum_range_succ]
    split_ifs with hL
    · have hpow : (2:ℝ)^L ≤ 2/d := by
        apply (le_div_iff₀ hd).mpr
        simpa [mul_comm] using (le_div_iff₀ (by positivity)).mp hL
      have hs : (∑ h ∈ Finset.range L, if d ≤ 2 / (2:ℝ)^h then ((2:ℝ)^h)^3 else 0) ≤
          ∑ h ∈ Finset.range L, (8:ℝ)^h := by
        apply Finset.sum_le_sum
        intro h _
        split_ifs
        · exact (he h).le
        · positivity
      rw [geom_sum_eq (by norm_num : (8:ℝ) ≠ 1)] at hs
      calc
        _ ≤ (8/7 : ℝ) * ((2:ℝ)^L)^3 := by rw [he]; linarith
        _ ≤ (8/7 : ℝ) * (2/d)^3 := by gcongr
        _ = _ := by ring
    · simpa using ih

private noncomputable def charge (g : Plane → ℝ) (h : ℕ) (p : Plane × Plane) : ℝ :=
  (switches g (2^h)).indicator (fun _ ↦ ((2:ℝ)^h)^3) p

private theorem charge_nonneg (g : Plane → ℝ) (h : ℕ) (p : Plane × Plane) : 0 ≤ charge g h p :=
  indicator_nonneg (fun _ _ ↦ by positivity) _

private theorem sum_charge_le (g : Plane → ℝ) (p : Plane × Plane) (L : ℕ) :
    ∑ h ∈ Finset.range L, charge g h p ≤ (64/7 : ℝ) * kernel g p := by
  classical
  by_cases hlev : p ∈ level g 0 ×ˢ level g 1
  · have h0 : g p.1 = 0 := hlev.1.1
    have h1 : g p.2 = 1 := hlev.2.1
    have hd : 0 < dist p.1 p.2 := dist_pos.mpr (by intro e; rw [e, h1] at h0; norm_num at h0)
    simpa [charge, Set.indicator, switches, hlev, kernel, h0, h1, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using dyadic_kernel _ hd L
  · have hz (h : ℕ) : p ∉ switches g (2^h) := fun H ↦ hlev H.1
    simp only [charge, indicator_of_notMem (hz _), Finset.sum_const_zero]
    unfold kernel; positivity

/-- The total switch budget, summed over *all* dyadic levels in any finite
prefix. No compactness, limit in `L²`, or hypothesized transition estimate. -/
theorem dyadic_budget {g : Plane → ℝ} (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hE : energy g ≤ ENNReal.ofReal M) (L : ℕ) :
    ∑ h ∈ Finset.range L, ((2:ℝ)^h)^3 * vol₂.real (switches g (2^h)) ≤ (64/7 : ℝ) * M := by
  classical
  have hc (h : ℕ) : Measurable (fun p ↦ ENNReal.ofReal (charge g h p)) :=
    (measurable_const.indicator (measurable_switches hg _)).ennreal_ofReal
  have he (h : ℕ) : ENNReal.ofReal (((2:ℝ)^h)^3 * vol₂.real (switches g (2^h))) =
      ∫⁻ p in pairs, ENNReal.ofReal (charge g h p) ∂vol₂ := by
    have hid : (fun p ↦ ENNReal.ofReal (charge g h p)) =
        (switches g (2^h)).indicator (fun _ ↦ ENNReal.ofReal (((2:ℝ)^h)^3)) := by
      ext p; by_cases hp : p ∈ switches g (2^h) <;> simp [charge, hp]
    rw [hid, setLIntegral_indicator (measurable_switches hg _), setLIntegral_const,
      inter_eq_self_of_subset_left (switches_sub _ _), ENNReal.ofReal_mul (by positivity),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top_of_subset (switches_sub _ _) finite_pairs)]
  have hK : Measurable (fun p ↦ ENNReal.ofReal (kernel g p)) := by unfold kernel; fun_prop
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  simp_rw [he]
  rw [← lintegral_finsetSum _ fun h _ ↦ hc h, ENNReal.ofReal_mul (by norm_num : 0 ≤ (64/7:ℝ))]
  calc
    _ ≤ ∫⁻ p in pairs, ENNReal.ofReal ((64/7 : ℝ) * kernel g p) ∂vol₂ :=
      lintegral_mono fun p ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ charge_nonneg g i p)]
        exact ENNReal.ofReal_le_ofReal (sum_charge_le g p L)
    _ = ENNReal.ofReal (64/7) * energy g := by
      simp only [ENNReal.ofReal_mul (by norm_num : 0 ≤ (64/7:ℝ)), lintegral_const_mul _ hK, energy]
    _ ≤ _ := by gcongr

private theorem area_unit : volume.real unitD = Real.pi := by
  simp [measureReal_def, unitD]

/-- Number of dyadic levels tested. -/
noncomputable def depth (M α : ℝ) : ℕ := ⌈((64/7 : ℝ)*M) / ((α*Real.pi)^2/2)⌉₊ + 1

/-- A uniform transition fraction; no optimality of the constant is claimed. -/
noncomputable def beta (M α : ℝ) : ℝ := α^2 / (8 * (2:ℝ)^(depth M α))

theorem beta_pos (M : ℝ) {α : ℝ} (hα : 0 < α) : 0 < beta M α := by unfold beta; positivity

/-- Critical intermediate-mass inequality in closed-disk area fractions. -/
theorem intermediate_unit {g : Plane → ℝ} (hg : Measurable g) (hb : ∀ z ∈ unitD, g z ∈ Icc 0 1)
    {M α : ℝ} (hM : 0 ≤ M) (hE : energy g ≤ ENNReal.ofReal M) (hα : 0 < α)
    (h0 : α ≤ mass {z | g z = 0} 0 1) (h1 : α ≤ mass {z | g z = 1} 0 1) :
    beta M α ≤ mass {z | 0 < g z ∧ g z < 1} 0 1 := by
  let L := depth M α
  let b := (α*Real.pi)^2 / 2
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hdepth : (64/7:ℝ)*M < (L:ℝ) * b := by
    apply (div_lt_iff₀ hbpos).mp
    have hc := Nat.le_ceil (((64/7:ℝ)*M)/b)
    change _ < ((⌈((64/7:ℝ)*M)/b⌉₊ + 1 : ℕ) : ℝ)
    push_cast; linarith
  change α ≤ volume.real (level g 0) / volume.real unitD at h0
  change α ≤ volume.real (level g 1) / volume.real unitD at h1
  rw [area_unit, le_div_iff₀ Real.pi_pos] at h0 h1
  have he : (α*Real.pi)^2 ≤ volume.real (level g 0) * volume.real (level g 1) := by
    rw [pow_two]; exact mul_le_mul h0 h1 (by positivity) measureReal_nonneg
  by_contra! hsmall
  change volume.real (middle g) / volume.real unitD < α^2 / (8*(2:ℝ)^L) at hsmall
  rw [area_unit, div_lt_iff₀ Real.pi_pos] at hsmall
  have hcharge (h : ℕ) (hh : h ∈ Finset.range L) :
      b ≤ ((2:ℝ)^h)^3 * vol₂.real (switches g (2^h)) := by
    have hs := level_count hg hb (n := 2^h) (by positivity)
    rw [area_unit, Nat.cast_pow, Nat.cast_ofNat] at hs
    have hh' : (2:ℝ)^h ≤ (2:ℝ)^L := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hh).le
    have hcost : (2:ℝ)^h * (4 * (Real.pi * volume.real (middle g))) ≤ b := calc
      _ ≤ (2:ℝ)^L * (4 * (Real.pi * ((α^2 / (8*(2:ℝ)^L)) * Real.pi))) := by gcongr
      _ = b := by unfold b; field_simp; ring
    dsimp [b] at hcost ⊢
    linarith only [hs,hcost,he]
  have ht := (Finset.sum_le_sum hcharge).trans (dyadic_budget hg hM hE L)
  simp [nsmul_eq_mul] at ht
  linarith

/-- Affine normalization of a disk by translation and a positive real dilation. -/
noncomputable def rescale (x : Plane) (r : ℝ) (z : Plane) : Plane := x + r • z

theorem mass_rescale (S : Set Plane) (x : Plane) {r : ℝ} (hr : 0 < r) :
    mass ((rescale x r) ⁻¹' S) 0 1 = mass S x r := by
  have hu : (rescale x r) ⁻¹' closedBall x r = unitD := by
    ext z
    simp only [mem_preimage, rescale, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, sub_zero, unitD]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ hr : r * ‖z‖ ≤ r * 1 ↔ ‖z‖ ≤ 1)
  have hv (D : Set Plane) : volume.real ((rescale x r) ⁻¹' D) = (r^2)⁻¹ * volume.real D := by
    change (volume ((fun z : Plane ↦ r • z) ⁻¹' (fun y ↦ x+y) ⁻¹' D)).toReal = _
    rw [Measure.addHaar_preimage_smul _ hr.ne', measure_preimage_add, Complex.finrank_real_complex,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]; rfl
  change volume.real (_ ∩ unitD) / volume.real unitD = _
  rw [← hu, ← preimage_inter, hv, hv, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Same estimate on an arbitrary disk, using exactly the energy of the
normalized mask (no dependence of `beta` on its radius or center). -/
theorem intermediate_disk {g : Plane → ℝ} (hg : Measurable g) (x : Plane) {r M α : ℝ} (hr : 0 < r)
    (hb : ∀ z, g z ∈ Icc 0 1) (hM : 0 ≤ M) (hE : energy (g ∘ rescale x r) ≤ ENNReal.ofReal M)
    (hα : 0 < α) (h0 : α ≤ mass {z | g z = 0} x r) (h1 : α ≤ mass {z | g z = 1} x r) :
    beta M α ≤ mass {z | 0 < g z ∧ g z < 1} x r := by
  have hm : Measurable (rescale x r) := by unfold rescale; fun_prop
  rw [← mass_rescale _ x hr] at h0 h1 ⊢
  exact intermediate_unit (hg.comp hm) (fun z _ ↦ hb _) hM hE hα h0 h1

end HN.Transition
