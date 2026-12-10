import Submission.E101.Topology.RadialReadings
import Submission.E101.Stationary.CrossGeometry

/-! # Signed compact readings of a two-coefficient affine jet

Use the **Euclidean** closed ball and the existing `Radial.finite` chart.
The zeroth coordinate is the lab intercept, the first is `R * slope`.
The compact scalar is the radial interval, with `-1,+1` the signed infinities.
At the sole potential blind time we choose the value zero (Lean's `0 / 0`);
no limit claim there depends on this choice.
-/
namespace E101.Stationary.JetSample
open E101.Radial MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal ProbabilityTheory
noncomputable section

abbrev Coeff := EuclideanSpace ℝ (Fin 2)
abbrev Jet := Fiber Coeff
abbrev Scalar := Fiber ℝ

def affine (τ : ℝ) : Coeff →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + τ • EuclideanSpace.projₗ 1

@[simp] theorem affine_apply (τ : ℝ) (j : Coeff) : affine τ j = j 0 + τ * j 1 := rfl

/-- Frozen coefficients of the lab wire `t ↦ k + d*t`, in macroscopic time. -/
def labJet (R k d : ℝ) : Jet := finite (!₂[k, R*d] : Coeff)

private def lead (x : ℝ × Jet) : ℝ := affine x.1 x.2.val

@[fun_prop] private theorem continuous_lead : Continuous lead := by
  have h (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_subtype_val.comp (continuous_snd (X := ℝ) (Y := Jet)))
  exact (h 0).add (continuous_fst.mul (h 1))

/-- The continuous denominator vanishes exactly at a boundary jet annihilated
by evaluation at the supplied time. -/
def denom (x : ℝ × Jet) : ℝ := height x.2 + |lead x|

@[fun_prop] theorem continuous_denom : Continuous denom :=
  (continuous_height.comp continuous_snd).add continuous_lead.abs

def Good (τ : ℝ) (j : Jet) := denom (τ,j) ≠ 0

@[simp] theorem good_boundary_iff (τ : ℝ) (e : Direction Coeff) :
    Good τ (boundary e) ↔ e.val 0 + τ * e.val 1 ≠ 0 := by simp [Good, denom, lead]

theorem bad_time_unique (e : Direction Coeff) {t s : ℝ} (ht : ¬Good t (boundary e)) (hs : ¬Good s (boundary e)) : t = s := by
  simp only [good_boundary_iff, not_ne_iff] at ht hs
  by_contra hne
  have h : (t-s)*e.val 1 = 0 := by linarith only [ht,hs]
  have hd := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  rw [hd,mul_zero,add_zero] at ht
  have hz : e.val = 0 := by apply PiLp.ext; intro i; fin_cases i <;> assumption
  have := norm_eq_of_mem_sphere e; simp [hz] at this

theorem measurableSet_good : MeasurableSet {x : ℝ × Jet | Good x.1 x.2} :=
  (measurableSet_eq_fun continuous_denom.measurable measurable_const).compl

/-- A total Borel readout, jointly continuous off the exceptional locus. -/
def eval (τ : ℝ) (j : Jet) : Scalar :=
  ⟨lead (τ,j) / denom (τ,j), mem_closedBall_zero_iff.mpr <| by
    rw [Real.norm_eq_abs, abs_div]
    have h := height_nonneg j
    by_cases hz : denom (τ,j) = 0
    · simp [hz]
    have hp : 0 < denom (τ,j) := lt_of_le_of_ne (add_nonneg h (abs_nonneg _)) (Ne.symm hz)
    rw [abs_of_pos hp, div_le_one hp]; exact le_add_of_nonneg_left h⟩

@[fun_prop] theorem measurable_eval : Measurable (uncurry eval) :=
  (continuous_lead.measurable.div continuous_denom.measurable).subtype_mk

theorem continuousAt_eval {x : ℝ × Jet} (hx : Good x.1 x.2) : ContinuousAt (uncurry eval) x :=
  tendsto_subtype_rng.mpr (continuous_lead.continuousAt.div continuous_denom.continuousAt hx)

theorem reads_eval (τ : ℝ) (j : Jet) : Reads (affine τ) j (eval τ j) := by
  change denom (τ,j) * (lead (τ,j) / denom (τ,j)) = lead (τ,j)
  by_cases hz : denom (τ,j) = 0
  · have h : |lead (τ,j)| = 0 := (add_eq_zero_iff_of_nonneg (height_nonneg j) (abs_nonneg _)).mp hz |>.2
    simp [abs_eq_zero.mp h]
  field_simp

@[simp] theorem eval_finite (τ : ℝ) (j : Coeff) : eval τ (finite j) = finite (j 0 + τ*j 1) :=
  (reads_finite_iff ..).mp (reads_eval ..)

@[simp] theorem eval_labJet (R k d τ : ℝ) : eval τ (labJet R k d) = finite (k + (R*τ)*d) := by
  unfold labJet; rw [eval_finite]; congr 1; change k + τ*(R*d) = _; ring

theorem eval_boundary_pos (τ : ℝ) (e : Direction Coeff) (h : 0 < e.val 0 + τ * e.val 1) :
    (eval τ (boundary e)).val = 1 := (reads_boundary_pos (L := affine τ) h _).mp (reads_eval ..)

theorem eval_boundary_neg (τ : ℝ) (e : Direction Coeff) (h : e.val 0 + τ * e.val 1 < 0) :
    (eval τ (boundary e)).val = -1 := (reads_boundary_neg (L := affine τ) h _).mp (reads_eval ..)

private theorem restore_affine (t : ℝ) (j : Coeff) :
    (height (finite j))⁻¹ * lead (t,finite j) = affine t j := by
  simpa only [unscale, map_smul, smul_eq_mul, lead] using congrArg (affine t) (unscale_finite j)

/-- Signed divergence of the **actual** finite readings, also for moving
macroscopic crossing times. This is the time-dependent analogue of
`Radial.tendsto_read_atTop` / `Radial.tendsto_read_atBot`. -/
theorem signed_escape {ι : Type*} {l : Filter ι} {t : ι → ℝ} {τ : ℝ} (ht : Tendsto t l (𝓝 τ))
    {j : ι → Coeff} {e : Direction Coeff} (hj : Tendsto (fun n => finite (j n)) l (𝓝 (boundary e))) :
    (0 < affine τ e.val → Tendsto (fun n => affine (t n) (j n)) l atTop) ∧
    (affine τ e.val < 0 → Tendsto (fun n => affine (t n) (j n)) l atBot) := by
  have hl := (continuous_lead.tendsto (τ,boundary e)).comp (ht.prodMk_nhds hj)
  exact ⟨fun hp => ((inv_height_escape hj).atTop_mul_pos hp hl).congr (fun n => restore_affine ..),
    fun hn => ((inv_height_escape hj).atTop_mul_neg hn hl).congr (fun n => restore_affine ..)⟩

/-- At a good time finiteness is equivalent, not merely implied in one direction. -/
theorem finite_eval_iff (τ : ℝ) (j : Jet) (hg : Good τ j) : 0 < height (eval τ j) ↔ 0 < height j := by
  rcases finite_or_boundary j with ⟨v,rfl⟩ | ⟨e,rfl⟩
  · rw [eval_finite]; exact iff_of_true (height_finite_pos _) (height_finite_pos _)
  have hn : affine τ e.val ≠ 0 := by simpa [Good, denom, lead] using hg
  have hr := reads_eval τ (boundary e)
  rcases hn.lt_or_gt with hn | hp
  · have h := (reads_boundary_neg hn _).mp hr
    simp [height, h, norm_eq_of_mem_sphere e]
  · have h := (reads_boundary_pos hp _).mp hr
    simp [height, h, norm_eq_of_mem_sphere e]

/-- Fix even a *boundary* coefficient first. An affine polynomial on this ray
is nonzero, so at most one time is excluded (none if the slope is zero). -/
theorem ae_good_time (j : Jet) : ∀ᵐ τ : ℝ, Good τ j := by
  rcases finite_or_boundary j with ⟨v,rfl⟩ | ⟨e,rfl⟩
  · exact ae_of_all _ fun τ => (add_pos_of_pos_of_nonneg (height_finite_pos v) (abs_nonneg _)).ne'
  apply ae_iff.mpr
  have h : {τ | ¬Good τ (boundary e)}.Subsingleton := fun _ ht _ hs => bad_time_unique e ht hs
  exact h.countable.measure_zero _

/-- Fubini on each individual offset line, for *any* coefficient law. -/
theorem ae_good_line (P : Measure Jet) [SFinite P] : ∀ᵐ τ : ℝ, ∀ᵐ j ∂P, Good τ j :=
  (Measure.ae_ae_comm measurableSet_good).mpr (ae_of_all _ ae_good_time)

end
end E101.Stationary.JetSample
