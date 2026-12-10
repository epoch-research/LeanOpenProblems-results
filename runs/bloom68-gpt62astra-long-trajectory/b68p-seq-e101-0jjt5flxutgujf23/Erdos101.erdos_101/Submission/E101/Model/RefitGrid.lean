import Submission.E101.Model.SceneSampleNames
import Submission.E101.Analysis.FitLawMass

/-! # The unit crop at positive integer scales

The corner law is exactly the law of the lower left corner of the cell of
an area-uniform point. No boundary-discarding estimate is used for the fit.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

def unitWindow : Window := (⟨(0,1), by decide⟩, ⟨(0,1), by decide⟩)

@[simp] theorem unit_region : unitWindow.region = Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 := by
  norm_num [unitWindow,Window.region,rect]

def area : Measure Plane := volume.restrict unitWindow.region

theorem area_eq_open : area = volume.restrict FitLaw.unitSquare := by
  rw [area,unit_region,FitLaw.unitSquare,Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Ico]

instance : IsProbabilityMeasure area := ⟨by rw [area_eq_open,Measure.restrict_apply_univ,FitLaw.volume_unitSquare]⟩

theorem ae_unit : ∀ᵐ q ∂area, q ∈ unitWindow.region := ae_restrict_mem (measurableSet_rect ..)

theorem rounded_unit {N : ℕ} (hN : 0 < N) : unitWindow.rounded 0 N = unitWindow.region := by
  have h : (N:ℝ) ≠ 0 := by positivity
  simp [Window.rounded,Window.region,unitWindow,edge,startAt,h]

abbrev root (N : ℕ) (q : Plane) := cell N q
abbrev corner (N : ℕ) (q : Plane) := location N (root N q)

theorem root_bounds {N : ℕ} (hN : 0 < N) {q : Plane} (hq : q ∈ unitWindow.region) :
    root N q ∈ (Ico (0:ℤ) N ×ˢ Ico (0:ℤ) N) := by
  have hr : (0:ℝ) < N := by exact_mod_cast hN
  have axis {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : ⌊x * N⌋ ∈ Ico (0:ℤ) N :=
    ⟨Int.floor_nonneg.mpr (mul_nonneg hx.1 hr.le),Int.floor_lt.mpr (by push_cast; nlinarith [mul_lt_mul_of_pos_right hx.2 hr])⟩
  rw [unit_region] at hq; exact ⟨axis hq.1,axis hq.2⟩

theorem corner_mem {N : ℕ} (hN : 0 < N) {q : Plane} (hq : q ∈ unitWindow.region) : corner N q ∈ unitWindow.region := by
  obtain ⟨h,k⟩ := root_bounds hN hq
  have hr : (0:ℝ) < N := by exact_mod_cast hN
  have axis {i : ℤ} (hi : i ∈ Ico (0:ℤ) N) : (i:ℝ)/N ∈ Ico (0:ℝ) 1 := by
    exact ⟨div_nonneg (by exact_mod_cast hi.1) hr.le,(div_lt_iff₀ hr).mpr (by simpa using (show (i:ℝ) < ((N:ℤ):ℝ) by exact_mod_cast hi.2))⟩
  rw [unit_region]; exact ⟨axis h,axis k⟩

variable {Y : Type*} [MeasurableSpace Y]

def observe (N : ℕ) (s : Cell → Y) (q : Plane) : Plane × Y := (corner N q,s (root N q))

@[fun_prop] theorem measurable_observe (N : ℕ) (s : Cell → Y) : Measurable (observe N s) :=
  (measurable_of_countable fun g : Cell => (location N g,s g)).comp (measurable_cell _)

theorem map_observe {N : ℕ} (hN : 0 < N) (s : Cell → Y) : area.map (observe N s) = jointLaw unitWindow N 0 s := by
  have h := map_cell_rounded unitWindow 0 (N:ℝ) (show 0 < (N:ℝ) by exact_mod_cast hN) (fun g => (location N g,s g))
  rw [rounded_unit hN] at h; exact h

/-- The strict test counts the finite list with multiplicity, each cell of area `1/N²`. -/
theorem area_cells {N : ℕ} (hN : 0 < N) (p : Cell → Prop) [DecidablePred p] :
    area.real {q | p (root N q)} = (mass N : ℝ) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      if p ((i:ℤ),(j:ℤ)) then 1 else 0 := by
  let a := {g : Cell | p g}
  have ma : MeasurableSet a := (to_countable a).measurableSet
  have mp := map_cell_rounded unitWindow 0 (N:ℝ) (show 0 < (N:ℝ) by exact_mod_cast hN) (id : Cell → Cell)
  rw [rounded_unit hN] at mp
  have eq := congrArg (fun ν : Measure Cell => ∫ g, a.indicator (1 : Cell → ℝ) g ∂ν) mp
  simp only [Function.id_comp, zero_add, id_eq] at eq
  rw [integral_map (measurable_cell _).aemeasurable ((measurable_one.indicator ma).aestronglyMeasurable),integral_areaLaw] at eq
  change (∫ q, (cell N ⁻¹' a).indicator 1 q ∂area) = _ at eq
  rw [integral_indicator_one (ma.preimage (measurable_cell _))] at eq
  simpa [Window.width,Window.height,Window.site,Window.start,unitWindow,startAt,sideAt,a,Set.indicator] using eq

end
end E101.Model.Refit
