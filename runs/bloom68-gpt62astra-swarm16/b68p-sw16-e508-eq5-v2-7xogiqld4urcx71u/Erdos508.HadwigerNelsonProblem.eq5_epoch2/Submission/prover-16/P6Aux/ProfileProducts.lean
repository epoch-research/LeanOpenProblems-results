import Submission.P6Aux.Profiles
import Submission.HN12.NoFullGerm

/-! Independent products and weak/strong pairings for weak-limit color weights. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
open scoped ENNReal MeasureTheory Topology

namespace HNProfile
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

/-- A bounded weak-* sequence can be tested against varying strongly convergent `L¹` tests. -/
theorem Tests.varying {f : ℕ → α → ℝ} {g w : α → ℝ} {v : ℕ → α → ℝ}
    (h : Tests μ f g) (hf : ∀ n, UnitMass μ (f n)) (hw : Integrable w μ)
    (hv : ∀ n, Integrable (v n) μ) (hd : Tendsto (fun n ↦ ∫ x, |v n x - w x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x * v n x ∂μ) atTop (𝓝 (∫ x, g x * w x ∂μ)) := by
  apply (h w hw).congr_dist
  apply squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) hd
  rw [dist_comm]; apply (hf n).pair_dist_le (hv n) hw

section prod

theorem UnitMass.comp_fst {f : α → ℝ} (h : UnitMass μ f) :
    UnitMass (μ.prod ν) (fun p : α × β ↦ f p.1) :=
  ⟨h.meas.comp_fst, quasiMeasurePreserving_fst.tendsto_ae h.range⟩

theorem UnitMass.comp_snd {g : β → ℝ} (h : UnitMass ν g) :
    UnitMass (μ.prod ν) (fun p : α × β ↦ g p.2) :=
  ⟨h.meas.comp_snd, quasiMeasurePreserving_snd.tendsto_ae h.range⟩

theorem UnitMass.prod {f : α → ℝ} {g : β → ℝ} (hf : UnitMass μ f) (hg : UnitMass ν g) :
    UnitMass (μ.prod ν) (fun p : α × β ↦ f p.1 * g p.2) := by
  refine ⟨hf.comp_fst.meas.mul hg.comp_snd.meas, ?_⟩
  filter_upwards [hf.comp_fst.range, hg.comp_snd.range] with p hp hq
  exact ⟨mul_nonneg hp.1 hq.1, mul_le_one₀ hp.2 hq.1 hq.2⟩

variable [SFinite μ] [SFinite ν]

/-- Weak-* nullity upgrades to strong `L¹` after applying an `L¹` kernel to bounded inputs. -/
theorem Tests.kernel {g : β → ℝ} {gn : ℕ → β → ℝ} (ht : Tests ν gn g)
    (hgn : ∀ n, UnitMass ν (gn n)) (hg : UnitMass ν g)
    {K : α × β → ℝ} (hK : Integrable K (μ.prod ν)) :
    Tendsto (fun n ↦ ∫ x, |(∫ y, gn n y * K (x,y) ∂ν) - ∫ y, g y * K (x,y) ∂ν| ∂μ) atTop (𝓝 0) := by
  let B (p : α × β) := |K p|
  let F (h : β → ℝ) (x : α) := ∫ y, h y * K (x,y) ∂ν
  have integ {h : β → ℝ} (hh : UnitMass ν h) : Integrable (F h) μ :=
    (hh.comp_snd.test_integrable hK).integral_prod_left
  have est {h : β → ℝ} (hh : UnitMass ν h) : ∀ᵐ x ∂μ, |F h x| ≤ ∫ y, B (x,y) ∂ν := by
    filter_upwards [hK.prod_right_ae] with x hx
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hh.test_integrable hx).norm hx.norm ?_)
    filter_upwards [hh.range] with y hy
    change |h y * K (x,y)| ≤ |K (x,y)|
    rw [abs_mul, abs_of_nonneg hy.1]; exact mul_le_of_le_one_left (abs_nonneg _) hy.2
  convert tendsto_integral_of_dominated_convergence (fun x : α ↦ (∫ y, B (x,y) ∂ν) + (∫ y, B (x,y) ∂ν))
    (f := (fun _ : α ↦ (0 : ℝ))) (F := (fun n x ↦ |F (gn n) x - F g x|))
    (fun n ↦ ((integ (hgn n)).1.sub (integ hg).1).norm)
    (hK.norm.integral_prod_left.add hK.norm.integral_prod_left) ?_ ?_ using 1
  · simp
  · intro n; filter_upwards [est (hgn n), est hg] with x h₁ h₂
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub ..).trans (add_le_add h₁ h₂)
  · filter_upwards [hK.prod_right_ae] with x hx
    exact tendsto_iff_dist_tendsto_zero.mp (ht _ hx)

/-- Independent-variable tensor products pass to the weak limit. Arbitrary joint `L¹`
tests are allowed, not just separable rectangles. -/
theorem Tests.prod {fn : ℕ → α → ℝ} {gn : ℕ → β → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : Tests μ fn f) (hg : Tests ν gn g) (hfn : ∀ n, UnitMass μ (fn n))
    (hgn : ∀ n, UnitMass ν (gn n)) (hf₀ : UnitMass μ f) (hg₀ : UnitMass ν g) :
    Tests (μ.prod ν) (fun n (z : α × β) ↦ fn n z.1 * gn n z.2) (fun z ↦ f z.1 * g z.2) := by
  intro K hK
  have fb {a : α → ℝ} {b : β → ℝ} (ha : UnitMass μ a) (hb : UnitMass ν b) :
      (∫ z : α × β, (a z.1 * b z.2) * K z ∂μ.prod ν) = ∫ x, a x * ∫ y, b y * K (x,y) ∂ν ∂μ := by
    rw [integral_prod _ ((ha.prod hb).test_integrable hK)]
    simp only [mul_assoc, integral_const_mul]
  simp only [fb (hfn _) (hgn _), fb hf₀ hg₀]
  apply hf.varying hfn (hg₀.comp_snd.test_integrable hK).integral_prod_left
    (fun n ↦ ((hgn n).comp_snd.test_integrable hK).integral_prod_left)
  exact hg.kernel hgn hg₀ hK

end prod
end HNProfile
