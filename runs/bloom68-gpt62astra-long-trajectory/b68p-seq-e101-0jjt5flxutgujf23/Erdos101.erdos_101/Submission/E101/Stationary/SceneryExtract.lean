import Submission.E101.Stationary.SceneryGrid
import Submission.E101.Stationary.SceneryIdentify

/-! # Whole-plane extraction for compact-valued lattice data

A single spatial kernel works on all bounded rational rectangles. A fixed
microscopic shift of the sampling indices does not affect any of the limits.
The entries of the array need not be periodic or themselves stationary.
-/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Function Set
open scoped ProbabilityTheory ENNReal BoundedContinuousFunction
noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

theorem tendsto_corner (q : Plane) : Tendsto (fun R => location R (cell R q)) atTop (𝓝 q) := by
  have h (x : ℝ) : Tendsto (fun R : ℝ => (⌊x*R⌋ : ℝ)/R) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun R : ℝ => x - 1/R) (h := fun _ => x)
      (by simpa using (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_id (x := atTop)))) tendsto_const_nhds ?_ ?_
    all_goals filter_upwards [eventually_gt_atTop 0] with R hR
    all_goals have hr : 0 < R := hR
    · apply (le_div_iff₀ hr).mpr; rw [sub_mul, div_mul_cancel₀ _ hr.ne']; linarith [Int.lt_floor_add_one (x*R)]
    · exact (div_le_iff₀ hr).mpr (Int.floor_le _)
  exact (h q.1).prodMk_nhds (h q.2)

/-- Corner laws on the joint space. The sites of the window are translated
as a set by `g`; at `g = 0` this is exactly the original crop. -/
def jointLaw (W : Window) (R : ℝ) (g : Site) (z : Site → Y) : Measure (Plane × Y) :=
  areaLaw W R (fun p => (location R (g+p), z (g+p)))

instance (W : Window) (R : ℝ) (g : Site) (z : Site → Y) : IsFiniteMeasure (jointLaw W R g z) := by
  unfold jointLaw; infer_instance

/-- Weak convergence of the actual finite joint measures on all windows, not
just convergence of averages without the macroscopic coordinate. -/
theorem exists_joint_lattice_kernel {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (z : ℕ → Site → Y) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane Y, IsMarkovKernel κ ∧
      ∀ (W : Window) (g : Site) (f : (Plane × Y) →ᵇ ℝ),
        Tendsto (fun n => ∫ v, f v ∂jointLaw W (R (s n)) g (z (s n))) atTop
          (𝓝 (∫ v, f v ∂(volume.restrict W.region) ⊗ₘ κ)) := by
  let u n := z n ∘ cell (R n)
  have hu n : Measurable (u n) := (measurable_of_countable _).comp (measurable_cell _)
  obtain ⟨s,hs,κ,hκ,h⟩ := exists_spatial_kernel_subseq (volume : Measure Plane) u hu
  refine ⟨s,hs,κ,hκ,fun W g f => ?_⟩
  let v := (volume : Measure Plane).restrict W.region
  have : IsFiniteMeasure v := inferInstanceAs (IsFiniteMeasure (volume.restrict W.region))
  let F := f.toContinuousMap.curry
  have hF : Integrable F v := (integrable_const (μ := v) ‖f‖).mono' F.continuous.aestronglyMeasurable
    (ae_of_all _ fun q => ((F q).norm_le (norm_nonneg f)).mpr fun y => f.norm_coe_le_norm (q,y))
  have hlim := h v Measure.restrict_le_self.absolutelyContinuous F hF
  have hn := hR.comp hs.tendsto_atTop
  let c n q := location (R (s n)) (cell (R (s n)) q)
  have hc n : Measurable (c n) := (measurable_of_countable (location (R (s n)))).comp (measurable_cell _)
  let e n q := f (c n q, u (s n) q)
  let d n q := f (q, u (s n) q)
  have hme n : Measurable (e n) := f.measurable.comp ((hc n).prodMk (hu _))
  have hmd n : Measurable (d n) := f.measurable.comp (measurable_id.prodMk (hu _))
  have hi n : Integrable (e n) v := (integrable_const (μ := v) ‖f‖).mono' (hme n).aestronglyMeasurable (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hj n : Integrable (d n) v := (integrable_const (μ := v) ‖f‖).mono' (hmd n).aestronglyMeasurable (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have he : Tendsto (fun n => ∫ q, e n q - d n q ∂v) atTop (𝓝 (∫ _ : Plane, (0:ℝ) ∂v)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ + ‖f‖) (fun n => ((hme n).sub (hmd n)).aestronglyMeasurable) (integrable_const _)
    · exact fun _ => ae_of_all _ fun _ => (norm_sub_le ..).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
    · refine ae_of_all _ fun q => squeeze_zero_norm (a := fun n => ‖F (c n q) - F q‖) (fun n => (F (c n q) - F q).norm_coe_le_norm _) ?_
      have hh := F.continuous.continuousAt.tendsto.comp ((tendsto_corner q).comp hn)
      simpa only [c,comp_apply,sub_self, norm_zero] using (hh.sub (tendsto_const_nhds (x := F q))).norm
  simp only [integral_sub (hi _) (hj _), integral_zero] at he
  have hd := tendsto_rounded_defect W g hn e hme (fun _ _ => f.norm_coe_le_norm _)
  change Tendsto (fun n => ∫ q, d n q ∂v) atTop (𝓝 (∫ q in W.region, ∫ y, f (q,y) ∂κ q)) at hlim
  rw [Measure.integral_compProd (f.integrable _)]
  have hh := hd.add (he.add hlim)
  simp only [v, sub_add_cancel, zero_add, comp_apply] at hh
  apply hh.congr'
  filter_upwards [hn.eventually_gt_atTop 0] with n hn'
  let zz (p : Site) := (location (R (s n)) p, z (s n) p)
  change _ = ∫ v, f v ∂areaLaw W (R (s n)) (fun p => zz (g+p))
  rw [← map_cell_rounded W g (R (s n)) hn' zz]
  exact (integral_map ((measurable_of_countable zz).comp (measurable_cell _)).aemeasurable f.measurable.aestronglyMeasurable).symm

end
end E101.Stationary.Scenery
