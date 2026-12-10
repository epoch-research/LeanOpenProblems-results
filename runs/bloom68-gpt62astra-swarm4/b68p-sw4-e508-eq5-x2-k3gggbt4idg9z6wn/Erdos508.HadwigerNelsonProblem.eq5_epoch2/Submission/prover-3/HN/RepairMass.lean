import Submission.HN.DiskMass

/-! # Canonical density-one representatives for the repair step

The radii in `densityOne` range over **all** positive real radii tending to zero.
Its Borel description uses countably many neighborhoods of the source and target;
the intersection over the radii in each source neighborhood is an intersection
of closed sets of centers and need not be countable.
-/

namespace HN.Repair
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal

/-- The usual closed-disk density-one points. Membership in `A` itself is not required. -/
def densityOne (A : Set Plane) : Set Plane := {x | Tendsto (mass A x) (𝓝[>] 0) (𝓝 1)}

lemma measurableSet_densityOne (A : Set Plane) : MeasurableSet (densityOne A) := by
  let U (n : ℕ) := ball (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ Ioi 0
  let V (k : ℕ) := closedBall (1 : ℝ) (1 / ((k : ℝ) + 1))
  have hU : (𝓝[>] (0 : ℝ)).HasBasis (fun _ : ℕ ↦ True) U :=
    Metric.nhds_basis_ball_inv_nat_succ.inf_principal _
  have hV : (𝓝 (1 : ℝ)).HasBasis (fun _ : ℕ ↦ True) V := Metric.nhds_basis_closedBall_inv_nat_succ
  have he : densityOne A = ⋂ k, ⋃ n, ⋂ r ∈ U n, (fun x ↦ mass A x r) ⁻¹' V k := by
    ext x
    simp only [densityOne, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage,
      hU.tendsto_iff hV, true_and, true_implies]
  rw [he]
  exact .iInter fun k ↦ .iUnion fun n ↦ (isClosed_biInter fun r _ ↦
    isClosed_closedBall.preimage (continuous_mass A r)).measurableSet

lemma mass_congr_ae {A B : Set Plane} (h : A =ᵐ[volume] B) (x : Plane) (r : ℝ) :
    mass A x r = mass B x r := by
  unfold mass
  exact congrArg (· / volume.real (closedBall x r)) (measureReal_congr (h.inter (EventuallyEq.refl _ _)))

lemma mass_preimage_add (A : Set Plane) (x : Plane) (r : ℝ) :
    mass ((x + ·) ⁻¹' A) 0 r = mass A x r := by
  have h : closedBall (0 : Plane) r = (x + ·) ⁻¹' closedBall x r := by simp [preimage_add_closedBall]
  simp only [mass, Measure.addHaar_real_closedBall_center volume]
  rw [h, ← preimage_inter, measureReal_def, measure_preimage_add]
  rfl

lemma mass_mono {A B : Set Plane} (h : A ⊆ B) (x : Plane) (r : ℝ) :
    mass A x r ≤ mass B x r := by
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  exact measureReal_mono (inter_subset_inter_left _ h)
    (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)

lemma mass_union_le (A B : Set Plane) (x : Plane) (r : ℝ) :
    mass (A ∪ B) x r ≤ mass A x r + mass B x r := by
  rw [mass, mass, mass, union_inter_distrib_right, ← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg

lemma mass_univ_of_pos (x : Plane) {r : ℝ} (hr : 0 < r) : mass univ x r = 1 := by
  simp only [mass, univ_inter]
  exact div_self (ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne).ne'

lemma mass_compl_of_pos {A : Set Plane} (hm : NullMeasurableSet A volume) (x : Plane)
    {r : ℝ} (hr : 0 < r) : mass Aᶜ x r = 1 - mass A x r := by
  have h : volume.real (A ∩ closedBall x r) + volume.real (Aᶜ ∩ closedBall x r) =
      volume.real (closedBall x r) := by
    simpa only [inter_comm A _, inter_comm Aᶜ _, ← sdiff_eq] using
      (measureReal_inter_add_sdiff₀ (μ := volume) (s := closedBall x r) hm measure_closedBall_lt_top.ne)
  have hD := (ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne).ne'
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm, mass, mass, ← add_div, h]
  exact div_self hD

lemma tendsto_mass_compl_zero {A : Set Plane} (hm : NullMeasurableSet A volume)
    {x : Plane} (hx : x ∈ densityOne A) : Tendsto (mass Aᶜ x) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r ↦ 1 - mass A x r) (𝓝[>] 0) (𝓝 (1 - 1 : ℝ)) :=
    tendsto_const_nhds.sub hx
  rw [sub_self] at h
  apply h.congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ (mass_compl_of_pos hm x hr).symm)

/-- Changing to the density-one representative changes no area. -/
lemma densityOne_ae_eq {A : Set Plane} (hm : NullMeasurableSet A volume) :
    densityOne A =ᵐ[volume] A := by
  filter_upwards [ae_imp_of_ae_restrict (ae_tendsto_mass_one A),
    ae_imp_of_ae_restrict (ae_tendsto_mass_one Aᶜ)] with x h₁ h₂
  apply propext
  refine ⟨fun hx ↦ ?_, h₁⟩
  by_contra hnot
  exact zero_ne_one (tendsto_nhds_unique (tendsto_mass_compl_zero hm hx) (h₂ hnot))

/-- The offset sets need only be disjoint almost everywhere for the *disk* inequality. -/
lemma mass_add_le_one_of_offsets {A : Set Plane} (hm : NullMeasurableSet A volume)
    (x y : Plane) (hd : ∀ᵐ u ∂volume, ¬ (x + u ∈ A ∧ y + u ∈ A)) (r : ℝ) :
    mass A x r + mass A y r ≤ 1 := by
  let D := closedBall (0 : Plane) r
  let B (z : Plane) := (z + ·) ⁻¹' A ∩ D
  have hsub (z : Plane) : B z ⊆ D := inter_subset_right
  have had : AEDisjoint volume (B x) (B y) := by
    apply compl_mem_ae_iff.mp
    filter_upwards [hd] with u hu h
    exact hu ⟨h.1.1, h.2.1⟩
  have hy : NullMeasurableSet (B y) volume :=
    (hm.preimage (measurePreserving_add_left volume y).quasiMeasurePreserving).inter
      measurableSet_closedBall.nullMeasurableSet
  have hfin (z : Plane) := measure_ne_top_of_subset (μ := volume) (hsub z) measure_closedBall_lt_top.ne
  rw [← mass_preimage_add A x, ← mass_preimage_add A y, mass, mass, ← add_div]
  apply div_le_one_of_le₀ _ measureReal_nonneg
  rw [← measureReal_union₀ hy had (hfin x) (hfin y)]
  exact measureReal_mono (union_subset (hsub x) (hsub y)) measure_closedBall_lt_top.ne

/-- The disk exclusion inequality makes the density-one representative pointwise independent. -/
lemma independent_densityOne {A : Set Plane}
    (h : ∀ x y : Plane, dist x y = 1 → ∀ r : ℝ, mass A x r + mass A y r ≤ 1) :
    Independent (densityOne A) := by
  intro x hx y hy hxy
  have hsum : Tendsto (fun r ↦ mass A x r + mass A y r) (𝓝[>] 0) (𝓝 (1 + 1 : ℝ)) :=
    Tendsto.add hx hy
  linarith [le_of_tendsto' hsum (h x y hxy)]

end HN.Repair
