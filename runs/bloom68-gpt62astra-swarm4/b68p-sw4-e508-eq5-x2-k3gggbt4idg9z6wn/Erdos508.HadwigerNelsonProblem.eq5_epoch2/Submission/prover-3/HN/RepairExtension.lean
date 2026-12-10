import Submission.HN.RepairMass

/-! # Repair on the area-null leftover

A single ultrafilter of translations refines the area-density-one filter at
zero. Thus each finite list of its prescriptions holds at one common offset.
Taking the ultrafilter color at *every* vertex gives a proper global coloring,
not just one on a set of full area. It preserves the color of every density-one
point of the original disjoint palette.
-/

namespace HN.Repair
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Use outer area for complements, so this is a filter on all subsets. -/
private noncomputable def densityFilter : Filter Plane where
  sets := {S | Tendsto (mass Sᶜ 0) (𝓝[>] 0) (𝓝 0)}
  univ_sets := by
    change Tendsto (fun r ↦ mass univᶜ 0 r) (𝓝[>] 0) (𝓝 0)
    simp only [compl_univ, mass, empty_inter, measureReal_empty, zero_div]
    exact tendsto_const_nhds
  sets_of_superset {S T} hs hst :=
    squeeze_zero (fun r ↦ mass_nonneg _ _ r) (fun r ↦ mass_mono (compl_subset_compl.mpr hst) 0 r) hs
  inter_sets {S T} hs ht := by
    change Tendsto (mass (S ∩ T)ᶜ 0) (𝓝[>] 0) (𝓝 0)
    rw [compl_inter]
    apply squeeze_zero (fun r ↦ mass_nonneg _ _ r) (mass_union_le _ _ 0)
    have h : Tendsto (fun r ↦ mass Sᶜ 0 r + mass Tᶜ 0 r) (𝓝[>] 0) (𝓝 (0 + 0 : ℝ)) :=
      Tendsto.add hs ht
    simpa only [zero_add] using h

private instance : NeBot densityFilter := by
  constructor
  intro he
  have h := empty_mem_iff_bot.mpr he
  change Tendsto (mass (∅ : Set Plane)ᶜ 0) (𝓝[>] 0) (𝓝 0) at h
  rw [compl_empty] at h
  have h1 : Tendsto (mass univ 0) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun r hr ↦ (mass_univ_of_pos 0 hr).symm)
  exact zero_ne_one (tendsto_nhds_unique h h1)

private lemma densityFilter_le_ae : densityFilter ≤ ae volume := by
  intro S hS
  change Tendsto (mass Sᶜ 0) (𝓝[>] 0) (𝓝 0)
  have hn (r : ℝ) : volume (Sᶜ ∩ closedBall (0 : Plane) r) = 0 :=
    measure_mono_null inter_subset_left (mem_ae_iff.mp hS)
  have h : mass Sᶜ 0 = fun _ ↦ 0 := funext fun r ↦ by simp [mass, measureReal_def, hn r]
  rw [h]
  exact tendsto_const_nhds

/-- One choice works for all sets and all centers simultaneously. -/
theorem exists_density_ultrafilter : ∃ U : Ultrafilter Plane, (U : Filter Plane) ≤ ae volume ∧
    ∀ (S : Set Plane), NullMeasurableSet S volume → ∀ x ∈ densityOne S,
      ∀ᶠ t in U, x + t ∈ S := by
  refine ⟨Ultrafilter.of densityFilter, (Ultrafilter.of_le _).trans densityFilter_le_ae, ?_⟩
  intro S hS x hx
  apply (Ultrafilter.of_le densityFilter)
  change Tendsto (fun r ↦ mass ((x + ·) ⁻¹' Sᶜ) 0 r) (𝓝[>] 0) (𝓝 0)
  simpa only [mass_preimage_add] using tendsto_mass_compl_zero hS hx

/-- Repair any disjoint conull finite palette. All unit pairs are proper, including pairs
of exceptional points. Density-one labels are prescribed *everywhere*, and each resulting
fiber is equal to the given set modulo area zero. -/
theorem extend_palette {ι : Type*} [Finite ι] (S : ι → Set Plane)
    (hm : ∀ i, NullMeasurableSet (S i) volume) (hd : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hi : ∀ i, Independent (S i)) (hcov : ∀ᵐ x ∂volume, ∃ i, x ∈ S i) :
    ∃ c : Plane → ι, (∀ x y, dist x y = 1 → c x ≠ c y) ∧
      (∀ i, densityOne (S i) ⊆ c ⁻¹' {i}) ∧ (∀ i, c ⁻¹' {i} =ᵐ[volume] S i) ∧
      (∀ i, NullMeasurableSet (c ⁻¹' {i}) volume) := by
  classical
  obtain ⟨U, hU, hD⟩ := exists_density_ultrafilter
  have hcolor (x : Plane) : ∃ i, ∀ᶠ t in U, x + t ∈ S i :=
    Ultrafilter.eventually_exists_iff.mp (((measurePreserving_add_left volume x).quasiMeasurePreserving.ae hcov).filter_mono hU)
  choose c hc using hcolor
  have hfix (i : ι) {x : Plane} (hx : x ∈ densityOne (S i)) : c x = i := by
    by_contra hij
    obtain ⟨t, ht, ht'⟩ := ((hc x).and (hD _ (hm i) _ hx)).exists
    exact disjoint_left.mp (hd hij) ht ht'
  have ha (i : ι) : c ⁻¹' {i} =ᵐ[volume] S i := by
    have hdens : ∀ᵐ x ∂volume, ∀ j, x ∈ S j → x ∈ densityOne (S j) :=
      ae_all_iff.mpr (fun j ↦ ae_imp_of_ae_restrict (ae_tendsto_mass_one (S j)))
    filter_upwards [hdens, hcov] with x hx hx'
    apply propext
    change c x = i ↔ x ∈ S i
    refine ⟨fun hci ↦ ?_, fun h ↦ hfix i (hx i h)⟩
    obtain ⟨j, hj⟩ := hx'
    exact ((hfix j (hx j hj)).symm.trans hci) ▸ hj
  refine ⟨c, ?_, fun i _ hx ↦ hfix i hx, ha, fun i ↦ (hm i).congr (ha i).symm⟩
  intro x y hxy heq
  obtain ⟨t, htx, hty⟩ := ((hc x).and (hc y)).exists
  rw [← heq] at hty
  exact hi _ htx hty ((dist_add_right x y t).trans hxy)

end HN.Repair
