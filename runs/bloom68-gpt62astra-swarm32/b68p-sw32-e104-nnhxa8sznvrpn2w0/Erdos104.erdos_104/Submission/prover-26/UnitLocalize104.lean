import Submission.Localize104
import Submission.RankMap104

/-! # Localization for three-rich unit circles in the Euclidean plane -/

namespace Erdos104.Localize

open Finset EuclideanGeometry
open scoped EuclideanGeometry

/-- The four charts and extended unit arcs give ordered profiles for unit incidences. -/
noncomputable def circleProfiles : Profiles ℝ² (fun p c => dist p c = 1) where
  chart := RankMap.chart
  chart_inj := RankMap.chart_injective
  arc := RankMap.arc (1 / 4)
  cover c _ hcard hunit := RankMap.exists_chart_of_mem_unit c hcard hunit
  inj := by
    intro s B D hBD hord
    simpa only [lev, crossSet, RankMap.below] using
      RankMap.injOn_arc_levels (s := 1 / 4) (by norm_num) s B D hBD hord
  var := by
    intro s j S q t ht m
    simpa only [lev, RankMap.below, id_eq] using
      RankMap.arc_level_variation (s := 1 / 4) (by norm_num) S (fun _ => s) id q j t ht m

/-- Two distinct points are simultaneously at unit distance from at most two centers. -/
theorem card_unit_centers_through_pair_le_two (C : Finset ℝ²) {x y : ℝ²} (hxy : x ≠ y) :
    (C.filter fun c => dist x c = 1 ∧ dist y c = 1).card ≤ 2 := by
  classical
  let A : Sphere ℝ² := ⟨x, 1⟩
  let B : Sphere ℝ² := ⟨y, 1⟩
  have hAB : A ≠ B := fun h => hxy (congrArg Sphere.center h)
  have hmem {c : ℝ²} (hc : c ∈ C.filter (fun c => dist x c = 1 ∧ dist y c = 1)) :
      c ∈ A ∧ c ∈ B :=
    ⟨mem_sphere'.mpr (mem_filter.mp hc).2.1, mem_sphere'.mpr (mem_filter.mp hc).2.2⟩
  by_contra! hcard
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hcard
  rcases EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (by simp) hAB hab (hmem ha).1 (hmem hb).1 (hmem hc).1
      (hmem ha).2 (hmem hb).2 (hmem hc).2 with h | h
  · exact hac h.symm
  · exact hbc h.symm

private theorem exists_unit_triples (P C : Finset ℝ²)
    (hrich : ∀ c ∈ C, 3 ≤ (P.filter fun p => dist p c = 1).card) :
    ∃ tri : ℝ² → Finset ℝ²,
      ∀ c ∈ C, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, dist p c = 1 := by
  classical
  choose U hU hcard using fun c : C => Finset.exists_subset_card_eq (hrich c c.2)
  refine ⟨fun c => if hc : c ∈ C then U ⟨c, hc⟩ else ∅, ?_⟩
  intro c hc
  simp only [dif_pos hc]
  exact ⟨(hU ⟨c, hc⟩).trans (filter_subset ..), hcard ⟨c, hc⟩,
    fun _ hp => (mem_filter.mp (hU ⟨c, hc⟩ hp)).2⟩

/-- In a dense family of three-rich unit circles, choose three incident points per center
and localize these triples to patches at scale `k`. -/
theorem exists_unit_patches (P C : Finset ℝ²)
    (hrich : ∀ c ∈ C, 3 ≤ (P.filter fun p => dist p c = 1).card)
    (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (hkn : k ≤ P.card)
    (hlarge : 128 * d ≤ P.card) (hden : P.card ^ 2 ≤ d * C.card) :
    ∃ tri : ℝ² → Finset ℝ²,
      (∀ c ∈ C, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, dist p c = 1) ∧
      Patches P C tri (2048 * (8 * d) ^ 3) k := by
  classical
  obtain ⟨tri, htri⟩ := exists_unit_triples P C hrich
  refine ⟨tri, htri, patches_of_profiles circleProfiles P C tri htri ?_ d k hd hk hkn hlarge hden⟩
  intro x y hxy
  refine (card_le_card ?_).trans (card_unit_centers_through_pair_le_two C hxy)
  intro c hc
  obtain ⟨hcC, hx, hy⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hcC, (htri c hcC).2.2 x hx, (htri c hcC).2.2 y hy⟩

end Erdos104.Localize
