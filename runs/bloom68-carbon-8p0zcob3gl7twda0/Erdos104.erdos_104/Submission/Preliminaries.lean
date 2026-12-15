import FormalConjecturesUtil

/-!
# Preliminary Geometric and Combinatorial Bounds for Erdős Problem 104

This module establishes the fundamental two-intersection property of unit circles in `ℝ²`
and finiteness / pair-counting bounds on `K`-rich unit circles.
-/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- Any two distinct spheres in `ℝ²` intersect in a subset of a two-point set. -/
lemma subsingleton_or_pair_inter_spheres {s₁ s₂ : Sphere ℝ²} (hne : s₁ ≠ s₂) :
    ∃ a b : ℝ², ({p : ℝ² | p ∈ s₁ ∧ p ∈ s₂} : Set ℝ²) ⊆ {a, b} := by
  by_cases hempty : ({p : ℝ² | p ∈ s₁ ∧ p ∈ s₂} : Set ℝ²) = ∅
  · exact ⟨0, 0, by simp [hempty]⟩
  · obtain ⟨p₁, hp₁⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    by_cases hsub : ({p : ℝ² | p ∈ s₁ ∧ p ∈ s₂} : Set ℝ²) ⊆ {p₁}
    · exact ⟨p₁, p₁, hsub.trans (by simp)⟩
    · obtain ⟨p₂, hp₂, hp₂_ne⟩ := Set.not_subset.mp hsub
      rw [Set.mem_singleton_iff] at hp₂_ne
      refine ⟨p₁, p₂, fun p ⟨hps₁, hps₂⟩ => ?_⟩
      exact eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
        finrank_euclideanSpace_fin hne (Ne.symm hp₂_ne)
        hp₁.1 hp₂.1 hps₁ hp₁.2 hp₂.2 hps₂

/-- Any two distinct spheres in `ℝ²` share at most `2` points. -/
lemma ncard_inter_spheres_le_two {s₁ s₂ : Sphere ℝ²} (hne : s₁ ≠ s₂) :
    ({p : ℝ² | p ∈ s₁ ∧ p ∈ s₂} : Set ℝ²).ncard ≤ 2 := by
  obtain ⟨a, b, hsub⟩ := subsingleton_or_pair_inter_spheres hne
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_insert_le a {b}).trans (by simp))

/-- Given two distinct points `p ≠ q` in `ℝ²`, the set of unit spheres containing both `p` and `q`
is finite and has cardinality at most `2`. -/
lemma finite_and_ncard_unit_spheres_through_pair {p q : ℝ²} (hpq : p ≠ q) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ p ∈ s ∧ q ∈ s} : Set (Sphere ℝ²)).Finite ∧
    ({s : Sphere ℝ² | s.radius = 1 ∧ p ∈ s ∧ q ∈ s} : Set (Sphere ℝ²)).ncard ≤ 2 := by
  let S₁ : Sphere ℝ² := ⟨p, 1⟩
  let S₂ : Sphere ℝ² := ⟨q, 1⟩
  have hS : S₁ ≠ S₂ := fun h => hpq (congrArg Sphere.center h)
  have hf_inj : Set.InjOn Sphere.center {s : Sphere ℝ² | s.radius = 1 ∧ p ∈ s ∧ q ∈ s} := by
    intro s₁ hs₁ s₂ hs₂ hcenter
    cases s₁; cases s₂
    exact Sphere.mk.injEq _ _ _ _ |>.mpr ⟨hcenter, hs₁.1.trans hs₂.1.symm⟩
  have hf_maps : Sphere.center '' {s : Sphere ℝ² | s.radius = 1 ∧ p ∈ s ∧ q ∈ s} ⊆
      {c : ℝ² | c ∈ S₁ ∧ c ∈ S₂} := by
    rintro _ ⟨s, ⟨hr, hp, hq⟩, rfl⟩
    change s.center ∈ S₁ ∧ s.center ∈ S₂
    rw [mem_sphere, mem_sphere]
    rw [mem_sphere, dist_comm] at hp hq
    exact ⟨hp.trans hr, hq.trans hr⟩
  obtain ⟨a, b, hab⟩ := subsingleton_or_pair_inter_spheres hS
  have hfin_target : ({c : ℝ² | c ∈ S₁ ∧ c ∈ S₂} : Set ℝ²).Finite :=
    (Set.toFinite ({a, b} : Set ℝ²)).subset hab
  have hfin_img : (Sphere.center '' {s : Sphere ℝ² | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}).Finite :=
    hfin_target.subset hf_maps
  refine ⟨(Set.finite_image_iff hf_inj).mp hfin_img, ?_⟩
  rw [← Set.InjOn.ncard_image hf_inj]
  exact (Set.ncard_le_ncard hf_maps hfin_target).trans (ncard_inter_spheres_le_two hS)

/-- Every unit sphere containing at least `K ≥ 2` points of a finite set `P` belongs to a finite
family of cardinality at most `2 * P.offDiag.card`. -/
lemma finite_and_ncard_rich_unit_spheres (P : Finset ℝ²) {K : ℕ} (hK : 2 ≤ K) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
      Set (Sphere ℝ²)).Finite ∧
    ({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
      Set (Sphere ℝ²)).ncard ≤ 2 * P.offDiag.card := by
  classical
  have hF_fin : ∀ x ∈ P.offDiag,
      ({s : Sphere ℝ² | s.radius = 1 ∧ x.1 ∈ s ∧ x.2 ∈ s} : Set (Sphere ℝ²)).Finite :=
    fun x hx => (finite_and_ncard_unit_spheres_through_pair (Finset.mem_offDiag.mp hx).2.2).1
  let B : Finset (Sphere ℝ²) :=
    P.offDiag.biUnion fun x =>
      if hx : x ∈ P.offDiag then (hF_fin x hx).toFinset else ∅
  have hsub : {s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ⊆ (B : Set (Sphere ℝ²)) := by
    intro s ⟨hr, hcard⟩
    have hsub_fin : {p ∈ (P : Set ℝ²) | p ∈ s}.Finite :=
      P.finite_toSet.subset fun p hp => hp.1
    have htwo : 1 < {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := by omega
    obtain ⟨p, q, hp, hq, hpq⟩ := (Set.one_lt_ncard_iff hsub_fin).mp htwo
    have hx : (p, q) ∈ P.offDiag := Finset.mem_offDiag.mpr ⟨hp.1, hq.1, hpq⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨(p, q), hx, ?_⟩
    rw [dif_pos hx, Set.Finite.mem_toFinset]
    exact ⟨hr, hp.2, hq.2⟩
  refine ⟨B.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub B.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc
    B.card ≤ ∑ x ∈ P.offDiag, (if hx : x ∈ P.offDiag then (hF_fin x hx).toFinset else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ P.offDiag, 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [dif_pos hx, ← Set.ncard_eq_toFinset_card _ (hF_fin x hx)]
      exact (finite_and_ncard_unit_spheres_through_pair (Finset.mem_offDiag.mp hx).2.2).2
    _ = 2 * P.offDiag.card := by simp [Nat.mul_comm]

/-- Sharp pair double-counting bound on `K`-rich unit spheres:
at most `(2 * P.offDiag.card) / (K * (K - 1))` unit spheres contain at least `K` points of `P`. -/
lemma ncard_rich_unit_spheres_mul_le (P : Finset ℝ²) {K : ℕ} (hK : 2 ≤ K) :
    ({s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :
      Set (Sphere ℝ²)).ncard * (K * (K - 1)) ≤ 2 * P.offDiag.card := by
  classical
  have hS_fin := (finite_and_ncard_rich_unit_spheres P hK).1
  let S : Finset (Sphere ℝ²) := hS_fin.toFinset
  have hF_fin : ∀ x ∈ P.offDiag,
      ({s : Sphere ℝ² | s.radius = 1 ∧ x.1 ∈ s ∧ x.2 ∈ s} : Set (Sphere ℝ²)).Finite :=
    fun x hx => (finite_and_ncard_unit_spheres_through_pair (Finset.mem_offDiag.mp hx).2.2).1
  rw [Set.ncard_eq_toFinset_card _ hS_fin]
  have hsum_ge : S.card * (K * (K - 1)) ≤
      ∑ s ∈ S, (P.filter (fun p => p ∈ s)).offDiag.card := by
    calc
      S.card * (K * (K - 1)) = ∑ _s ∈ S, K * (K - 1) := by simp
      _ ≤ ∑ s ∈ S, (P.filter (fun p => p ∈ s)).offDiag.card := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs_mem : s ∈ {s : Sphere ℝ² | s.radius = 1 ∧ K ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} :=
          (Set.Finite.mem_toFinset hS_fin).mp hs
        have hcoe : ((P.filter (fun p => p ∈ s) : Finset ℝ²) : Set ℝ²) =
            {p ∈ (P : Set ℝ²) | p ∈ s} := by ext p; simp
        have hcard : K ≤ (P.filter (fun p => p ∈ s)).card := by
          rw [← Set.ncard_coe_finset, hcoe]
          exact hs_mem.2
        rw [Finset.offDiag_card, ← Nat.mul_sub_one]
        exact Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1)
  refine hsum_ge.trans ?_
  have hswap : (∑ s ∈ S, (P.filter (fun p => p ∈ s)).offDiag.card) =
      ∑ x ∈ P.offDiag, (S.filter (fun s => x.1 ∈ s ∧ x.2 ∈ s)).card := by
    simp only [Finset.card_eq_sum_ones]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨s, x⟩ _ => ⟨x, s⟩) ?_ ?_ ?_ ?_
    · rintro ⟨s, p, q⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter] at hmem ⊢
      exact ⟨⟨hmem.2.1.1, hmem.2.2.1.1, hmem.2.2.2⟩, hmem.1, hmem.2.1.2, hmem.2.2.1.2⟩
    · rintro ⟨s₁, x₁⟩ _ ⟨s₂, x₂⟩ _ h
      cases h; rfl
    · rintro ⟨⟨p, q⟩, s⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter] at hmem
      refine ⟨⟨s, ⟨p, q⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_filter]
      exact ⟨hmem.2.1, ⟨hmem.1.1, hmem.2.2.1⟩, ⟨hmem.1.2.1, hmem.2.2.2⟩, hmem.1.2.2⟩
    · intros; rfl
  rw [hswap]
  calc
    ∑ x ∈ P.offDiag, (S.filter (fun s => x.1 ∈ s ∧ x.2 ∈ s)).card
      ≤ ∑ _x ∈ P.offDiag, 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hsub_x : ((S.filter (fun s => x.1 ∈ s ∧ x.2 ∈ s) : Finset (Sphere ℝ²)) : Set (Sphere ℝ²)) ⊆
            {s : Sphere ℝ² | s.radius = 1 ∧ x.1 ∈ s ∧ x.2 ∈ s} := by
          intro s hs
          simp only [Finset.mem_coe, Finset.mem_filter] at hs
          have hs_mem := (Set.Finite.mem_toFinset hS_fin).mp hs.1
          exact ⟨hs_mem.1, hs.2.1, hs.2.2⟩
        rw [← Set.ncard_coe_finset]
        exact (Set.ncard_le_ncard hsub_x (hF_fin x hx)).trans
          (finite_and_ncard_unit_spheres_through_pair (Finset.mem_offDiag.mp hx).2.2).2
    _ = 2 * P.offDiag.card := by simp [Nat.mul_comm]

end Erdos104
