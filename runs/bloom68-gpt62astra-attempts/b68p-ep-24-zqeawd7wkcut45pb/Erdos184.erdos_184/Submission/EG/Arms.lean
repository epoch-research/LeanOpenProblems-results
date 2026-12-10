import Submission.EG.Reservoir
import Submission.EG.ArmsSupply
import Submission.EG.ArmsPartition

/-! # Preparatory allocation for a single expander

`EG.Arms.three_allocated` returns `U` and an `Allocation E S U`. For a
preselected good triple use `allocate_of_good`. The order is always `S.card`.

* `(a.good i).route_finset` routes within the untouched `inside E (U i)`.
  `a.arms.request_load_le_route` gives its filter bound for non-reused slots.
* `a.arms.z i v b`, for `v ∈ S \ U i` and `b : Fin 2`, is the chosen port;
  `a.arms.picks.unique_edge` is global injectivity of unordered arm edges.
* `a.body_on i` gives the support for the body assigned to color `i`.
* `a.total` and `a.ledger` are the finset and multiplicity-one accounts of
  the whole graph, before spending any arms or routing any return paths.
-/
namespace EG.Arms
open Reservoir
noncomputable section

/-- The arm edge cannot be internal to its target color (its source is
outside), nor to another color (its port is in the target color). -/
theorem Supply.disjoint_interiors {E S U} (a : Supply E S U) (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    Disjoint a.edges (interiors E U) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hr
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, _, hin⟩ := Finset.mem_biUnion.mp hr
  have both : ∀ x ∈ armEdge a.port t, x ∈ U j := (Finset.mem_filter.mp hin).2
  by_cases h : j = t.color
  · subst j
    exact (Finset.mem_sdiff.mp (mem_slots.mp ht)).2 (both _ (Sym2.mem_mk_left ..))
  · exact Finset.disjoint_left.mp (hd h) (both _ (Sym2.mem_mk_right ..)) (Finset.mem_filter.mp (a.picks.neighbor t ht)).1

/-- Three good reservoirs, the shared arm supply, and a partition of exactly
the residual edges. Each interior is the *full* induced subgraph of `E`. -/
structure Allocation (E : Edges) (S : VSet) (U : Fin 3 → VSet) where
  disjointU : Pairwise fun i j => Disjoint (U i) (U j)
  good : ∀ i, Good S.card E S (U i)
  arms : Supply E S U
  body : Fin 3 → Edges
  body_on : ∀ i, On (S \ U i) (body i)
  body_disjoint : Pairwise fun i j => Disjoint (body i) (body j)
  bodies_eq : Finset.univ.biUnion body = E \ (arms.edges ∪ interiors E U)

namespace Allocation
variable {E : Edges} {S : VSet} {U : Fin 3 → VSet} (a : Allocation E S U)

include a in
theorem support_subset : support U ⊆ S := Finset.biUnion_subset.mpr fun i _ => (a.good i).subset

include a in
theorem support_size : ((support U).card : ℝ) ≤ 3 * sizeCap S.card := support_card_le fun i => (a.good i).size

include a in
theorem inside_disjoint : Pairwise fun i j => Disjoint (inside E (U i)) (inside E (U j)) :=
  interiors_pairwise E a.disjointU

theorem arms_disjoint_interiors : Disjoint a.arms.edges (interiors E U) := a.arms.disjoint_interiors a.disjointU

theorem arms_disjoint_inside (i) : Disjoint a.arms.edges (inside E (U i)) :=
  a.arms_disjoint_interiors.mono_right (inside_subset_interiors E U i)

theorem reserved_disjoint_bodies : Disjoint (a.arms.edges ∪ interiors E U) (Finset.univ.biUnion a.body) := by
  rw [a.bodies_eq]; exact Finset.disjoint_sdiff

theorem body_disjoint_arms (i) : Disjoint (a.body i) a.arms.edges :=
  a.reserved_disjoint_bodies.symm.mono (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) Finset.subset_union_left

theorem body_disjoint_inside (i j) : Disjoint (a.body i) (inside E (U j)) :=
  a.reserved_disjoint_bodies.symm.mono (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
    ((inside_subset_interiors E U j).trans Finset.subset_union_right)

/-- Each edge is assigned; none are discarded or charged twice. -/
theorem total : a.arms.edges ∪ interiors E U ∪ Finset.univ.biUnion a.body = E := by
  rw [a.bodies_eq]; exact Finset.union_sdiff_of_subset (Finset.union_subset a.arms.edges_subset (interiors_subset E U))

theorem body_subset (i) : a.body i ⊆ E := by
  have h := Finset.subset_biUnion_of_mem a.body (Finset.mem_univ i)
  rw [a.bodies_eq] at h
  exact h.trans Finset.sdiff_subset

private theorem add_values {A B : Edges} (hd : Disjoint A B) : A.val + B.val = (A ∪ B).val :=
  congrArg Finset.val (Finset.disjUnion_eq_union A B hd)

private theorem bind_colors (F : Fin 3 → Edges) (hd : Pairwise fun i j => Disjoint (F i) (F j)) :
    Finset.univ.val.bind (fun i => (F i).val) = (Finset.univ.biUnion F).val := by
  have h : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint F := fun _ _ _ _ hij => hd hij
  exact congrArg Finset.val (Finset.disjiUnion_eq_biUnion _ F h)

/-- Exact multiset ledger: one edge *per arm slot*, followed by the three
individual interiors and the three bodies. This equality retains multiplicity
even on the arm side before forming its image. -/
theorem ledger : (slots S U).val.map (armEdge a.arms.port) +
    Finset.univ.val.bind (fun i => (inside E (U i)).val) + Finset.univ.val.bind (fun i => (a.body i).val) = E.val := by
  have ha : (slots S U).val.map (armEdge a.arms.port) = a.arms.edges.val :=
    (Finset.image_val_of_injOn a.arms.picks.unique_edge).symm
  rw [ha, bind_colors (fun i => inside E (U i)) a.inside_disjoint, bind_colors a.body a.body_disjoint]
  change a.arms.edges.val + (interiors E U).val + (Finset.univ.biUnion a.body).val = E.val
  rw [add_values a.arms_disjoint_interiors, add_values a.reserved_disjoint_bodies, a.total]

end Allocation

/-- Allocate with an explicit integral capacity certificate. The `Good`
objects used here are retained verbatim for subsequent routing. -/
theorem allocate {E S U} (c : Capacity S.card) (onE : On S E) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (good : ∀ i, Good S.card E S (U i)) : Nonempty (Allocation E S U) := by
  obtain ⟨z, hp⟩ := choose_ports E S U c.pos fun i v hv =>
    Nat.cast_lt.mp (c.room.trans_le ((good i).degree v (Finset.sdiff_subset hv)))
  let a : Supply E S U := ⟨z, c.cap, hp, c.small⟩
  let F := E \ (a.edges ∪ interiors E U)
  have onF : On S F := fun _ _ h => onE (Finset.sdiff_subset h)
  obtain ⟨B, hB, dB, hu⟩ := partition_bodies onF hd
  exact ⟨⟨hd, good, a, B, hB, dB, hu⟩⟩

/-- Cutoff form for any **given** good triple. -/
theorem allocate_of_good : ∃ N : ℕ, ∀ {S : VSet} {E : Edges} {U : Fin 3 → VSet},
    N ≤ S.card → On S E → (Pairwise fun i j => Disjoint (U i) (U j)) → (∀ i, Good S.card E S (U i)) →
    Nonempty (Allocation E S U) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp eventually_capacity
  refine ⟨N, fun {S E U} hn onE hd good => ?_⟩
  obtain ⟨c⟩ := hN S.card hn
  exact allocate c onE hd good

/-- **Main integration theorem.** Choose the good reservoirs and prepare
all three bodies and all spare arms, before any body decomposition. -/
theorem three_allocated : ∃ N : ℕ, ∀ {S : VSet} {E : Edges} {h : ℝ}, N ≤ S.card → On S E →
    expansion S.card ≤ h → Expands E S h → ∃ U : Fin 3 → VSet, Nonempty (Allocation E S U) := by
  obtain ⟨R, hR⟩ := three_reservoirs
  obtain ⟨N, hN⟩ := allocate_of_good
  refine ⟨max R N, fun {S E h} hn onE hh he => ?_⟩
  obtain ⟨U, hd, hg⟩ := hR ((le_max_left ..).trans hn) onE hh he
  exact ⟨U, hN ((le_max_right ..).trans hn) onE hd hg⟩

end
end EG.Arms
