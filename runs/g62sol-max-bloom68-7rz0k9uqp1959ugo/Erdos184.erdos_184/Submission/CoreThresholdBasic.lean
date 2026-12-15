import Submission.Packing
import Submission.CutDense
import Submission.DFSCore
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Largest induced cores on a finite support

Peeling a vertex below the threshold loses exactly its current degree.
No induced set meeting the threshold can contain the deleted vertex, so the process
also proves that its result contains every induced set meeting the threshold.
-/

namespace Erdos184.CoreThreshold

open Finset SimpleGraph CutDense DFS

variable {V : Type*} {G H : SimpleGraph V} {U C : Finset V}

/-- Every vertex in `C` has at least `τ` neighbors in `C`. -/
def MinDegreeOn (G : SimpleGraph V) (C : Finset V) (τ : ℝ) : Prop :=
  ∀ v ∈ C, τ ≤ (degreeIn G C v : ℝ)

lemma restrict_on (G : SimpleGraph V) (U : Finset V) : On (restrict G U) U :=
  fun _ _ h ↦ (restrict_adj.mp h).2

lemma restrict_eq_self (hG : On G U) : restrict G U = G := by
  ext x y
  exact restrict_adj.trans ⟨And.left, fun h ↦ ⟨h, hG h⟩⟩

lemma finite_edgeSet_of_on (hG : On G U) : G.edgeSet.Finite := by
  refine ((U.finite_toSet.prod U.finite_toSet).image
    (fun p : V × V ↦ s(p.1, p.2))).subset ?_
  intro e he
  induction e using Sym2.ind with
  | h x y => exact ⟨(x, y), hG (G.mem_edgeSet.mp he), rfl⟩

/-- Splitting off a spanning subgraph of a finitely supported graph splits its edge count. -/
lemma edgeCount_sdiff_add (hG : On G U) (hHG : H ≤ G) :
    edgeCount (G \ H) + edgeCount H = edgeCount G := by
  rw [edgeCount, edgeCount, edgeCount, edgeSet_sdiff]
  exact Set.ncard_sdiff_add_ncard_of_subset (edgeSet_subset_edgeSet.mpr hHG)
    (finite_edgeSet_of_on hG)

/-- The difference graph contains precisely the original edges with an endpoint outside `C`. -/
lemma outside_adj_iff {x y : V} :
    (G \ restrict G C).Adj x y ↔ G.Adj x y ∧ (x ∉ C ∨ y ∉ C) := by
  classical
  rw [sdiff_adj, restrict_adj]
  tauto

/-- Erasing `v` from the support loses exactly its degree into that support. -/
lemma edgeCount_erase_add_degreeIn [DecidableEq V] (G : SimpleGraph V) {U : Finset V}
    {v : V} (hv : v ∈ U) :
    edgeCount (restrict G (U.erase v)) + degreeIn G U v = edgeCount (restrict G U) := by
  classical
  let F := restrict G U
  have herase : F.deleteIncidenceSet v = restrict G (U.erase v) := by
    ext x y
    simp only [F, deleteIncidenceSet_adj, restrict_adj, Finset.mem_erase]
    tauto
  have hn : F.neighborSet v = ↑(U.filter (G.Adj v)) := by
    ext w
    simp [F, hv, and_comm]
  have hi : (F.incidenceSet v).ncard = degreeIn G U v := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (F.incidenceSetEquivNeighborSet v),
      Nat.card_coe_set_eq, hn, Set.ncard_coe_finset, degreeIn]
  rw [← herase, edgeCount, edgeSet_deleteIncidenceSet, ← hi]
  exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ h.1) (finite_edgeSet_of_on (restrict_on G U))

/-- The quadratic edge bound, on an arbitrary ambient type. -/
lemma twice_edgeCount_restrict_le (G : SimpleGraph V) (U : Finset V) :
    2 * edgeCount (restrict G U) ≤ U.card ^ 2 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have h : restrict G ∅ = ⊥ := by ext; simp
    simp [h, edgeCount]
  | insert v U hv ih =>
    have h := edgeCount_erase_add_degreeIn G (mem_insert_self v U)
    rw [erase_insert hv] at h
    have hd : degreeIn G (insert v U) v ≤ U.card := by
      apply (Finset.card_le_card ?_ : _ ≤ U.card)
      intro w hw
      obtain ⟨hw, ha⟩ := Finset.mem_filter.mp hw
      exact (Finset.mem_insert.mp hw).resolve_left ha.ne.symm
    rw [card_insert_of_notMem hv, ← h]
    nlinarith only [ih, hd]

/-- A largest induced `τ`-core, with the strict peeling estimate when a vertex is deleted. -/
structure IsCore (G : SimpleGraph V) (U : Finset V) (τ : ℝ) (C : Finset V) : Prop where
  subset : C ⊆ U
  minDegree : MinDegreeOn G C τ
  greatest : ∀ {A : Finset V}, A ⊆ U → MinDegreeOn G A τ → A ⊆ C
  peel_le : (edgeCount (restrict G U) : ℝ) ≤
    (edgeCount (restrict G C) : ℝ) + τ * ((U.card : ℝ) - C.card)
  peel_lt : C ≠ U → (edgeCount (restrict G U) : ℝ) <
    (edgeCount (restrict G C) : ℝ) + τ * ((U.card : ℝ) - C.card)

lemma IsCore.edge_loss_le {τ : ℝ} (h : IsCore G U τ C) (hG : On G U) :
    (edgeCount (G \ restrict G C) : ℝ) ≤ τ * ((U.card : ℝ) - C.card) := by
  have he := edgeCount_sdiff_add hG (show restrict G C ≤ G from fun _ _ ha ↦ ha.1)
  have he' : (edgeCount (G \ restrict G C) : ℝ) + edgeCount (restrict G C) = edgeCount G := by
    exact_mod_cast he
  have hp := h.peel_le
  rw [restrict_eq_self hG] at hp
  linarith only [he', hp]

lemma IsCore.edge_loss_lt {τ : ℝ} (h : IsCore G U τ C) (hG : On G U) (hne : C ≠ U) :
    (edgeCount (G \ restrict G C) : ℝ) < τ * ((U.card : ℝ) - C.card) := by
  have he : (edgeCount (G \ restrict G C) : ℝ) + edgeCount (restrict G C) = edgeCount G := by
    exact_mod_cast edgeCount_sdiff_add hG (show restrict G C ≤ G from fun _ _ ha ↦ ha.1)
  have hp := h.peel_lt hne
  rw [restrict_eq_self hG] at hp
  linarith only [he, hp]

theorem exists_isCore (G : SimpleGraph V) (U : Finset V) (τ : ℝ) :
    ∃ C, IsCore G U τ C := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hs : MinDegreeOn G U τ
    · exact ⟨U, Finset.Subset.rfl, hs, fun h _ ↦ h, by simp, fun h ↦ (h rfl).elim⟩
    · obtain ⟨v, hv, hvdeg⟩ : ∃ v ∈ U, (degreeIn G U v : ℝ) < τ := by
        simpa only [MinDegreeOn, not_forall, not_le, exists_prop] using hs
      obtain ⟨C, hC⟩ := ih (U.erase v) (Finset.erase_ssubset hv)
      have hE : (edgeCount (restrict G (U.erase v)) : ℝ) + (degreeIn G U v : ℝ) =
          (edgeCount (restrict G U) : ℝ) := by
        exact_mod_cast edgeCount_erase_add_degreeIn G hv
      have hN : ((U.erase v).card : ℝ) + 1 = (U.card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one hv
      have hp := hC.peel_le
      have hstrict : (edgeCount (restrict G U) : ℝ) <
          (edgeCount (restrict G C) : ℝ) + τ * ((U.card : ℝ) - C.card) := by
        calc
          _ = (edgeCount (restrict G (U.erase v)) : ℝ) + degreeIn G U v := hE.symm
          _ < (edgeCount (restrict G (U.erase v)) : ℝ) + τ := add_lt_add_right hvdeg _
          _ ≤ _ := by rw [← hN]; linarith only [hp]
      refine ⟨C, hC.subset.trans (Finset.erase_subset _ _), hC.minDegree, ?_, hstrict.le,
        fun _ ↦ hstrict⟩
      intro A hAU hA
      apply hC.greatest _ hA
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun hwv ↦ (not_le_of_gt hvdeg)
        ((hA v (hwv ▸ hw)).trans (by exact_mod_cast degreeIn_mono G hAU v)), hAU hw⟩

/-- The largest induced set of minimum degree at least the threshold. -/
noncomputable def core (G : SimpleGraph V) (U : Finset V) (τ : ℝ) : Finset V :=
  (exists_isCore G U τ).choose

theorem isCore_core (G : SimpleGraph V) (U : Finset V) (τ : ℝ) : IsCore G U τ (core G U τ) :=
  (exists_isCore G U τ).choose_spec

theorem core_mono_threshold {τ η : ℝ} (hle : η ≤ τ) : core G U τ ⊆ core G U η :=
  (isCore_core G U η).greatest (isCore_core G U τ).subset
    (fun v hv ↦ hle.trans ((isCore_core G U τ).minDegree v hv))

/-- All vertices in `U` outside `C` having at least `η` neighbors in `C`. -/
noncomputable def heavy (G : SimpleGraph V) (U C : Finset V) (η : ℝ) : Finset V :=
  open scoped Classical in U.filter fun v ↦ v ∉ C ∧ η ≤ (degreeIn G C v : ℝ)

@[simp] lemma mem_heavy {η : ℝ} {v : V} :
    v ∈ heavy G U C η ↔ v ∈ U ∧ v ∉ C ∧ η ≤ (degreeIn G C v : ℝ) := by
  classical
  exact Finset.mem_filter

lemma disjoint_heavy (G : SimpleGraph V) (U C : Finset V) (η : ℝ) :
    Disjoint C (heavy G U C η) :=
  Finset.disjoint_left.mpr fun _ hC hS ↦ (mem_heavy.mp hS).2.1 hC

/-- Lowering the threshold from `τ` to `η` admits the entire previous core and all
vertices attached to it with at least `η` neighbors. -/
theorem core_union_heavy_subset [DecidableEq V] {τ η : ℝ} (hle : η ≤ τ) :
    core G U τ ∪ heavy G U (core G U τ) η ⊆ core G U η := by
  let C := core G U τ
  let S := heavy G U C η
  have hC := isCore_core G U τ
  apply (isCore_core G U η).greatest
  · exact Finset.union_subset hC.subset (fun _ hv ↦ (mem_heavy.mp hv).1)
  · intro v hv
    have hdeg : (degreeIn G C v : ℝ) ≤ degreeIn G (C ∪ S) v := by
      exact_mod_cast degreeIn_mono G Finset.subset_union_left v
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hle.trans ((hC.minDegree v hv).trans hdeg)
    · exact (mem_heavy.mp hv).2.2.trans hdeg

/-- At threshold `d/4` at least `d |U|/4` edges survive, hence the square-root bound. -/
theorem sqrt_le_card_core (hG : On G U) {d : ℝ} (hd : 0 ≤ d)
    (he : d * (U.card : ℝ) / 2 ≤ edgeCount G) :
    Real.sqrt (d * (U.card : ℝ) / 2) ≤ (core G U (d / 4)).card := by
  let C := core G U (d / 4)
  have hp := (isCore_core G U (d / 4)).peel_le
  rw [restrict_eq_self hG] at hp
  have hquad : 2 * (edgeCount (restrict G C) : ℝ) ≤ (C.card : ℝ) ^ 2 := by
    exact_mod_cast twice_edgeCount_restrict_le G C
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith only [he, hp, hquad, mul_nonneg hd (Nat.cast_nonneg C.card)]⟩

end Erdos184.CoreThreshold
