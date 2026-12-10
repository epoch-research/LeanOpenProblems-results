import Submission.OwnedSpokeProfile4

/-!
# High-degree parking after a sparse approximation

Split a finite graph into the edges whose endpoints both have low original degree
and all remaining edges.  An explicit orientation of the parked edges points from
a high-degree endpoint, with ties broken by a finite vertex ordering.  Its actual
outdegrees are dominated by the full high-degree packets, even when a particular
actual outdegree falls below the threshold.
-/

namespace HighDegreeParking

open scoped BigOperators

section Single

variable {V : Type*} [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℕ)

/-- Keep precisely the original edges with two low-degree endpoints. -/
def lowGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ G.degree u < T ∧ G.degree v < T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Park precisely the original edges with at least one high-degree endpoint. -/
def parkedGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (T ≤ G.degree u ∨ T ≤ G.degree v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance decidableLowGraphAdj : DecidableRel (lowGraph G T).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ G.degree u < T ∧ G.degree v < T))

instance decidableParkedGraphAdj : DecidableRel (parkedGraph G T).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ (T ≤ G.degree u ∨ T ≤ G.degree v)))

lemma lowGraph_le : lowGraph G T ≤ G := fun _ _ h => h.1

lemma parkedGraph_le : parkedGraph G T ≤ G := fun _ _ h => h.1

/-- Exact original-edge coverage. -/
theorem low_sup_parked : lowGraph G T ⊔ parkedGraph G T = G := by
  ext u v
  change ((G.Adj u v ∧ G.degree u < T ∧ G.degree v < T) ∨
    (G.Adj u v ∧ (T ≤ G.degree u ∨ T ≤ G.degree v))) ↔ G.Adj u v
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hu : G.degree u < T
    · by_cases hv : G.degree v < T
      · exact Or.inl ⟨h, hu, hv⟩
      · exact Or.inr ⟨h, Or.inr (by omega)⟩
    · exact Or.inr ⟨h, Or.inl (by omega)⟩

/-- No original edge is put in both parts. -/
theorem disjoint_edgeSets : Disjoint (lowGraph G T).edgeSet (parkedGraph G T).edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he h'
  induction e using Sym2.ind with
  | _ u v =>
      have hlow := (lowGraph G T).mem_edgeSet.mp he
      have hpark := (parkedGraph G T).mem_edgeSet.mp h'
      change G.Adj u v ∧ G.degree u < T ∧ G.degree v < T at hlow
      change G.Adj u v ∧ (T ≤ G.degree u ∨ T ≤ G.degree v) at hpark
      omega

lemma disjoint_edgeFinsets :
    Disjoint (lowGraph G T).edgeFinset (parkedGraph G T).edgeFinset := by
  apply Finset.disjoint_left.mpr
  intro e he h'
  exact Set.disjoint_left.mp (disjoint_edgeSets G T)
    ((lowGraph G T).mem_edgeFinset.mp he) ((parkedGraph G T).mem_edgeFinset.mp h')

lemma union_edgeFinsets [DecidableEq V] :
    (lowGraph G T).edgeFinset ∪ (parkedGraph G T).edgeFinset = G.edgeFinset := by
  ext e
  simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
  change e ∈ ((lowGraph G T).edgeSet ∪ (parkedGraph G T).edgeSet) ↔ e ∈ G.edgeSet
  rw [← SimpleGraph.edgeSet_sup, low_sup_parked]

/-- The low graph retains no more original edges than its input. -/
lemma card_low_edgeFinset_le : (lowGraph G T).edgeFinset.card ≤ G.edgeFinset.card :=
  Finset.card_le_card (SimpleGraph.edgeFinset_mono (lowGraph_le G T))

/-- The parked graph retains no more original edges than its input. -/
lemma card_parked_edgeFinset_le : (parkedGraph G T).edgeFinset.card ≤ G.edgeFinset.card :=
  Finset.card_le_card (SimpleGraph.edgeFinset_mono (parkedGraph_le G T))

/-- A high original-degree vertex is isolated in the low graph. -/
theorem low_degree_eq_zero {v : V} (hv : T ≤ G.degree v) :
    (lowGraph G T).degree v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := ((lowGraph G T).mem_neighborFinset v w).mp hw
  exact (Nat.not_lt.mpr hv) h.2.1

/-- The kept graph has strictly bounded degree; positivity handles isolated high vertices. -/
theorem low_degree_lt (hT : 0 < T) (v : V) : (lowGraph G T).degree v < T := by
  by_cases hv : T ≤ G.degree v
  · rw [low_degree_eq_zero G T hv]
    exact hT
  · exact lt_of_le_of_lt (SimpleGraph.degree_le_of_le (lowGraph_le G T)) (by omega)

/-- Orient from a high endpoint; high-high ties use one fixed vertex ordering. -/
noncomputable def arc (u v : V) : Prop :=
  G.Adj u v ∧ T ≤ G.degree u ∧
    (G.degree v < T ∨ Fintype.equivFin V u < Fintype.equivFin V v)

lemma arc_adj {u v : V} (h : arc G T u v) : G.Adj u v := h.1

lemma arc_high {u v : V} (h : arc G T u v) : T ≤ G.degree u := h.2.1

/-- This is a genuine orientation of every parked edge, not merely an edge cover. -/
theorem parked_adj_iff_arc (u v : V) :
    (parkedGraph G T).Adj u v ↔ arc G T u v ∨ arc G T v u := by
  constructor
  · rintro ⟨huv, hh⟩
    by_cases hu : T ≤ G.degree u
    · by_cases hv : T ≤ G.degree v
      · have hne : Fintype.equivFin V u ≠ Fintype.equivFin V v :=
          (Fintype.equivFin V).injective.ne huv.ne
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨huv, hu, Or.inr h⟩
        · exact Or.inr ⟨huv.symm, hv, Or.inr h⟩
      · exact Or.inl ⟨huv, hu, Or.inl (by omega)⟩
    · exact Or.inr ⟨huv.symm, hh.resolve_left hu, Or.inl (by omega)⟩
  · rintro (h | h)
    · exact ⟨h.1, Or.inl h.2.1⟩
    · exact ⟨h.1.symm, Or.inr h.2.1⟩

lemma arc_asymm {u v : V} (h : arc G T u v) : ¬ arc G T v u := by
  intro h'
  have hu := h.2.1
  have hv := h'.2.1
  have hlt : Fintype.equivFin V u < Fintype.equivFin V v := h.2.2.resolve_left (by omega)
  have hgt : Fintype.equivFin V v < Fintype.equivFin V u := h'.2.2.resolve_left (by omega)
  exact lt_asymm hlt hgt

/-- Actual outgoing neighbors in the high-endpoint orientation. -/
noncomputable def outNeighbors (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (arc G T u)

@[simp] lemma mem_outNeighbors {u v : V} : v ∈ outNeighbors G T u ↔ arc G T u v := by
  classical
  simp [outNeighbors]

/-- Exact adjacency and asymmetry as a finset-only orientation API. -/
theorem orientation_neighborSets (u v : V) :
    ((parkedGraph G T).Adj u v ↔ v ∈ outNeighbors G T u ∨ u ∈ outNeighbors G T v) ∧
      (v ∈ outNeighbors G T u → u ∉ outNeighbors G T v) := by
  simp only [mem_outNeighbors]
  exact ⟨parked_adj_iff_arc G T u v, arc_asymm G T⟩

/-- The full original high-degree packet dominates the actual parked outdegree. -/
theorem card_outNeighbors_le_packet (v : V) :
    (outNeighbors G T v).card ≤ if T ≤ G.degree v then G.degree v else 0 := by
  classical
  by_cases hv : T ≤ G.degree v
  · rw [if_pos hv]
    apply Finset.card_le_card
    intro w hw
    exact (G.mem_neighborFinset v w).mpr (arc_adj G T ((mem_outNeighbors G T).mp hw))
  · rw [if_neg hv]
    have hz : outNeighbors G T v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hv (arc_high G T ((mem_outNeighbors G T).mp hw))
    simp [hz]

/-- Full high-degree packets cost at most twice the actual original edge count. -/
theorem packet_mass_le :
    (∑ v, if T ≤ G.degree v then G.degree v else 0) ≤ 2 * G.edgeFinset.card := by
  calc
    _ ≤ ∑ v, G.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      split_ifs <;> omega
    _ = _ := G.sum_degrees_eq_twice_card_edges

end Single

section Batch

variable {J V : Type*} [Fintype V]

open Classical in
/-- The actual parked outdegrees of a whole graph family inherit one quartic profile bound. -/
theorem dominated_batch_profile (js : Finset J) (H : J → SimpleGraph V)
    (index a : J → ℕ) (d : V → ℕ)
    (hmass : ∀ j ∈ js, 2 * (H j).edgeFinset.card ≤
      a j * DegreeGapProfile.degreeScale (index j))
    (hd : ∀ v, d v ≤ ∑ j ∈ js,
      (outNeighbors (H j) (DegreeGapProfile.degreeScale (index j) ^ 2) v).card) :
    (∑ v, (Nat.size (d v) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) := by
  classical
  let b : J → V → ℕ := fun j v =>
    if DegreeGapProfile.degreeScale (index j) ^ 2 ≤ (H j).degree v then
      (H j).degree v else 0
  apply OwnedSpokeProfile4.dominated_scale_packet_profile js Finset.univ index a b d
  · intro j hj v hv
    dsimp [b]
    split_ifs with h
    · exact Or.inr h
    · exact Or.inl rfl
  · intro j hj
    exact (packet_mass_le (H j) (DegreeGapProfile.degreeScale (index j) ^ 2)).trans
      (hmass j hj)
  · intro v hv
    apply (hd v).trans
    apply Finset.sum_le_sum
    intro j hj
    exact card_outNeighbors_le_packet (H j) (DegreeGapProfile.degreeScale (index j) ^ 2) v

open Classical in
/-- The actual union graph of all parked edge families. -/
noncomputable def batchGraph (js : Finset J) (H : J → SimpleGraph V) (T : J → ℕ) :
    SimpleGraph V := js.sup (fun j => parkedGraph (H j) (T j))

open Classical in
/-- Actual union of outgoing-neighbor sets; one original neighbor is counted only once. -/
noncomputable def batchNeighbors (js : Finset J) (H : J → SimpleGraph V) (T : J → ℕ)
    (v : V) : Finset V := js.biUnion (fun j => outNeighbors (H j) (T j) v)

open Classical in
lemma mem_batchNeighbors (js : Finset J) (H : J → SimpleGraph V) (T : J → ℕ)
    (u v : V) :
    v ∈ batchNeighbors js H T u ↔ ∃ j ∈ js, arc (H j) (T j) u v := by
  classical
  simp [batchNeighbors, mem_outNeighbors]

open Classical in
/-- Union adjacency is exactly covered by the two outgoing-neighbor directions. -/
theorem batch_adj_iff (js : Finset J) (H : J → SimpleGraph V) (T : J → ℕ) (u v : V) :
    (batchGraph js H T).Adj u v ↔
      v ∈ batchNeighbors js H T u ∨ u ∈ batchNeighbors js H T v := by
  classical
  simp only [batchGraph, Finset.sup_eq_iSup, SimpleGraph.iSup_adj, exists_prop,
    parked_adj_iff_arc, mem_batchNeighbors]
  aesop

open Classical in
/-- Edge-disjoint original families ensure the union has no oppositely directed edge. -/
theorem batch_asymm (js : Finset J) (H : J → SimpleGraph V) (T : J → ℕ)
    (hdisj : Set.PairwiseDisjoint (js : Set J) (fun j => (H j).edgeSet))
    {u v : V} (h : v ∈ batchNeighbors js H T u) :
    u ∉ batchNeighbors js H T v := by
  classical
  intro h'
  obtain ⟨j, hj, hjv⟩ := (mem_batchNeighbors js H T u v).mp h
  obtain ⟨k, hk, hku⟩ := (mem_batchNeighbors js H T v u).mp h'
  by_cases he : j = k
  · subst k
    exact arc_asymm (H j) (T j) hjv hku
  · have he1 : s(u, v) ∈ (H j).edgeSet :=
      (H j).mem_edgeSet.mpr (arc_adj (H j) (T j) hjv)
    have he2 : s(u, v) ∈ (H k).edgeSet :=
      (H k).mem_edgeSet.mpr (arc_adj (H k) (T k) hku).symm
    exact Set.disjoint_left.mp (hdisj hj hk he) he1 he2

open Classical in
lemma card_batchNeighbors_le (js : Finset J) (H : J → SimpleGraph V) (T : J → ℕ)
    (v : V) :
    (batchNeighbors js H T v).card ≤ ∑ j ∈ js, (outNeighbors (H j) (T j) v).card := by
  classical
  exact Finset.card_biUnion_le

open Classical in
/-- One linear quartic profile for the actual oriented union of all high-degree parked graphs. -/
theorem batch_profile_le (js : Finset J) (H : J → SimpleGraph V) (index a : J → ℕ)
    (hmass : ∀ j ∈ js, 2 * (H j).edgeFinset.card ≤
      a j * DegreeGapProfile.degreeScale (index j)) :
    (∑ v, (Nat.size ((batchNeighbors js H
      (fun j => DegreeGapProfile.degreeScale (index j) ^ 2) v).card) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) := by
  classical
  exact dominated_batch_profile js H index a
    (fun v => (batchNeighbors js H (fun j => DegreeGapProfile.degreeScale (index j) ^ 2) v).card)
    hmass (fun v => card_batchNeighbors_le js H _ v)

end Batch

/-- The comparable target in the global candidate is the existing scale shifted by eight. -/
lemma degreeScale_shift_eight (j : ℕ) :
    DegreeGapProfile.degreeScale (j + 8) = 2 ^ (2 ^ (j + 10)) := by
  unfold DegreeGapProfile.degreeScale
  congr 1
  simp only [DegreeGapProfile.scaleIndex, pow_add]
  norm_num
  ring

end HighDegreeParking
