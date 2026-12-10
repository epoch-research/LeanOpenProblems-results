import Submission.OwnedSpokeProfile4

/-!
# Union and restriction of finite-neighbor orientations

Edge-disjoint graph families can be oriented separately, united as actual graphs,
and restricted to any final residual.  Their actual outgoing-neighbor quartic
profiles are charged only once.  This is graph and arithmetic infrastructure; no
cycle-decomposition theorem is assumed or asserted.
-/

namespace OrientationUnionProfile

open scoped BigOperators

/-- A finset-neighbor presentation of an orientation, with exact adjacency and asymmetry. -/
def IsOrientation {V : Type*} (G : SimpleGraph V) (N : V → Finset V) : Prop :=
  (∀ u v, G.Adj u v ↔ v ∈ N u ∨ u ∈ N v) ∧
    ∀ u v, v ∈ N u → u ∉ N v

namespace IsOrientation

variable {V : Type*} {G : SimpleGraph V} {N : V → Finset V}

lemma adj_of_mem (h : IsOrientation G N) {u v : V} (hv : v ∈ N u) : G.Adj u v :=
  (h.1 u v).mpr (Or.inl hv)

lemma not_mem_self (h : IsOrientation G N) (v : V) : v ∉ N v :=
  fun hv => G.irrefl (h.adj_of_mem hv)

open Classical in
lemma card_le_degree [Fintype V] (h : IsOrientation G N) (v : V) :
    (N v).card ≤ G.degree v := by
  classical
  apply Finset.card_le_card
  intro w hw
  exact (G.mem_neighborFinset v w).mpr (h.adj_of_mem hw)

end IsOrientation

/-- The actual union of finite outgoing-neighbor sets. -/
noncomputable def unionNeighbors {J V : Type*} (js : Finset J) (N : J → V → Finset V)
    (v : V) : Finset V := by
  classical
  exact js.biUnion (fun j => N j v)

lemma mem_unionNeighbors {J V : Type*} (js : Finset J) (N : J → V → Finset V)
    (u v : V) : v ∈ unionNeighbors js N u ↔ ∃ j ∈ js, v ∈ N j u := by
  classical
  simp [unionNeighbors]

/-- Taking the union of compatible edge-disjoint orientations gives a genuine orientation. -/
theorem union_orientation {J V : Type*} (js : Finset J) (H : J → SimpleGraph V)
    (N : J → V → Finset V)
    (ho : ∀ j ∈ js, IsOrientation (H j) (N j))
    (hd : Set.PairwiseDisjoint (js : Set J) (fun j => (H j).edgeSet)) :
    IsOrientation (js.sup H) (unionNeighbors js N) := by
  classical
  constructor
  · intro u v
    simp only [Finset.sup_eq_iSup, SimpleGraph.iSup_adj, exists_prop,
      mem_unionNeighbors]
    constructor
    · rintro ⟨j, hj, huv⟩
      rcases (ho j hj).1 u v |>.mp huv with h | h
      · exact Or.inl ⟨j, hj, h⟩
      · exact Or.inr ⟨j, hj, h⟩
    · rintro (⟨j, hj, hv⟩ | ⟨j, hj, hu⟩)
      · exact ⟨j, hj, (ho j hj).1 u v |>.mpr (Or.inl hv)⟩
      · exact ⟨j, hj, (ho j hj).1 u v |>.mpr (Or.inr hu)⟩
  · intro u v huv hvu
    obtain ⟨j, hj, hjuv⟩ := (mem_unionNeighbors js N u v).mp huv
    obtain ⟨k, hk, hkv⟩ := (mem_unionNeighbors js N v u).mp hvu
    by_cases hjk : j = k
    · subst k
      exact (ho j hj).2 u v hjuv hkv
    · have he1 : s(u, v) ∈ (H j).edgeSet := (H j).mem_edgeSet.mpr
        ((ho j hj).adj_of_mem hjuv)
      have he2 : s(u, v) ∈ (H k).edgeSet := (H k).mem_edgeSet.mpr
        ((ho k hk).adj_of_mem hkv).symm
      exact Set.disjoint_left.mp (hd hj hk hjk) he1 he2

/-- Restrict the outgoing neighbors to actual edges of a graph. -/
noncomputable def restrictNeighbors {V : Type*} [Fintype V] (R : SimpleGraph V)
    (N : V → Finset V) (v : V) : Finset V := by
  classical
  exact N v ∩ R.neighborFinset v

lemma mem_restrictNeighbors {V : Type*} [Fintype V] (R : SimpleGraph V)
    (N : V → Finset V) (u v : V) :
    v ∈ restrictNeighbors R N u ↔ v ∈ N u ∧ R.Adj u v := by
  classical
  simp [restrictNeighbors]

/-- A subgraph inherits its actual orientation by restricting the original outgoing sets. -/
theorem restrict_orientation {V : Type*} [Fintype V] {G R : SimpleGraph V}
    {N : V → Finset V} (h : IsOrientation G N) (hR : R ≤ G) :
    IsOrientation R (restrictNeighbors R N) := by
  classical
  constructor
  · intro u v
    simp only [mem_restrictNeighbors]
    constructor
    · intro huv
      rcases (h.1 u v).mp (hR huv) with hv | hu
      · exact Or.inl ⟨hv, huv⟩
      · exact Or.inr ⟨hu, huv.symm⟩
    · rintro (⟨_, huv⟩ | ⟨_, hvu⟩)
      · exact huv
      · exact hvu.symm
  · intro u v huv hvu
    exact h.2 u v ((mem_restrictNeighbors R N u v).mp huv).1
      ((mem_restrictNeighbors R N v u).mp hvu).1

lemma card_unionNeighbors_le {J V : Type*} (js : Finset J) (N : J → V → Finset V)
    (v : V) : (unionNeighbors js N v).card ≤ ∑ j ∈ js, (N j v).card := by
  classical
  exact Finset.card_biUnion_le

lemma card_restrictNeighbors_le {V : Type*} [Fintype V] (R : SimpleGraph V)
    (N : V → Finset V) (v : V) : (restrictNeighbors R N v).card ≤ (N v).card := by
  classical
  exact Finset.card_le_card Finset.inter_subset_left

/-- Restriction decreases the actual quartic outgoing-neighbor profile. -/
theorem restrict_profile_le {V : Type*} [Fintype V] (R : SimpleGraph V)
    (N : V → Finset V) :
    (∑ v, (Nat.size ((restrictNeighbors R N v).card) : ℝ) ^ 4) ≤
      ∑ v, (Nat.size ((N v).card) : ℝ) ^ 4 := by
  exact OwnedSpokeProfile4.profile_mono Finset.univ _ _
    (fun v _ => card_restrictNeighbors_le R N v)

/-- Arbitrarily many actual neighbor-set unions have one quartic profile charge. -/
theorem union_profile_le {J V : Type*} [Fintype V]
    (js : Finset J) (N : J → V → Finset V) :
    (∑ v, (Nat.size ((unionNeighbors js N v).card) : ℝ) ^ 4) ≤
      64 * ∑ j ∈ js, ∑ v, (Nat.size ((N j v).card) : ℝ) ^ 4 := by
  exact OwnedSpokeProfile4.dominated_union_profile js Finset.univ
    (fun j v => (N j v).card) (fun v => (unionNeighbors js N v).card)
    (fun v _ => card_unionNeighbors_le js N v)

/-- Actual residual restriction followed by one union charge, with no per-family vertex payment. -/
theorem restrict_union_profile_le {J V : Type*} [Fintype V]
    (js : Finset J) (R : SimpleGraph V) (N : J → V → Finset V) :
    (∑ v, (Nat.size ((restrictNeighbors R (unionNeighbors js N) v).card) : ℝ) ^ 4) ≤
      64 * ∑ j ∈ js, ∑ v, (Nat.size ((N j v).card) : ℝ) ^ 4 :=
  (restrict_profile_le R (unionNeighbors js N)).trans (union_profile_le js N)

/-- A final actual subgraph of an edge-disjoint union has a genuine cheaply profiled orientation. -/
theorem exists_remainder_orientation {J V : Type*} [Fintype V]
    (js : Finset J) (H : J → SimpleGraph V) (N : J → V → Finset V)
    (R : SimpleGraph V) (c : J → ℝ)
    (ho : ∀ j ∈ js, IsOrientation (H j) (N j))
    (hd : Set.PairwiseDisjoint (js : Set J) (fun j => (H j).edgeSet))
    (hR : R ≤ js.sup H)
    (hc : ∀ j ∈ js, (∑ v, (Nat.size ((N j v).card) : ℝ) ^ 4) ≤ c j) :
    ∃ N' : V → Finset V, IsOrientation R N' ∧
      (∑ v, (Nat.size ((N' v).card) : ℝ) ^ 4) ≤ 64 * ∑ j ∈ js, c j := by
  refine ⟨restrictNeighbors R (unionNeighbors js N),
    restrict_orientation (union_orientation js H N ho hd) hR, ?_⟩
  exact (restrict_union_profile_le js R N).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc) (by norm_num))

end OrientationUnionProfile
