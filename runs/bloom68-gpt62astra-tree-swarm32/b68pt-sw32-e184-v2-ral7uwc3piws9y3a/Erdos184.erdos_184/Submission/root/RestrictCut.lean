import FormalConjecturesUtil
 
/-! # Finite supports and peeling an internal graph together with its cut. -/

set_option linter.unusedSectionVars false

namespace Erdos184.Cut

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices that carry at least one edge. -/
noncomputable def active (G : SimpleGraph V) : Finset V := G.support.toFinset

@[simp] theorem mem_active {G : SimpleGraph V} {v : V} : v ∈ active G ↔ ∃ u, G.Adj v u := by
  simp only [active, Set.mem_toFinset, mem_support]

theorem active_mono {G H : SimpleGraph V} (h : G ≤ H) : active G ⊆ active H := by
  intro v hv
  obtain ⟨u, h'⟩ := mem_active.mp hv
  exact mem_active.mpr ⟨u, h h'⟩

/-- The graph of edges of `G` with both ends in `K`, retaining the ambient vertex type. -/
def inside (G : SimpleGraph V) (K : Finset V) : SimpleGraph V := G.between ↑K ↑K

/-- The graph of edges of `G` joining `K` to `P \\ K`. -/
def cross (G : SimpleGraph V) (K P : Finset V) : SimpleGraph V := G.between ↑K ↑(P \ K)

/-- Delete both the internal edges and the indicated cut. -/
def peeled (G : SimpleGraph V) (K P : Finset V) : SimpleGraph V :=
  G \ (inside G K ⊔ cross G K P)

@[simp] theorem inside_adj {G : SimpleGraph V} {K : Finset V} {u v : V} :
    (inside G K).Adj u v ↔ G.Adj u v ∧ u ∈ K ∧ v ∈ K := by simp [inside, between_adj]

@[simp] theorem cross_adj {G : SimpleGraph V} {K P : Finset V} {u v : V} :
    (cross G K P).Adj u v ↔ G.Adj u v ∧ (u ∈ K ∧ v ∈ P \ K ∨ u ∈ P \ K ∧ v ∈ K) := Iff.rfl

theorem inside_le (G : SimpleGraph V) (K : Finset V) : inside G K ≤ G := between_le

theorem cross_le (G : SimpleGraph V) (K P : Finset V) : cross G K P ≤ G := between_le

theorem peeled_le (G : SimpleGraph V) (K P : Finset V) : peeled G K P ≤ G := sdiff_le

theorem active_inside_subset (G : SimpleGraph V) (K : Finset V) : active (inside G K) ⊆ K := by
  intro x hx
  obtain ⟨_, hz⟩ := mem_active.mp hx
  exact (inside_adj.mp hz).2.1

theorem active_cross_subset (G : SimpleGraph V) {K P : Finset V} (hKP : K ⊆ P) :
    active (cross G K P) ⊆ P := by
  intro x hx
  obtain ⟨_, hz⟩ := mem_active.mp hx
  rcases (cross_adj.mp hz).2 with h | h
  · exact hKP h.1
  · exact (Finset.mem_sdiff.mp h.1).1

theorem cross_bipartiteWith (G : SimpleGraph V) (K P : Finset V) :
    (cross G K P).IsBipartiteWith ↑K ↑(P \ K) := by
  apply between_isBipartiteWith
  exact Set.disjoint_left.mpr fun x hx hx' ↦ (Finset.mem_sdiff.mp hx').2 hx

theorem disjoint_inside_cross (G : SimpleGraph V) (K P : Finset V) :
    Disjoint (inside G K) (cross G K P) := by
  rw [disjoint_iff_inf_le]
  intro u v huv
  rcases huv with ⟨h, h'⟩
  obtain ⟨_, hu, hv⟩ := inside_adj.mp h
  rcases (cross_adj.mp h').2 with h | h
  · exact (Finset.mem_sdiff.mp h.2).2 hv
  · exact (Finset.mem_sdiff.mp h.1).2 hu

theorem disjoint_peeled (G : SimpleGraph V) (K P : Finset V) :
    Disjoint (inside G K ⊔ cross G K P) (peeled G K P) := by
  exact disjoint_sdiff_self_right

theorem sup_peeled (G : SimpleGraph V) (K P : Finset V) :
    inside G K ⊔ cross G K P ⊔ peeled G K P = G := by
  rw [sup_comm, peeled, sdiff_sup_cancel (sup_le (inside_le G K) (cross_le G K P))]

theorem active_peeled_subset {G : SimpleGraph V} {K P S : Finset V} (hSK : S ⊆ K)
    (hN : ∀ x ∈ S, G.neighborFinset x ⊆ P) :
    active (peeled G K P) ⊆ active G \ S := by
  intro u hu
  refine Finset.mem_sdiff.mpr ⟨active_mono (peeled_le G K P) hu, fun huS ↦ ?_⟩
  obtain ⟨v, hv⟩ := mem_active.mp hu
  obtain ⟨h, hh⟩ := (SimpleGraph.sdiff_adj ..).mp hv
  have huK := hSK huS
  have hvP : v ∈ P := hN u huS ((G.mem_neighborFinset u v).mpr h)
  apply hh
  by_cases hvK : v ∈ K
  · exact Or.inl (inside_adj.mpr ⟨h, huK, hvK⟩)
  · exact Or.inr (cross_adj.mpr ⟨h, Or.inl ⟨huK, Finset.mem_sdiff.mpr ⟨hvP, hvK⟩⟩⟩)

theorem card_active_peeled_add {G : SimpleGraph V} {K P S : Finset V} (hSK : S ⊆ K)
    (hN : ∀ x ∈ S, G.neighborFinset x ⊆ P) (hS : S ⊆ active G) :
    (active (peeled G K P)).card + S.card ≤ (active G).card := by
  have hcard := Finset.card_le_card (active_peeled_subset hSK hN)
  rw [Finset.card_sdiff_of_subset hS] at hcard
  have hS' := Finset.card_le_card hS
  omega

/-- The two graph pieces can be paid separately from the surviving graph. -/
theorem cost_peel (cost : SimpleGraph V → ℝ)
    (hadd : ∀ A B, Disjoint A B → cost (A ⊔ B) ≤ cost A + cost B)
    (G : SimpleGraph V) (K P : Finset V) :
    cost G ≤ cost (inside G K) + cost (cross G K P) + cost (peeled G K P) := by
  have h1 := hadd _ _ (disjoint_inside_cross G K P)
  have h2 := hadd _ _ (disjoint_peeled G K P)
  rw [sup_peeled] at h2
  linarith

end Erdos184.Cut
