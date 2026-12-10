import Mathlib

/-! Directed incidence counts for the almost-regularization argument.  Counting
ordered edges makes deletion of both endpoints and the partition estimate uniform. -/
namespace PP.PA
open SimpleGraph Finset
noncomputable section
open Classical

variable {V : Type} (G : SimpleGraph V)

/-- Number of neighbours of `v` in `s`, in ambient coordinates. -/
def row (s : Finset V) (v : V) : ℕ := (s.filter (G.Adj v)).card

/-- Number of ordered edges directed from `s` to `t`. -/
def arcs (s t : Finset V) : ℕ := (G.interedges s t).card

theorem arcs_rows (s t : Finset V) : arcs G s t = ∑ v ∈ s, row G t v := by
  simp only [arcs, interedges_def, card_filter, sum_product, row]

theorem arcs_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    arcs G s t ≤ arcs G s' t' := card_le_card (G.interedges_mono hs ht)

theorem arcs_le (s t : Finset V) : arcs G s t ≤ s.card * t.card := G.card_interedges_le_mul ..

theorem row_mono {s t : Finset V} (h : s ⊆ t) (v : V) : row G s v ≤ row G t v :=
  card_le_card (filter_subset_filter _ h)

theorem arcs_comm (s t : Finset V) : arcs G s t = arcs G t s := by
  have := G.symm
  exact Rel.card_interedges_comm s t

/-- Deleting all vertices of `x` costs at most twice their directed incidence count. -/
theorem arcs_delete_le (s x : Finset V) :
    arcs G s s ≤ 2 * arcs G x s + arcs G (s \ x) (s \ x) := by
  have h : G.interedges s s ⊆
      (G.interedges x s ∪ G.interedges s x) ∪ G.interedges (s \ x) (s \ x) := by
    intro p hp
    obtain ⟨ha,hb,hab⟩ := G.mem_interedges_iff.mp hp
    by_cases hx : p.1 ∈ x
    · exact mem_union_left _ (mem_union_left _ (G.mem_interedges_iff.mpr ⟨hx,hb,hab⟩))
    by_cases hy : p.2 ∈ x
    · exact mem_union_left _ (mem_union_right _ (G.mem_interedges_iff.mpr ⟨ha,hy,hab⟩))
    exact mem_union_right _ (G.mem_interedges_iff.mpr ⟨mem_sdiff.mpr ⟨ha,hx⟩,mem_sdiff.mpr ⟨hb,hy⟩,hab⟩)
  calc arcs G s s ≤ _ := (card_le_card h).trans (card_union_le ..)
       _ ≤ (arcs G x s + arcs G s x) + arcs G (s \ x) (s \ x) := Nat.add_le_add_right (card_union_le ..) _
       _ = _ := by rw [arcs_comm G s x, two_mul]

theorem arcs_univ [Fintype V] : arcs G univ univ = 2 * G.edgeFinset.card := by
  rw [arcs_rows, ← G.sum_degrees_eq_twice_card_edges]
  simp [row, SimpleGraph.degree, neighborFinset_eq_filter]

theorem degree_on (s : Finset V) (v : s) :
    (G.induce (s : Set V)).degree v = row G s v := by
  unfold SimpleGraph.degree row
  apply card_bij (fun w _ => w.val)
  · intro w hw; exact mem_filter.mpr ⟨w.prop, ((G.induce (s : Set V)).mem_neighborFinset v w).mp hw⟩
  · intro u _ w _ h; exact Subtype.ext h
  · intro w hw
    obtain ⟨hw,hadj⟩ := mem_filter.mp hw
    exact ⟨⟨w,hw⟩,((G.induce (s : Set V)).mem_neighborFinset v _).mpr hadj,rfl⟩

theorem arcs_induce (s : Finset V) : arcs G s s = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  rw [arcs_rows, ← (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges]
  simp_rw [degree_on]
  exact (sum_attach ..).symm

end
end PP.PA
