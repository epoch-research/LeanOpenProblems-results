import Submission.Construction.Definitions
import Submission.Construction.PathCount

/-!
# Preservation of division-free rooted balance

The proof decomposes incident edges into disjoint path segments and spokes, uses the
finite-path incidence inequality on each old edge, then applies old rooted balance.
No acyclicity assumption or rational division is used.
-/

open SimpleGraph
open scoped BigOperators


namespace Erdos571Proof

open Classical

variable {V A : Type*} {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {k : ℕ}

/-- Old vertices selected by a set of construction vertices. -/
noncomputable def selectedOld [Fintype V] (s : Finset (AnchoredVertex G c k A)) : Finset V :=
  Finset.univ.filter fun v => oldVertex v ∈ s

/-- The selected private interior positions on one old edge. -/
noncomputable def selectedInner (s : Finset (AnchoredVertex G c k A)) (e : OrientedEdge G c) :
    Finset (Fin k) := Finset.univ.filter fun j => innerVertex e j ∈ s

/-- The path-segment labels incident with the selected construction vertices. -/
noncomputable def selectedPathEdges (s : Finset (AnchoredVertex G c k A))
    (e : OrientedEdge G c) : Finset (Fin (k + 1)) :=
  pathIncidentSegments k (fun i => pathVertex e i ∈ s)

@[simp] theorem mem_selectedOld [Fintype V] (s : Finset (AnchoredVertex G c k A)) (v : V) :
    v ∈ selectedOld s ↔ oldVertex v ∈ s := by simp [selectedOld]

/-- Vertex counting decomposes into old vertices and private edge interiors when no anchor
is selected. -/
theorem selected_vertexCount [Fintype V] [Fintype A]
    (s : Finset (AnchoredVertex G c k A)) (hA : ∀ a : A, anchorVertex a ∉ s) :
    s.card = (selectedOld s).card + ∑ e : OrientedEdge G c, (selectedInner s e).card := by
  conv_lhs => rw [Finset.card_eq_sum_ite (Finset.subset_univ s)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hA, if_false, Finset.sum_const_zero, Nat.add_zero]
  simp only [selectedOld, selectedInner, Finset.card_filter]

/-- The old ordinary incident-edge count is a sum over the uniquely oriented old edges. -/
theorem oriented_incidentCount [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (s : Finset V) :
    (incidentEdges G s).card = ∑ e : OrientedEdge G c,
      if e.1.1 ∈ s ∨ e.1.2 ∈ s then 1 else 0 := by
  have hne : ∀ e : OrientedEdge G c, e.1.1 ≠ e.1.2 := fun e => e.2.1.ne
  have hG : presentedGraph (fun e : OrientedEdge G c => e.1.1) (fun e => e.1.2) = G := by
    apply SimpleGraph.edgeSet_injective
    rw [presentedGraph_edgeSet _ _ hne, orientedEdge_range]
  calc
    (incidentEdges G s).card =
        (incidentEdges (presentedGraph (fun e : OrientedEdge G c => e.1.1)
          (fun e => e.1.2)) s).card := by rw [hG]
    _ = _ := by
      rw [presentedGraph_incidentCount _ _ hne orientedEdge_injective, Finset.card_filter]

/-- The weighted local incidence inequality on each old edge. -/
theorem selected_local_incidence [Fintype V] (a b : ℕ)
    (s : Finset (AnchoredVertex G c k A)) (e : OrientedEdge G c) :
    (a + k * b) * (selectedPathEdges s e).card ≥
      (a + (k + 1) * b) * (selectedInner s e).card +
        a * (if e.1.1 ∈ selectedOld s ∨ e.1.2 ∈ selectedOld s then 1 else 0) := by
  simpa [selectedPathEdges, selectedInner, pathSelectedInternal] using
    path_weighted_incidence a b k (fun i => pathVertex (A := A) e i ∈ s)

/-- A selection disjoint from the construction roots contains no anchors. -/
theorem disjoint_anchoredRoots_no_anchor [Fintype A]
    (R : Finset V) (s : Finset (AnchoredVertex G c k A))
    (hs : Disjoint s (anchoredRoots G c k R)) (a : A) : anchorVertex a ∉ s := by
  intro h
  exact Finset.disjoint_left.mp hs h (anchorVertex_mem_anchoredRoots R a)

/-- The selected old vertices avoid the old roots. -/
theorem selectedOld_disjoint [Fintype V] [Fintype A]
    (R : Finset V) (s : Finset (AnchoredVertex G c k A))
    (hs : Disjoint s (anchoredRoots G c k R)) : Disjoint (selectedOld s) R := by
  apply Finset.disjoint_left.mpr
  intro v hv hr
  exact Finset.disjoint_left.mp hs ((mem_selectedOld s v).mp hv)
    ((oldVertex_mem_anchoredRoots R v).mpr hr)

/-- In `Am`, the incident spokes are counted exactly by the selected old vertices. -/
theorem Am_spoke_count [Fintype V] (R : Finset V)
    (s : Finset (AnchoredVertex G c k (ActiveAnchor c R)))
    (hs : Disjoint s (anchoredRoots G c k R)) :
    (∑ v : {v // v ∈ oldNonroots R}, if oldVertex v.val ∈ s then 1 else 0) =
      (selectedOld s).card := by
  rw [Finset.sum_coe_sort (oldNonroots R)
    (fun v : V => if oldVertex v ∈ s then (1 : ℕ) else 0)]
  have hfilter : (oldNonroots R).filter (fun v => oldVertex v ∈ s) = selectedOld s := by
    ext v
    simp only [Finset.mem_filter, mem_oldNonroots, mem_selectedOld]
    constructor
    · exact And.right
    · intro hv
      refine ⟨?_, hv⟩
      intro hr
      exact Finset.disjoint_left.mp hs hv ((oldVertex_mem_anchoredRoots R v).mpr hr)
  rw [← hfilter, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs <;> rfl

/-- Exact decomposition of ordinary incident edges into old-vertex spokes and disjoint
private path-segment labels. -/
theorem Am_incidentCount [Fintype V] (R : Finset V)
    (s : Finset (AnchoredVertex G c k (ActiveAnchor c R)))
    (hs : Disjoint s (anchoredRoots G c k R)) :
    (incidentEdges (anchoredGraph G c k (oldNonroots R) (nonrootAnchor c R)) s).card =
      (selectedOld s).card + ∑ e : OrientedEdge G c, (selectedPathEdges s e).card := by
  rw [anchoredGraph, presentedGraph_incidentCount _ _
    (anchored_endpoints_ne (oldNonroots R) (nonrootAnchor c R))
    (anchored_edge_injective (oldNonroots R) (nonrootAnchor c R)), Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hA := disjoint_anchoredRoots_no_anchor R s hs
  simp only [anchoredLeft, anchoredRight, hA, or_false]
  rw [Am_spoke_count R s hs]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [selectedPathEdges, pathIncidentSegments, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h <;> simp_all

/-- Rooted balance is preserved by the two-anchor construction. In fact no positivity,
`b ≥ a`, or root-independence assumption is needed for this combinatorial assertion;
those assumptions are only needed by the extremal-number recursion. -/
theorem Am_rootBalanced [Fintype V] {R : Finset V}
    (hbal : RootBalanced G R) (m : ℕ) : RootBalanced (Am G c R m) (AmRoots G c R m) := by
  intro s hs
  have hedge : (Am G c R m).edgeSet.ncard =
      (Fintype.card V - R.card) + ((m - 1) + 1) * G.edgeSet.ncard := by
    rw [Am, anchoredGraph_edgeCount, card_oldNonroots, Nat.add_comm]
  have hs' : Disjoint s (anchoredRoots G c (m - 1) R) := hs
  have hA := disjoint_anchoredRoots_no_anchor R s hs'
  have hU := hbal (selectedOld s) (selectedOld_disjoint R s hs')
  rw [oriented_incidentCount G c] at hU
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun e (_ : e ∈ Finset.univ) => selected_local_incidence
      (Fintype.card V - R.card) G.edgeSet.ncard s e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Am_nonrootCount, hedge, selected_vertexCount s hA]
  change ((Fintype.card V - R.card) + (m - 1) * G.edgeSet.ncard) *
      (incidentEdges (anchoredGraph G c (m - 1) (oldNonroots R) (nonrootAnchor c R)) s).card ≥ _
  rw [Am_incidentCount R s hs']
  nlinarith

end Erdos571Proof
