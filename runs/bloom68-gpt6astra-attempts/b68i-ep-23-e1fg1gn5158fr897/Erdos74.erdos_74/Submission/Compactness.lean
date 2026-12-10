import Submission.Budget

/-! Finite-color compactness and interfaces from finite subgraphs to spanning
edge-deletion budgets. The ambient vertex type need not be finite. -/
namespace Erdos74Proof

universe u
variable {V : Type u}

/-- Finite spanning restrictions suffice to establish finite colorability. -/
theorem colorable_of_finite_restrictions (G : SimpleGraph V) (n : ℕ) (_hn : 0 < n)
    (h : ∀ S : Finset V, (restrict G (S : Set V)).Colorable n) : G.Colorable n := by
  classical
  let c (S : Finset V) : (restrict G (S : Set V)).Coloring (Fin n) := (h S).some
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (fun S x => c S x)
  refine ⟨SimpleGraph.Coloring.mk χ ?_⟩
  intro x y hxy
  obtain ⟨T, hT, hχT⟩ := hχ {x, y}
  rw [hχT x (by simp), hχT y (by simp)]
  exact (c T).valid ⟨hxy, hT (by simp), hT (by simp)⟩

/-- A finite spanning restriction has a finite edge-deletion budget, even when
its ambient vertex type is infinite. -/
theorem exists_edgeBudget_restrict (G : SimpleGraph V) (S : Finset V) :
    ∃ k, EdgeBudget (restrict G (S : Set V)) k := by
  classical
  let D : Finset (Sym2 V) := (S.product S).image (fun p => s(p.1, p.2))
  refine ⟨D.card, D, le_rfl, ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩⟩
  intro x y hxy
  obtain ⟨hxy, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hxy
  exact (hnot (Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_product.mpr ⟨hxy.2.1, hxy.2.2⟩, rfl⟩)).elim

/-- Extend a subgraph coloring by one fixed color on the isolated outside vertices. -/
theorem colorable_spanningCoe_of_coe (G : SimpleGraph V) (A : G.Subgraph)
    (n : ℕ) (hn : 0 < n) (h : A.coe.Colorable n) : A.spanningCoe.Colorable n := by
  classical
  obtain ⟨c⟩ := h
  let c' : V → Fin n := fun x => if hx : x ∈ A.verts then c ⟨x, hx⟩ else ⟨0, hn⟩
  refine ⟨SimpleGraph.Coloring.mk c' ?_⟩
  intro x y hxy
  have hx : x ∈ A.verts := A.edge_vert hxy
  have hy : y ∈ A.verts := A.edge_vert hxy.symm
  simpa only [c', dif_pos hx, dif_pos hy] using
    c.valid (show A.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

/-- A deletion set in a finite-vertex subgraph gives a spanning edge budget of
its natural cardinality. This interface is independent of any extremal-cost definition. -/
theorem edgeBudget_spanningCoe_of_deleteEdges_isBipartite (G : SimpleGraph V)
    (A : G.Subgraph) (hA : A.verts.Finite) (E : Set (Sym2 V))
    (hE : E ⊆ A.edgeSet) (hb : (A.deleteEdges E).coe.IsBipartite) :
    EdgeBudget A.spanningCoe E.ncard := by
  classical
  let : Fintype A.verts := hA.fintype
  have hEfin : E.Finite := by
    apply Set.Finite.subset ?_ hE
    rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe A]
    exact (Set.toFinite _).image _
  refine ⟨hEfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEfin]
  · rw [hEfin.coe_toFinset, SimpleGraph.Subgraph.deleteEdges_spanningCoe_eq]
    exact colorable_spanningCoe_of_coe G (A.deleteEdges E) 2 (by decide) hb

/-- The spanning coercion of an induced top subgraph is the spanning restriction. -/
theorem spanningCoe_induce_top_eq_restrict (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S).spanningCoe = restrict G S := by
  ext x y
  change (x ∈ S ∧ y ∈ S ∧ G.Adj x y) ↔ (G.Adj x y ∧ x ∈ S ∧ y ∈ S)
  tauto

/-- The deletion-to-budget bridge specialized to a finite induced restriction. -/
theorem edgeBudget_restrict_of_deleteEdges_isBipartite (G : SimpleGraph V)
    (S : Set V) (hS : S.Finite) (E : Set (Sym2 V))
    (hE : E ⊆ ((⊤ : G.Subgraph).induce S).edgeSet)
    (hb : (((⊤ : G.Subgraph).induce S).deleteEdges E).coe.IsBipartite) :
    EdgeBudget (restrict G S) E.ncard := by
  rw [← spanningCoe_induce_top_eq_restrict]
  exact edgeBudget_spanningCoe_of_deleteEdges_isBipartite G
    ((⊤ : G.Subgraph).induce S) hS E hE hb

/-- Iterated spanning restrictions restrict to the intersection. -/
@[simp] theorem restrict_restrict (G : SimpleGraph V) (A B : Set V) :
    restrict (restrict G A) B = restrict G (A ∩ B) := by
  ext x y
  simp only [restrict_adj, Set.mem_inter_iff]
  tauto

/-- Restricting the ambient graph first can only remove edges. -/
theorem restrict_restrict_le (G : SimpleGraph V) (A B : Set V) :
    restrict (restrict G A) B ≤ restrict G B :=
  restrict_mono (restrict_le G A) Set.Subset.rfl

end Erdos74Proof
