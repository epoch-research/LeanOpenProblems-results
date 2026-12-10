import Submission.Graph.ConstructionsPower

/-! Edge presentations: finite, explicit names for unordered edges, without
multiplicities or loops. Color-oriented edges supply the names used in subdivisions. -/
namespace Erdos571Proof

open Function SimpleGraph
attribute [local instance] Classical.propDecidable

/-- A presentation of a simple graph by distinct, non-loop unordered edges. -/
structure EdgeModel (V E : Type*) where
  left : E → V
  right : E → V
  ne : ∀ e, left e ≠ right e
  injective : Injective (fun e => s(left e, right e))

namespace EdgeModel
variable {V E : Type*} (M : EdgeModel V E)

def pair (e : E) : Sym2 V := s(M.left e, M.right e)

def graph : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range M.pair)

@[simp] theorem mem_edgeSet (e : Sym2 V) : e ∈ M.graph.edgeSet ↔ ∃ i, M.pair i = e := by
  rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · exact fun h => h.1
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, rfl⟩, by simpa [pair, Sym2.mk_isDiag_iff] using M.ne i⟩

theorem adj_iff (x y : V) : M.graph.Adj x y ↔
    ∃ e, (M.left e = x ∧ M.right e = y) ∨ (M.left e = y ∧ M.right e = x) := by
  rw [← SimpleGraph.mem_edgeSet, M.mem_edgeSet]
  simp only [pair, Sym2.eq_iff]

theorem adj (e : E) : M.graph.Adj (M.left e) (M.right e) :=
  (M.adj_iff _ _).2 ⟨e, Or.inl ⟨rfl, rfl⟩⟩

noncomputable def edgeEquiv : E ≃ M.graph.edgeSet :=
  Equiv.ofBijective (fun e => ⟨M.pair e, (M.mem_edgeSet _).2 ⟨e, rfl⟩⟩)
    ⟨fun _ _ h => M.injective (congrArg Subtype.val h), by
      rintro ⟨e, he⟩
      obtain ⟨i, hi⟩ := (M.mem_edgeSet _).1 he
      exact ⟨i, Subtype.ext hi⟩⟩

noncomputable instance [Finite E] : Fintype M.graph.edgeSet :=
  by
    letI := Fintype.ofFinite E
    exact Fintype.ofEquiv E M.edgeEquiv

@[simp] theorem card_edges [Fintype E] [Fintype M.graph.edgeSet] : M.graph.edgeFinset.card = Fintype.card E := by
  rw [SimpleGraph.edgeFinset_card]
  exact (Fintype.card_congr M.edgeEquiv).symm

/-- A coloring may be checked just on the named edges. -/
def coloring (c : V → Fin 2) (h : ∀ e, c (M.left e) ≠ c (M.right e)) :
    M.graph.Coloring (Fin 2) := .mk c (by
  intro x y hxy
  obtain ⟨e, hxy | hxy⟩ := (M.adj_iff _ _).1 hxy
  · simpa [← hxy.1, ← hxy.2] using h e
  · simpa [← hxy.1, ← hxy.2] using (h e).symm)

 theorem edgeFinset_eq [Fintype E] [Fintype M.graph.edgeSet] [DecidableEq V] :
    M.graph.edgeFinset = Finset.univ.image M.pair := by
  ext e
  simp [SimpleGraph.mem_edgeFinset, M.mem_edgeSet]

/-- Counting edges with any predicate can be done on their names. -/
theorem card_filter_edges [Fintype E] [Fintype M.graph.edgeSet] (p : Sym2 V → Prop) [DecidablePred p] :
    (M.graph.edgeFinset.filter p).card =
      (Finset.univ.filter (fun e => p (M.pair e))).card := by
  classical
  rw [M.edgeFinset_eq, Finset.filter_image]
  exact Finset.card_image_of_injective _ M.injective

/-- To realize a presented graph, it suffices to embed its vertices and realize
its named edges. Nonedges are not required to be preserved. -/
def copyTo {W : Type*} (H : SimpleGraph W) (f : V ↪ W)
    (h : ∀ e, H.Adj (f (M.left e)) (f (M.right e))) : M.graph.Copy H where
  toHom :=
    { toFun := f
      map_rel' := by
        intro x y hxy
        obtain ⟨e, he | he⟩ := (M.adj_iff _ _).1 hxy
        · simpa only [← he.1, ← he.2] using h e
        · simpa only [← he.1, ← he.2] using (h e).symm }
  injective' := f.injective

/-- Transport an edge presentation along an arbitrary vertex equivalence. -/
def relabel {W : Type*} (e : W ≃ V) : EdgeModel W E where
  left i := e.symm (M.left i)
  right i := e.symm (M.right i)
  ne i h := M.ne i (e.symm.injective h)
  injective := by
    intro i j h
    apply M.injective
    simpa only [Sym2.map_mk, Equiv.apply_symm_apply] using congrArg (Sym2.map e) h

 theorem relabel_graph {W : Type*} (e : W ≃ V) :
    (M.relabel e).graph = M.graph.comap e := by
  ext x y
  rw [EdgeModel.adj_iff, SimpleGraph.comap_adj, EdgeModel.adj_iff]
  simp only [relabel, Equiv.symm_apply_eq]

end EdgeModel

namespace ColoredEdge
variable {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2))

/-- An edge, oriented from its specified color-zero endpoint to its color-one endpoint. -/
abbrev Edge := {p : V × V // G.Adj p.1 p.2 ∧ c p.1 = 0 ∧ c p.2 = 1}

abbrev left (e : Edge G c) : V := e.1.1
abbrev right (e : Edge G c) : V := e.1.2

@[simp] theorem color_left (e : Edge G c) : c (left G c e) = 0 := e.2.2.1
@[simp] theorem color_right (e : Edge G c) : c (right G c e) = 1 := e.2.2.2
 theorem adj (e : Edge G c) : G.Adj (left G c e) (right G c e) := e.2.1
 theorem ne (e : Edge G c) : left G c e ≠ right G c e := (adj G c e).ne

 theorem pair_injective : Injective (fun e : Edge G c => s(left G c e, right G c e)) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have hc := congrArg c h.1
    have : (0 : Fin 2) = 1 := by simpa only [color_left, color_right] using hc
    norm_num at this

 def model : EdgeModel V (Edge G c) := ⟨left G c, right G c, ne G c, pair_injective G c⟩

 theorem colors_of_adj {x y : V} (h : G.Adj x y) :
    (c x = 0 ∧ c y = 1) ∨ (c x = 1 ∧ c y = 0) := by
  have hn := c.valid h
  have hx : c x = 0 ∨ c x = 1 := by omega
  have hy : c y = 0 ∨ c y = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all

 theorem graph_eq : (model G c).graph = G := by
  ext x y
  rw [EdgeModel.adj_iff]
  constructor
  · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adj G c e
    · exact (adj G c e).symm
  · intro h
    rcases colors_of_adj G c h with hcol | hcol
    · exact ⟨⟨(x, y), h, hcol⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(y, x), h.symm, hcol.2, hcol.1⟩, Or.inr ⟨rfl, rfl⟩⟩

noncomputable instance [Finite V] : Fintype (Edge G c) := Fintype.ofFinite _

 theorem card [Fintype V] : Fintype.card (Edge G c) = G.edgeFinset.card := by
  classical
  calc
    _ = (model G c).graph.edgeFinset.card := (EdgeModel.card_edges (model G c)).symm
    _ = _ := by
      let e : (model G c).graph ≃g G :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by simp only [graph_eq, Equiv.refl_apply, iff_self, implies_true] }
      exact e.card_edgeFinset_eq

end ColoredEdge
end Erdos571Proof
