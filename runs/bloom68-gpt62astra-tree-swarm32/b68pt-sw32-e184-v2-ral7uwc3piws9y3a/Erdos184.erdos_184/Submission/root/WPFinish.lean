import Submission.WPInterface

/-! The approximation of the extremal decomposition cost by the two special cases.
The sole path-theoretic input in the reduction is the localized endpoint lemma `WPLocalLaw`.
-/

namespace EG184
open SimpleGraph
open scoped Classical
universe u

/-- Local consequence of rotations of a longest path. -/
def WPLocalLaw : Prop := ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    ∃ R N : Finset V, R.Nonempty ∧ R ⊆ N ∧ N.card ≤ 3 * R.card ∧
      (∀ v ∈ R, ∀ u, G.Adj v u → u ∈ N) ∧
      (R.card ≤ 2 ∨ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∀ v ∈ R, v ∈ c.support)

/-- Excluding isolated vertices, a local Pósa endpoint set is a weighted rotation region
unless there is a cycle of weight at least one. -/
theorem wpStep_of_posa (hlocal : WPLocalLaw.{u}) {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hne : G ≠ ⊥) : WPStep G := by
  classical
  obtain ⟨a,b,hab⟩ := ne_bot_iff_exists_adj.mp hne
  let : Nonempty G.support := ⟨⟨a,hab.left_mem_support⟩⟩
  let J := G.induce G.support
  let e : G.support ↪ V := Function.Embedding.subtype _
  obtain ⟨R,N,hR,hRN,hN,hadj,halt⟩ := hlocal J
  let reg : RotationRegion G := {
    marks := R.map e
    span := N.map e
    marked := Finset.map_nonempty.mpr hR
    sub := Finset.map_subset_map.mpr hRN
    small := by simpa using (show N.card ≤ 8 * R.card by omega)
    all_neighbors := by
      intro x hx y hy
      obtain ⟨x,hRx,rfl⟩ := Finset.mem_map.mp hx
      have had := (G.mem_neighborFinset (e x) y).mp hy
      let y' : G.support := ⟨y,had.right_mem_support⟩
      exact Finset.mem_map.mpr ⟨y',hadj x hRx y' (induce_adj.mpr had),rfl⟩
    pos := by
      intro x hx; obtain ⟨x,hRx,rfl⟩ := Finset.mem_map.mp hx
      exact (G.degree_pos_iff_exists_adj _).mpr x.property }
  apply wpStep_of_region G reg
  rcases halt with h | ⟨u,c,hc,hinc⟩
  · left; simpa [reg] using h
  · let emb : J ↪g G := .induce _
    refine Or.inr ⟨emb.toHom u,c.map emb.toHom,Walk.IsCycle.map emb.injective hc,?_⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨v,hinc v hv,rfl⟩

/-- Conditional only on the uniform bounds for bipartite graphs and on dense minimum degree
(as well as the graph-cost laws and the path-rotation lemma). -/
theorem cost_linear_of_bipartite_dense (cost : PolyGraphCost.{u}) (B D : ℕ)
    (hpose : WPLocalLaw.{u})
    (h0 : ∀ {V : Type u} [Fintype V], cost (⊥ : SimpleGraph V) = 0)
    (hsup : ∀ {V : Type u} [Fintype V] {G H : SimpleGraph V},
      Disjoint G H → cost (G ⊔ H) ≤ cost G + cost H)
    (hcyc : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {v : V} (p : G.Walk v v),
      p.IsCycle → cost p.toSubgraph.spanningCoe ≤ 1)
    (htrans : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V),
      G.support ⊆ (s : Set V) → cost G ≤ cost (G.induce (s : Set V)))
    (hB : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Set V),
      (∀ {v w}, G.Adj v w → (v∈s ↔ w∉s)) → cost G ≤ B*Fintype.card V)
    (hD : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∀ v, (Fintype.card V : ℝ)^(999/1000 : ℝ) ≤ G.degree v) → cost G ≤ D*Fintype.card V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), (cost G:ℝ) ≤ C*Fintype.card V := by
  classical
  obtain ⟨C,hC,hmain⟩ := weighted_reduction.{u} B D
  refine ⟨C,hC,?_⟩
  intro V inst G
  have hBD := uniform_support_bounds cost B D (fun G s h ↦ htrans G s h)
    (fun G s h ↦ hB G s h) (fun G h ↦ hD G h) (V:=V)
  exact hmain (fun G ↦ cost G) h0 (fun h ↦ hsup h) (fun p h ↦ hcyc p h)
    hBD.1 hBD.2 (fun J hn ↦ wpStep_of_posa hpose J hn) G

end EG184
