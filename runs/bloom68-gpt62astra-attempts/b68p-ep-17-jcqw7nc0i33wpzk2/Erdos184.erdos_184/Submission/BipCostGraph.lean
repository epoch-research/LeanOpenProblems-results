import Submission.CostBridge
import Submission.SparseCycles
import Submission.DescentInit
import Submission.Parity

/-!
# Bipartite descent partitions as `Cost` certificates

Use the simple tours in `DescentSplit` *before* forgetting their vertex orders.
Mapping the tours along the labelling preserves their edge multisets. The small
complement from `parity_forest` is paid for by singleton pieces.
-/

namespace EG184
open SimpleGraph Descent184

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Export the walks of a simple tour partition as an exact Nat-edge certificate. -/
theorem cost_of_simple_tours {G : SimpleGraph V} (f : V ↪ ℕ) {C : System G}
    (hs : System.Simple C) (hp : System.IsPartition C) :
    Cost (G.edgeFinset.map f.sym2Map).val C.length := by
  let cert (t : Tour G) := (↑(t.walk.edges.map f.sym2Map) : Multiset Edge)
  have hsum (T : System G) : (T.map cert).sum = (System.edges T).map f.sym2Map := by
    induction T with
    | nil => simp [System.edges, System.darts]
    | cons t T ih =>
      simpa [System.edges, System.darts, cert, Walk.edges, List.map_flatMap, List.map_map] using
        congrArg (fun m => cert t + m) ih
  refine ⟨C.map cert, ?_, (hsum C).trans (congrArg (Multiset.map f.sym2Map) hp), by simp⟩
  rintro E hE
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hE
  let g := (Embedding.map f G).toHom
  have hcy : (t.walk.map g).IsCycle := Walk.IsCycle.map (f := g) f.injective (hs t ht)
  have h := Sparse.piece_of_cycle hcy
  rw [Walk.edges_map] at h
  change Piece (↑(t.walk.edges.map (Sym2.map f)) : Multiset Edge)
  exact h

open scoped Classical in
/-- A labelled even bipartite graph costs at most its number of vertices. -/
theorem cost_of_even_bipartite_graph (G : SimpleGraph V) (f : V ↪ ℕ)
    (he : ∀ v, Even (G.degree v)) (hb : G.IsBipartite) :
    Cost (G.edgeFinset.map f.sym2Map).val (Fintype.card V) := by
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨A, hA⟩ := Transition.exists_one_per_vertex_of_even G he
  obtain ⟨_, C, _, hs, hp, hk⟩ := A.decompose_of_one_per_vertex hA
  rw [System.badCount_eq_zero_of_two_colorable hb, Nat.add_zero] at hk
  exact (cost_of_simple_tours f hs hp).mono ((Nat.le_add_right ..).trans hk)

open scoped Classical in
/-- Removing the complement of a maximal even subgraph gives the arbitrary-degree bound. -/
theorem cost_of_bipartite_graph (G : SimpleGraph V) (f : V ↪ ℕ) (hb : G.IsBipartite) :
    Cost (G.edgeFinset.map f.sym2Map).val (2 * Fintype.card V) := by
  obtain ⟨H, hHG, he, _, hk⟩ := Erdos184Literature.parity_forest G
  have h₁ := cost_of_even_bipartite_graph H f he (Colorable.mono_left hHG hb)
  have hsub := Finset.map_subset_map (f := f.sym2Map) |>.mpr (edgeFinset_mono hHG)
  have heq : (G \ H).edgeFinset.map f.sym2Map = G.edgeFinset.map f.sym2Map \ H.edgeFinset.map f.sym2Map := by
    rw [edgeFinset_sdiff, Finset.map_sdiff]
  have hcard : ((G \ H).edgeFinset.map f.sym2Map).card ≤ Fintype.card V := by
    rw [Finset.card_map]; exact hk.trans (Nat.sub_le ..)
  rw [heq] at hcard
  have h₂' := (cost_by_edges (F := G.edgeFinset.map f.sym2Map \ H.edgeFinset.map f.sym2Map)
    (fun e he => valid_encoded_edges G f e (Finset.mem_sdiff.mp he).1)).mono hcard
  simpa only [Finset.sdiff_union_of_subset hsub, two_mul] using
    h₂'.disjUnion h₁ Finset.disjoint_sdiff.symm

namespace BipCost
variable {S : Finset ℕ} {F : Finset Edge}

/-- The vertex type is the given finset, so isolates count but unused labels do not. -/
private def graph (h : Valid S F) : SimpleGraph S where
  Adj a b := ed a.val b.val ∈ F
  symm := ⟨fun {a b} hab => by simpa only [ed, Sym2.eq_swap (a := a.val) (b := b.val)] using hab⟩
  loopless := ⟨fun a haa => (h _ haa).1 (Sym2.mk_isDiag_iff.mpr rfl)⟩

open scoped Classical in
private theorem graph_edges (h : Valid S F) :
    (graph h).edgeFinset.map (Function.Embedding.subtype (· ∈ S)).sym2Map = F := by
  ext e
  constructor
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    induction a using Sym2.ind with
    | _ x y => exact (mem_edgeFinset.mp ha : (graph h).Adj x y)
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
      let a : S := ⟨x, (h _ he).2 x (Sym2.mem_mk_left ..)⟩
      let b : S := ⟨y, (h _ he).2 y (Sym2.mem_mk_right ..)⟩
      exact Finset.mem_map.mpr ⟨s(a,b), mem_edgeFinset.mpr (show (graph h).Adj a b from he), rfl⟩

end BipCost

variable {S A B : Finset ℕ} {F : Finset Edge}

/-- Proper Bool colours are sufficient; colours of vertices outside `S` do not matter. -/
theorem cost_of_two_color (hf : Valid S F) (c : ℕ → Bool)
    (hcol : ∀ x y, ed x y ∈ F → c x ≠ c y) : Cost F.val (2 * S.card) := by
  classical
  let G := BipCost.graph hf
  have hb : G.IsBipartite := ⟨Coloring.mk (fun x : S => finTwoEquiv.symm (c x.val))
    (fun {a b} hab heq => hcol a b hab (finTwoEquiv.symm.injective heq))⟩
  simpa only [G, BipCost.graph_edges hf, Fintype.card_coe] using
    cost_of_bipartite_graph G (Function.Embedding.subtype (· ∈ S)) hb

/-- If every edge meets both of two disjoint parts, all the edges cost at most
`2 * S.card`. The parts need not include the isolated vertices. -/
theorem cost_bipartite (hf : Valid S F) (hd : Disjoint A B)
    (hb : ∀ e ∈ F, (∃ x ∈ A, x ∈ e) ∧ ∃ y ∈ B, y ∈ e) : Cost F.val (2 * S.card) := by
  refine cost_of_two_color hf (fun x => decide (x ∈ A)) ?_
  intro x y he
  obtain ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩ := hb _ he
  have hba : b ∉ A := fun h => Finset.disjoint_left.mp hd h hb
  simp only [ed, Sym2.mem_iff] at hea heb
  grind

/-- In particular one may take the crossing edges of any valid ambient graph. -/
theorem cost_between (hf : Valid S F) (hd : Disjoint A B) :
    Cost (between F A B).val (2 * S.card) := by
  classical
  exact cost_bipartite (fun e he => hf e (Finset.mem_filter.mp he).1) hd
    (fun _ he => (Finset.mem_filter.mp he).2)

/-- Charge only the union of the two parts, even if the ambient `F` has many
other vertices or has loops. An edge meeting disjoint parts cannot be a loop. -/
theorem cost_between_parts (F : Finset Edge) (hd : Disjoint A B) :
    Cost (between F A B).val (2 * (A ∪ B).card) := by
  classical
  apply cost_bipartite (A := A) (B := B) (S := A ∪ B) _ hd (fun _ he => (Finset.mem_filter.mp he).2)
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩ := (Finset.mem_filter.mp he).2
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hd (h ▸ ha) hb
    simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff, Finset.mem_union] at hea heb ⊢
    grind

end EG184
