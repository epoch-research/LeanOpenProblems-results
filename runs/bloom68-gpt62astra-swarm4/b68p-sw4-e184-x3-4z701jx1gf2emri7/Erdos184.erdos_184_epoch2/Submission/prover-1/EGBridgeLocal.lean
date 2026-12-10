import Submission.EGBridgeMap
import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# Restriction to the finite support

The ambient vertex type need not be finite. The graph on `S` has exactly the
adjacencies listed in `E`, not extra edges from an ambient induced graph.
Relative complements and ordered pairs crossing cuts are transported by the
subtype inclusion. This gives equality, not just an estimate, of cut sizes.
-/

namespace Erdos184.EG

open SimpleGraph

variable {V : Type*}

/-- View a supported edge set as a graph on the finite vertex domain `S`. -/
def localGraph (S : Finset V) (E : Edges V) (hl : Loopless E) : SimpleGraph S where
  Adj x y := s(x.val, y.val) ∈ E
  symm := ⟨fun x y h ↦ by rwa [← Sym2.eq_swap (a := x.val) (b := y.val)]⟩
  loopless := ⟨fun x ↦ hl x.val⟩

@[simp] theorem localGraph_adj {S : Finset V} {E : Edges V} {hl : Loopless E} {x y : S} :
    (localGraph S E hl).Adj x y ↔ s(x.val, y.val) ∈ E := Iff.rfl

/-- The vertex embedding used to return local edges and cuts to the original type. -/
abbrev supportEmbedding (S : Finset V) : S ↪ V := Function.Embedding.subtype (· ∈ S)

theorem map_edgeFinset_localGraph {S : Finset V} {E : Edges V} (hl : Loopless E)
    (hs : Supported E S) [Fintype (localGraph S E hl).edgeSet] :
    (localGraph S E hl).edgeFinset.map (supportEmbedding S).sym2Map = E := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp he
    induction b using Sym2.ind with | h x y => exact mem_edgeFinset.mp hb
  · intro e he
    induction e using Sym2.ind with | h x y =>
    let x' : S := ⟨x, hs _ he x (Sym2.mem_mk_left ..)⟩
    let y' : S := ⟨y, hs _ he y (Sym2.mem_mk_right ..)⟩
    exact Finset.mem_map.mpr ⟨s(x', y'), mem_edgeFinset.mpr he, rfl⟩

theorem cost_localGraph {S : Finset V} {E : Edges V} (hl : Loopless E) (hs : Supported E S)
    [Fintype (localGraph S E hl).edgeSet] : cost (localGraph S E hl).edgeFinset = cost E := by
  rw [← cost_map (supportEmbedding S), map_edgeFinset_localGraph hl hs]

/-- Inducing on any set containing the graph support preserves cost. Only the edge types
need finite enumerations; the set of vertices may be infinite. -/
theorem cost_induce_of_support_subset {G : SimpleGraph V} {s : Set V} [Fintype G.edgeSet]
    [Fintype (G.induce s).edgeSet] (hs : G.support ⊆ s) : cost (G.induce s).edgeFinset = cost G.edgeFinset := by
  let f : s ↪ V := Function.Embedding.subtype (· ∈ s)
  have he : (G.induce s).edgeFinset.map f.sym2Map = G.edgeFinset := by
    apply Finset.coe_injective
    rw [Finset.coe_map, coe_edgeFinset, coe_edgeFinset]
    calc
      _ = (G.induce s).spanningCoe.edgeSet := ((G.induce s).edgeSet_map f).symm
      _ = _ := congrArg edgeSet ((G.spanningCoe_induce_eq_self s).mpr hs)
  rw [← cost_map f, he]

/-- `interedges` and `cut` both count ordered representatives, in the same direction. -/
theorem map_interedges_localGraph {S : Finset V} {E : Edges V} (hl : Loopless E)
    [DecidableRel (localGraph S E hl).Adj] (X Y : Finset S) :
    ((localGraph S E hl).interedges X Y).map ((supportEmbedding S).prodMap (supportEmbedding S)) =
      cut E (X.map (supportEmbedding S)) (Y.map (supportEmbedding S)) := by
  classical
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hx, hy, ha⟩ := (mem_interedges_iff _).mp hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_map_of_mem _ hx,
      Finset.mem_map_of_mem _ hy⟩, ha⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨hprod, ha⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
    obtain ⟨a, hax, ex⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hby, ey⟩ := Finset.mem_map.mp hy
    refine Finset.mem_map.mpr ⟨(a, b), (mem_interedges_iff _).mpr ⟨hax, hby, ?_⟩, Prod.ext ex ey⟩
    change s((supportEmbedding S) a, (supportEmbedding S) b) ∈ E
    rwa [ex, ey]

private theorem map_compl_support {S : Finset V} [Fintype S] [DecidableEq S] [DecidableEq V]
    (X : Finset S) : Xᶜ.map (supportEmbedding S) = S \ X.map (supportEmbedding S) := by
  have hfull : (Finset.univ : Finset S).map (supportEmbedding S) = S := by
    ext x
    simp [supportEmbedding]
  rw [Finset.compl_eq_univ_sdiff, Finset.map_sdiff, hfull]

/-- The graph-side cut expansion predicate; its body is that of `EGRoute.Expands`. -/
def GraphExpands {U : Type*} [Fintype U] (G : SimpleGraph U) (a : ℕ) : Prop :=
  open scoped Classical in
  ∀ X : Finset U, a * min X.card Xᶜ.card ≤ (G.interedges X Xᶜ).card

private theorem local_cut_bound_iff {S : Finset V} {E : Edges V} (hl : Loopless E)
    [Fintype S] [DecidableEq S] [DecidableEq V] [DecidableRel (localGraph S E hl).Adj]
    (X : Finset S) (a : ℕ) :
    (a * min X.card Xᶜ.card ≤ ((localGraph S E hl).interedges X Xᶜ).card) ↔
    a * min (X.map (supportEmbedding S)).card (S \ X.map (supportEmbedding S)).card ≤
      (cut E (X.map (supportEmbedding S)) (S \ X.map (supportEmbedding S))).card := by
  rw [← map_compl_support X, ← map_interedges_localGraph hl X Xᶜ]
  simp only [Finset.card_map]

/-- The finset `Strong` condition is exactly expansion of the local graph. -/
theorem strong_iff_graphExpands_localGraph {S : Finset V} {E : Edges V} (hl : Loopless E) (a : ℕ) :
    Strong E S a ↔ GraphExpands (localGraph S E hl) a := by
  classical
  let : DecidableEq S := fun _ _ ↦ Classical.propDecidable _
  constructor
  · intro h X
    apply (local_cut_bound_iff hl X a).mpr
    exact h _ (fun _ hx ↦ Finset.property_of_mem_map_subtype X hx)
  · intro h X hX
    let Y : Finset S := X.subtype (· ∈ S)
    have heq : Y.map (supportEmbedding S) = X := Finset.subtype_map_of_mem hX
    simpa only [heq] using (local_cut_bound_iff hl Y a).mp (h Y)

/-- Trivial whole-vertex-domain witnesses for applying edge-set theorems to a graph. -/
theorem loopless_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] : Loopless G.edgeFinset := by
  intro v
  simp

theorem supported_edgeFinset_univ [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Supported G.edgeFinset Finset.univ := fun _ _ _ _ ↦ Finset.mem_univ _

end Erdos184.EG
