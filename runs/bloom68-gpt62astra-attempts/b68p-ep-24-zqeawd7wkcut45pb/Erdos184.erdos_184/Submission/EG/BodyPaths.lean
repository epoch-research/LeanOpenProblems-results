import Submission.EG.Lovasz
import Submission.EG.Defs
import Submission.EG.RoutePath
import Submission.EG.RouteDegree

/-! # Bounded-load path partitions on raw edge finsets

`Body.bounded_paths` forgets the subtype in Lovász's path decomposition.
The indices enumerate *occurrences* in the multiset of pieces. We transport
its edge ledger before taking any unions, so disjointness is between indices.
-/
namespace EG.Body
open Route SimpleGraph

/-- A raw path partition whose endpoint load is at most two. Different paths
may meet at vertices; it is their *edges* that partition `E`. -/
structure PathPartition {ι : Type*} [Fintype ι] (E : Edges) (S : VSet)
    (x y : ι → ℕ) (p : ι → List ℕ) : Prop where
  valid : ∀ i, Path E S (x i) (y i) (p i)
  ends_ne : ∀ i, x i ≠ y i
  endpoint_load : ∀ v : ℕ, (Finset.univ.filter (fun i => x i = v ∨ y i = v)).card ≤ 2
  edge_disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (pathEdges (p i)) (pathEdges (p j))
  total : Finset.univ.biUnion (fun i => pathEdges (p i)) = E

/-- The multiplicity-one edge ledger is equivalent to a pairwise disjoint
union, even when the indexing map has not been assumed injective. -/
theorem bind_eq_iff {ι : Type*} (I : Finset ι) (A : ι → Edges) (E : Edges) :
    I.val.bind (fun i => (A i).val) = E.val ↔
      (I : Set ι).PairwiseDisjoint A ∧ I.biUnion A = E := by
  constructor
  · intro h
    have hn := h.symm ▸ E.nodup
    let _ : Std.Symm (fun i j => Disjoint (A i).val (A j).val) := ⟨fun _ _ h => h.symm⟩
    refine ⟨fun i hi j hj hij => Finset.disjoint_val.mp
      ((Multiset.nodup_bind.mp hn).2.forall hi hj hij), ?_⟩
    ext e
    change e ∈ I.biUnion A ↔ e ∈ E.val
    rw [← h, Multiset.mem_bind, Finset.mem_biUnion]
    rfl
  · rintro ⟨hd, rfl⟩
    rw [← Finset.disjiUnion_eq_biUnion I A hd, Finset.disjiUnion_val]

/-- Labelling the support word of a walk labels exactly its ordered edge list. -/
theorem line_map_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (f : V → ℕ) :
    line (w.support.map f) = w.edges.map (Sym2.map f) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [Walk.support_cons, Walk.edges_cons, List.map_cons, List.map_cons, Sym2.map_mk, ← ih,
      ← w.cons_tail_support]
    rfl

private abbrev label (S : VSet) : S ↪ ℕ := Function.Embedding.subtype _

private def graph {S E} (h : On S E) : SimpleGraph S where
  Adj a b := s((a : ℕ),(b : ℕ)) ∈ E
  symm := ⟨fun a b he => Sym2.eq_swap (a := (a : ℕ)) (b := (b : ℕ)) ▸ he⟩
  loopless := ⟨fun _ he => (h he).2.2 rfl⟩

private theorem graph_edges {S E} (h : On S E) [DecidableRel (graph h).Adj] :
    (graph h).edgeFinset.map (label S).sym2Map = E := by
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    induction d using Sym2.inductionOn with | _ a b => exact mem_edgeFinset.mp hd
  · induction e using Sym2.inductionOn with | _ a b =>
      intro he
      obtain ⟨ha, hb, _⟩ := h he
      exact Finset.mem_map.mpr ⟨s(⟨a, ha⟩,⟨b, hb⟩), mem_edgeFinset.mpr he, rfl⟩

private theorem piece_ledger {V : Type*} {G : SimpleGraph V} (c : Lovasz.Piece G) (f : V ↪ ℕ) :
    (pathEdges (c.walk.support.map f)).val = c.edges.map f.sym2Map := by
  rw [pathEdges, ← List.toFinset_eq (line_nodup (c.simple.support_nodup.map f.injective))]
  change (line (c.walk.support.map f) : Multiset Edge) = _
  rw [line_map_support]
  rfl

/-- Count positions in the enumeration, not the image of their endpoints.
Vertices outside the original subtype have zero load. -/
private theorem raw_load {S : VSet} {G : SimpleGraph S} {ι : Type*} [Fintype ι]
    (z : ι → Lovasz.Piece G) (load : ∀ w : S, (Lovasz.ends (Finset.univ.val.map z)).count w ≤ 2)
    (v : ℕ) : (Finset.univ.filter (fun i => (z i).a.val = v ∨ (z i).b.val = v)).card ≤ 2 := by
  by_cases hv : v ∈ S
  · let w : S := ⟨v, hv⟩
    have hw := load w
    rw [Lovasz.ends, Multiset.bind_map, Multiset.count_bind, Finset.sum_map_val] at hw
    rw [Finset.card_filter]
    apply le_trans (Finset.sum_le_sum (g := fun i => (z i).ends.count w) _) hw
    intro i _
    split_ifs with h
    · apply Multiset.one_le_count_iff_mem.mpr
      simp only [Lovasz.Piece.ends, Multiset.mem_add, Multiset.mem_singleton]
      exact h.imp (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)
    · exact Nat.zero_le _
  · have miss (i : ι) : ¬ ((z i).a.val = v ∨ (z i).b.val = v) := by
      rintro (rfl | rfl)
      · exact hv (z i).a.prop
      · exact hv (z i).b.prop
    simp [miss]

/-- Lovász's bounded path partition, on arbitrary finite raw support (including
empty support and isolated vertices), with all output back on `ℕ`. -/
theorem bounded_paths {S : VSet} {E : Edges} (h : On S E) :
    ∃ m ≤ S.card, ∃ (p : Fin m → List ℕ) (x y : Fin m → ℕ), PathPartition E S x y p := by
  classical
  obtain ⟨D, part, load, size⟩ := Lovasz.bounded_paths (graph h)
  let L := D.toList
  let z : Fin L.length → Lovasz.Piece (graph h) := L.get
  have enum : Finset.univ.val.map z = D := by
    rw [Fin.univ_val_map, show List.ofFn z = L from List.ofFn_get L, D.coe_toList]
  let p (i : Fin L.length) := (z i).walk.support.map (label S)
  have ledger : Finset.univ.val.bind (fun i => (pathEdges (p i)).val) = E.val := calc
    _ = Finset.univ.val.bind (fun i => (z i).edges.map (label S).sym2Map) :=
      Multiset.bind_congr fun i _ => piece_ledger (z i) (label S)
    _ = (Lovasz.edges (Finset.univ.val.map z)).map (label S).sym2Map := by
      rw [Lovasz.edges, Multiset.bind_map, Multiset.map_bind]
    _ = (graph h).edgeFinset.val.map (label S).sym2Map :=
      congrArg (Multiset.map (label S).sym2Map) ((congrArg Lovasz.edges enum).trans part.cover)
    _ = E.val := congrArg Finset.val (graph_edges h)
  obtain ⟨disj, total⟩ := (bind_eq_iff _ _ _).mp ledger
  refine ⟨L.length, by simpa [L] using size, p, fun i => (z i).a.val, fun i => (z i).b.val,
    ?_, ?_, raw_load z (enum ▸ load), fun i j hij => disj (Finset.mem_univ i) (Finset.mem_univ j) hij, total⟩
  · intro i
    refine ⟨fun he => (z i).walk.support_ne_nil (List.map_eq_nil_iff.mp he), ?_, ?_,
      (z i).simple.support_nodup.map (label S).injective, ?_, ?_⟩
    · simp only [p, List.head?_map, List.head?_eq_some_head (z i).walk.support_ne_nil,
        Walk.head_support, Option.map_some]; rfl
    · simp only [p, List.getLast?_map, List.getLast?_eq_some_getLast (z i).walk.support_ne_nil,
        Walk.getLast_support, Option.map_some]; rfl
    · intro v hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact w.prop
    · rw [← total]
      exact Finset.subset_biUnion_of_mem (fun j => pathEdges (p j)) (Finset.mem_univ i)
  · exact fun i => Subtype.val_injective.ne (part.nontrivial _ (Multiset.mem_toList.mp (L.get_mem i)))

end EG.Body
