import Submission.Core

/-!
# Building edge-packing certificates

`Pack` counts pieces, not edges. The empty family, a single piece, and disjoint
unions of packings give certificates without reference to an ambient graph.
A list of distinct vertices can supply a cycle piece by closing the list with
its last-to-first edge.
-/

namespace EG
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]
variable {W W' : Finset V} {E E' F A : ES V} {x y : V} {k l : ℕ}

/- Ordinary edges and neighbors. -/

/-- Enlarge the vertex set and restrict the edge set. -/
theorem On.mono (h : On W E) (hW : W ⊆ W') (hE : E' ⊆ E) : On W' E' := by
  intro e he
  obtain ⟨hnd, hw⟩ := h e (hE he)
  exact ⟨hnd, hw.trans hW⟩

/-- Every subset of the edges is still on the same vertex set. -/
theorem On.subset (h : On W E) (hE : E' ⊆ E) : On W E' := h.mono Subset.rfl hE

/-- The endpoints of an ordinary edge are distinct. -/
theorem On.ne_of_mem (h : On W E) (he : s(x, y) ∈ E) : x ≠ y :=
  fun hxy => (h _ he).1 (Sym2.mk_isDiag_iff.mpr hxy)

/-- Both endpoints of an edge on `W` lie in `W`. -/
theorem On.endpoints_mem (h : On W E) (he : s(x, y) ∈ E) : x ∈ W ∧ y ∈ W :=
  ⟨(h _ he).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)),
   (h _ he).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))⟩

/-- Neighborhood membership, without any assumptions about the edges. -/
@[simp] theorem mem_nb : y ∈ nb W E x ↔ y ∈ W ∧ s(x, y) ∈ E := Finset.mem_filter

/-- For edges on `W`, edge membership alone characterizes the neighbors. -/
theorem On.mem_nb_iff (h : On W E) : y ∈ nb W E x ↔ s(x, y) ∈ E :=
  ⟨fun hy => (mem_nb.mp hy).2, fun he => mem_nb.mpr ⟨(h.endpoints_mem he).2, he⟩⟩

/- Packing algebra. -/

/-- The empty edge set needs no pieces. -/
theorem pack_empty : Pack (∅ : ES V) 0 := ⟨∅, by simp⟩

/-- A packing remains valid with a larger cost bound. -/
theorem Pack.mono (h : Pack E k) (hkl : k ≤ l) : Pack E l := by
  obtain ⟨D, hk, hD⟩ := h
  exact ⟨D, hk.trans hkl, hD⟩

/-- A single piece packs itself with cost one. -/
theorem pack_one (h : Piece A) : Pack A 1 := ⟨{A}, by simp [h]⟩

/-- Combine packings of disjoint edge sets; only edge-disjointness, not
vertex-disjointness, is required. -/
theorem Pack.union (hE : Pack E k) (hF : Pack F l) (hd : Disjoint E F) :
    Pack (E ∪ F) (k + l) := by
  obtain ⟨D, hk, hD, hdD, rfl⟩ := hE
  obtain ⟨C, hl, hC, hdC, rfl⟩ := hF
  refine ⟨D ∪ C, (card_union_le D C).trans (Nat.add_le_add hk hl), ?_, ?_, union_biUnion⟩
  · intro A hA
    exact (mem_union.mp hA).elim (hD A) (hC A)
  · rw [coe_union]
    exact hdD.union hdC (fun _ ha _ hb _ =>
      hd.mono (subset_biUnion_of_mem id ha) (subset_biUnion_of_mem id hb))

/-- Combine a finite indexed family of edge-disjoint packings, charging the
sum of their individual cost bounds. -/
theorem Pack.biUnion {ι : Type*} {I : Finset ι} {B : ι → ES V} {c : ι → ℕ}
    (hp : ∀ i ∈ I, Pack (B i) (c i)) (hd : (I : Set ι).PairwiseDisjoint B) :
    Pack (I.biUnion B) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (pack_empty (V := V))
  | @insert i I hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi] at hd
    rw [biUnion_insert, sum_insert hi]
    exact (hp i (mem_insert_self i I)).union
      (ih (fun j hj => hp j (mem_insert_of_mem hj)) hd.1)
      ((disjoint_biUnion_right _ _ _).mpr hd.2)

/-- A non-loop edge, by itself, is a piece. -/
theorem piece_singleton {e : Sym2 V} (he : ¬ e.IsDiag) : Piece {e} := by
  induction e using Sym2.inductionOn with
  | _ x y => exact Or.inr ⟨x, y, fun h => he (Sym2.mk_isDiag_iff.mpr h), rfl⟩

/-- Pack each edge as a singleton, paying one for each edge. -/
theorem pack_singles (h : On W E) : Pack E E.card := by
  simpa using (Pack.biUnion (I := E) (B := fun e => {e}) (c := fun _ => 1)
    (fun e he => pack_one (piece_singleton (h e he).1))
    (fun _ _ _ _ hne => Finset.disjoint_singleton.mpr hne))

/- Cycles from walks and from vertex lists. -/

/-- Forget the ambient simple graph of a cycle; its unordered edges do not
change when the walk is viewed in the complete graph. -/
theorem cyc_of_isCycle {G : SimpleGraph V} {p : G.Walk x x} (hp : p.IsCycle) :
    Cyc p.edges.toFinset :=
  ⟨x, p.mapLe le_top, hp.mapLe le_top, by rw [Walk.edges_mapLe_eq_edges]⟩

/-- Relabel a cycle by an injective vertex map. In particular, a cycle found
on a subtype can be projected to its edge set on the ambient vertices. -/
theorem Cyc.image {U : Type*} [DecidableEq U] (h : Cyc A) (f : V ↪ U) :
    Cyc (A.image (Sym2.map f)) := by
  obtain ⟨v, p, hp, rfl⟩ := h
  let φ : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph U) := (Embedding.completeGraph f).toHom
  refine ⟨φ v, p.map φ, hp.map (f := φ) f.injective, ?_⟩
  change (p.map φ).edges.toFinset = p.edges.toFinset.image (Sym2.map φ)
  ext e
  simp

/-- Unordered edges of a list read cyclically: the consecutive pairs in the
list and one last-to-first pair. The empty list gives no edges; a singleton
gives a loop. Neither degenerate case is used to certify a simple cycle. -/
def cyclicEdges (L : List V) : ES V :=
  if h : L = [] then ∅ else
    insert s(L.getLast h, L.head h) (L.zipWith (s(·, ·)) L.tail).toFinset

omit [DecidableEq V] in
private theorem mem_zip_tail {a b : V} (L : List V) :
    (a, b) ∈ L.zip L.tail ↔ [a, b] <:+: L := by
  induction L using List.twoStepInduction with
  | nil => simp
  | singleton x => simp [List.infix_singleton_iff]
  | cons_cons x y l _ ih =>
    rw [List.infix_cons_iff]
    change (a, b) ∈ (x, y) :: (y :: l).zip (y :: l).tail ↔ _
    rw [List.mem_cons, ih]
    simp

/-- An edge is present exactly when it has an orientation that occurs as a
two-vertex infix, or one going from the last vertex to the first. No length
or simplicity hypothesis is needed for this membership test. -/
theorem mem_cyclicEdges {e : Sym2 V} {L : List V} :
    e ∈ cyclicEdges L ↔
      (∃ a b, [a, b] <:+: L ∧ e = s(a, b)) ∨
      (∃ a b, L.getLast? = some a ∧ L.head? = some b ∧ e = s(a, b)) := by
  by_cases h : L = []
  · simp [h, cyclicEdges]
  · have hzip : e ∈ L.zipWith (s(·, ·)) L.tail ↔ ∃ a b, [a, b] <:+: L ∧ e = s(a, b) := by
      rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map]
      simp only [Prod.exists, mem_zip_tail, Function.uncurry_apply_pair, eq_comm (a := e)]
    simp [cyclicEdges, h, hzip, List.getLast?_eq_some_getLast h, List.head?_eq_some_head h, or_comm]

/-- To contain the cyclic edge set it suffices (and is necessary) to contain
the edges of the linear chain and its closing edge. -/
theorem cyclicEdges_subset_iff {L : List V} : cyclicEdges L ⊆ E ↔
    L.IsChain (fun a b => s(a, b) ∈ E) ∧
      ∀ ⦃a b⦄, L.getLast? = some a → L.head? = some b → s(a, b) ∈ E := by
  constructor
  · intro h
    exact ⟨(List.isChain_isInfix L).imp (fun a b hab => h (mem_cyclicEdges.mpr (.inl ⟨a, b, hab, rfl⟩))),
      fun a b ha hb => h (mem_cyclicEdges.mpr (.inr ⟨a, b, ha, hb, rfl⟩))⟩
  · rintro ⟨hc, hclose⟩ e he
    rcases mem_cyclicEdges.mp he with ⟨a, b, hab, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
    · exact (hc.infix hab).rel
    · exact hclose ha hb

/-- A nodup list of at least three vertices certifies a simple cycle with
exactly its cyclically successive unordered edges. Start at the last vertex,
take the closing edge, then follow the path with support `L`. -/
theorem cyc_cyclicEdges {L : List V} (hnd : L.Nodup) (hlen : 3 ≤ L.length) :
    Cyc (cyclicEdges L) := by
  have hne : L ≠ [] := by rintro rfl; simp at hlen
  have hc : L.IsChain (⊤ : SimpleGraph V).Adj := List.Pairwise.isChain hnd
  let p := Walk.ofSupport L hne hc
  have hclose : (⊤ : SimpleGraph V).Adj (L.getLast hne) (L.head hne) := by
    apply (top_adj _ _).mpr
    intro heq
    obtain ⟨x, rfl⟩ := (hnd.head_eq_getLast_iff hne).mp heq.symm
    simp at hlen
  have hs : p.support = L := Walk.support_ofSupport hne hc
  refine ⟨L.getLast hne, p.cons hclose, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, ?_⟩
  · apply Walk.IsPath.mk'
    rwa [Walk.support_tail_of_not_nil _ Walk.not_nil_cons, Walk.support_cons, List.tail_cons, hs]
  · rw [Walk.length_cons, Walk.length_ofSupport]
    omega
  · rw [Walk.edges_cons, List.toFinset_cons, Walk.edges_eq_zipWith_support, hs, cyclicEdges, dif_neg hne]

end EG
