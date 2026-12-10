import Submission.RichDefs

/-!
# Closing a layer of fragments with specified anchors and pool paths

`EG.Rich.closeLayer` consumes a `FragsOn U D` with `U ⊆ S \ B`, two anchors in `B`
per fragment, and a `RouteBatch.PathOK` from the destination anchor `b i` back to the
source anchor `a i`, with middle in `B`. Its two budgets are multiset inequalities:
all entry occurrences fit in `Q.val` and all route occurrences fit in `E.val`.
`CloseLayer.routeEdges_le_of_nodup` supplies the latter from global `Nodup` and
`G.edgeSet ⊆ ↑E` (for `fromEdgeSet ↑E`, use `edgeSet_fromEdgeSet` and `Set.sdiff_subset`).

The returned finsets have *exactly* these two occurrence multisets as their values.
The `EG.Part` witness is `CloseLayer.cycles`: one simple circuit per fragment, in order.
No construction of anchors or paths, ambient `On` hypothesis, or pairwise disjointness
of the three edge budgets is needed. Distinct anchors within a request are already
implicit in `PathOK.simple`.
-/

namespace EG.Rich
open Finset SimpleGraph

variable {V : Type*}

/-- Traverse the data fragment, enter at `b`, return through the pool to `a`, and close. -/
def Frag.closeSeq (p : Frag V) (a b : V) (t : List V) : List V :=
  p.seq ++ (b :: (t ++ [a])) ++ [p.src]

/-- The open part of the circuit is the concatenation of two disjoint simple paths. -/
theorem Frag.cycleSeq_closeSeq (p : Frag V) {a b : V} {t : List V}
    (hp : p.seq.Nodup) (hq : (b :: (t ++ [a])).Nodup)
    (hd : p.seq.Disjoint (b :: (t ++ [a]))) : CycleSeq (p.closeSeq a b t) := by
  refine ⟨p.src, (p.middle ++ [p.dst]) ++ (b :: (t ++ [a])), rfl, hp.append hq hd, ?_⟩
  simp only [List.length_append, List.length_cons]
  omega

/-- Splitting a vertex word between `y` and `z` singles out just the joining edge. -/
private theorem links_join (x : V) (m : List V) (y z : V) (r : List V) :
    links ((x :: (m ++ [y])) ++ (z :: r)) =
      links (x :: (m ++ [y])) ++ (s(y,z) :: links (z :: r)) := by
  induction m generalizing x with
  | nil => rfl
  | cons v m ih => exact congrArg (s(x,v) :: ·) (ih v)

/-- Exact accounting for one circuit. The closing edge `s(a,p.src)` is the same
unoriented edge as the reserved `s(p.src,a)`. -/
theorem Frag.links_closeSeq (p : Frag V) (a b : V) (t : List V) :
    (↑(links (p.closeSeq a b t)) : Multiset (Sym2 V)) =
      ↑(links p.seq) + ↑[s(p.src,a), s(p.dst,b)] + ↑(links (b :: (t ++ [a]))) := by
  have h : links (p.closeSeq a b t) =
      links p.seq ++ (s(p.dst,b) :: (links (b :: (t ++ [a])) ++ [s(a,p.src)])) := calc
    _ = links (p.seq ++ ((b :: (t ++ [a])) ++ [p.src])) :=
      congrArg links (List.append_assoc ..)
    _ = links p.seq ++ (s(p.dst,b) :: links ((b :: (t ++ [a])) ++ [p.src])) :=
      links_join p.src p.middle p.dst b _
    _ = _ := congrArg (fun l ↦ links p.seq ++ (s(p.dst,b) :: l)) (links_join b t a p.src [])
  rw [h, (Sym2.eq_swap : s(a,p.src) = s(p.src,a))]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil,
    add_zero]
  ac_rfl

namespace CloseLayer

/-- The route edge occurrences, including multiplicities across different requests. -/
def routeEdges {n : ℕ} (a b : Fin n → V) (mid : Fin n → List V) : List (Sym2 V) :=
  (List.finRange n).flatMap fun i ↦ links (b i :: (mid i ++ [a i]))

/-- With routes in a subgraph of `E`, global edge simplicity suffices for the route budget. -/
theorem routeEdges_le_of_nodup {n L : ℕ} {a b : Fin n → V} {mid : Fin n → List V}
    {G : SimpleGraph V} {E : Finset (Sym2 V)} (hG : G.edgeSet ⊆ (E : Set (Sym2 V)))
    (hp : ∀ i, RouteBatch.PathOK G (b i) (a i) L (mid i)) (hn : (routeEdges a b mid).Nodup) :
    (↑(routeEdges a b mid) : Multiset (Sym2 V)) ≤ E.val := by
  apply (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hn)).mpr
  intro e he
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp he)
  obtain ⟨q, _, _, _, hq⟩ := (hp i).exists_walk
  exact hG (q.edges_subset_edgeSet (hq.symm ▸ hi))

variable [DecidableEq V] {U S B : Finset V} {D : Finset (Sym2 V)}
variable (w : FragsOn U D) (a b : Fin w.frags.length → V) (mid : Fin w.frags.length → List V)

/-- The two reserved entry occurrences per fragment, in fragment order. -/
def entryEdges : List (Sym2 V) :=
  (List.finRange w.frags.length).flatMap fun i ↦ [s(w.frags[i].src,a i), s(w.frags[i].dst,b i)]

/-- The actual circuit list, indexed in the original fragment order. -/
def cycles : List (List V) :=
  (List.finRange w.frags.length).map fun i ↦ w.frags[i].closeSeq (a i) (b i) (mid i)

@[simp] theorem length_cycles : (cycles w a b mid).length = w.frags.length := by simp [cycles]

omit [DecidableEq V] in
private theorem mem_pool {x y v : V} {t : List V} (hx : x ∈ B) (hy : y ∈ B)
    (ht : ∀ u ∈ t, u ∈ B) (hv : v ∈ x :: (t ++ [y])) : v ∈ B := by
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | hv | rfl
  · exact hx
  · exact ht _ hv
  · exact hy

/-- Every element of the specified list is in fact a circuit, not just `Legal`. -/
theorem cycleSeq_of_mem_cycles (hU : U ⊆ S \ B) (ha : ∀ i, a i ∈ B) (hb : ∀ i, b i ∈ B)
    (hm : ∀ i, ∀ v ∈ mid i, v ∈ B) (hsimple : ∀ i, (b i :: (mid i ++ [a i])).Nodup) :
    ∀ c ∈ cycles w a b mid, CycleSeq c := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  have hf : w.frags[i] ∈ w.frags := List.get_mem _ _
  apply Frag.cycleSeq_closeSeq _ (w.simple _ hf) (hsimple i)
  exact List.disjoint_left.mpr fun v hd hr ↦
    (mem_sdiff.mp (hU (w.onVertices _ hf v hd))).2 (mem_pool (hb i) (ha i) (hm i) hr)

/-- A pointwise three-term multiset identity sums over any ordered list of indices. -/
private theorem flatMap_three {ι α : Type*} (j : List ι) {f d e r : ι → List α}
    (h : ∀ i, (↑(f i) : Multiset α) = ↑(d i) + ↑(e i) + ↑(r i)) :
    (↑(j.flatMap f) : Multiset α) = ↑(j.flatMap d) + ↑(j.flatMap e) + ↑(j.flatMap r) := by
  induction j with
  | nil => simp
  | cons i j ih =>
    simp only [List.flatMap_cons, ← Multiset.coe_add]
    rw [h i, ih]
    ac_rfl

/-- Exact edge multiset of the explicit witness list, before using either budget. -/
theorem links_cycles : (↑((cycles w a b mid).flatMap links) : Multiset (Sym2 V)) =
    D.val + ↑(entryEdges w a b) + ↑(routeEdges a b mid) := by
  have hd : (List.finRange w.frags.length).flatMap (fun i ↦ links w.frags[i].seq) =
      w.frags.flatMap (fun p ↦ links p.seq) :=
    (List.flatMap_map w.frags.get (fun p ↦ links p.seq) _).symm.trans
      (congrArg (List.flatMap fun p ↦ links p.seq) (List.map_get_finRange w.frags))
  rw [cycles, List.flatMap_map, ← w.edge_eq, ← hd]
  exact flatMap_three _ fun i ↦ w.frags[i].links_closeSeq (a i) (b i) (mid i)

end CloseLayer

open CloseLayer

variable [DecidableEq V] {S U B : Finset V} {D Q E : Finset (Sym2 V)}

/-- Close an entire layer using exactly the given entry and route occurrences. The
route budget may also be obtained using `CloseLayer.routeEdges_le_of_nodup`.
No disjointness *between* edge budgets is assumed. -/
theorem closeLayer (w : FragsOn U D) {a b : Fin w.frags.length → V}
    {mid : Fin w.frags.length → List V} {G : SimpleGraph V} {L : ℕ}
    (hU : U ⊆ S \ B) (ha : ∀ i, a i ∈ B) (hb : ∀ i, b i ∈ B)
    (hentry : (↑(entryEdges w a b) : Multiset (Sym2 V)) ≤ Q.val)
    (hp : ∀ i, RouteBatch.PathOK G (b i) (a i) L (mid i)) (hm : ∀ i, ∀ v ∈ mid i, v ∈ B)
    (hroute : (↑(routeEdges a b mid) : Multiset (Sym2 V)) ≤ E.val) :
    ∃ Ures ⊆ Q, ∃ Uroute ⊆ inner E B,
      Ures.val = ↑(entryEdges w a b) ∧ Uroute.val = ↑(routeEdges a b mid) ∧
      Part (D.val + Ures.val + Uroute.val) S.card := by
  let Ures : Finset (Sym2 V) := ⟨_, Multiset.nodup_of_le hentry Q.nodup⟩
  let Uroute : Finset (Sym2 V) := ⟨_, Multiset.nodup_of_le hroute E.nodup⟩
  have hsub : Uroute ⊆ E := val_le_iff.mp hroute
  refine ⟨Ures, val_le_iff.mp hentry, Uroute, ?_, rfl, rfl, cycles w a b mid, ?_,
    links_cycles w a b mid, ?_⟩
  · intro e he
    refine mem_filter.mpr ⟨hsub he, ?_⟩
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (show e ∈ routeEdges a b mid from he)
    obtain ⟨q, _, _, hs, hq⟩ := (hp i).exists_walk
    intro v hv
    exact mem_pool (hb i) (ha i) (hm i) (hs ▸ Walk.mem_support_of_mem_edges
      (p := q) (hq.symm ▸ hi) (Sym2.mem_toFinset.mp hv))
  · intro c hc
    exact Or.inr (cycleSeq_of_mem_cycles w a b mid hU ha hb hm (fun i ↦ (hp i).simple) c hc)
  · rw [length_cycles]
    exact w.length_le.trans (card_le_card (hU.trans sdiff_subset))

end EG.Rich
