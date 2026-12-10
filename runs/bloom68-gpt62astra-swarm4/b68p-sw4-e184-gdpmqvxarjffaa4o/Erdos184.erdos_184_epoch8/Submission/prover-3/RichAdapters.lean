import Submission.RichDefs

/-!
# Adapters for routing through rich pools

Repackage path lists as fragments without changing their edges or endpoint occurrences.
Charge the rich routing oracle only for edges actually used by earlier requests,
and choose both pools' port reserves together so that they spend disjoint edges.
-/

namespace EG.Rich
open Finset SimpleGraph

variable {V : Type*}

private theorem exists_frags_seq (P : List (List V)) (h : ∀ p ∈ P, 2 ≤ p.length) :
    ∃ Q : List (Frag V), Q.map Frag.seq = P := by
  induction P with
  | nil => exact ⟨[], rfl⟩
  | cons p P ih =>
    obtain ⟨Q, hQ⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    cases p with
    | nil => simp at hp
    | cons x t =>
      have ht : t ≠ [] := by rintro rfl; simp at hp
      exact ⟨⟨x, t.dropLast, t.getLast ht⟩ :: Q, by
        simp only [List.map_cons, Frag.seq, List.dropLast_concat_getLast, hQ]⟩

private theorem ends_seq (p : Frag V) : p.seq.head?.toList ++ p.seq.getLast?.toList = p.stubs := by
  simp [Frag.seq, Frag.stubs, List.getLast?_cons]

/-- Convert the decomposition's multiset endpoint bound to a list bound, even when
its noncomputable count uses a different decidable equality from the caller. -/
theorem list_count_le_of_multiset_count_le {d : DecidableEq V} [DecidableEq V]
    {l : List V} {v : V} {k : ℕ} (h : @Multiset.count V d v (l : Multiset V) ≤ k) : l.count v ≤ k := by
  obtain rfl : d = ‹DecidableEq V› := Subsingleton.elim _ _
  simpa only [Multiset.coe_count] using h

variable [DecidableEq V]

/-- The list-level bounded-endpoint path decomposition gives a layer of fragments.
The hypotheses use only lists, so the adapter does not depend on the decomposition theorem. -/
theorem fragsOfLists {U : Finset V} {D : Finset (Sym2 V)} (P : List (List V))
    (hP : ∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length ∧ ∀ v ∈ p, v ∈ U)
    (he : (↑(P.flatMap links) : Multiset (Sym2 V)) = D.val) (hlen : P.length ≤ U.card)
    (hend : ∀ v, (P.flatMap fun p ↦ p.head?.toList ++ p.getLast?.toList).count v ≤ 2) :
    Nonempty (FragsOn U D) := by
  obtain ⟨Q, hQ⟩ := exists_frags_seq P fun p hp ↦ (hP p hp).2.1
  have hm (q : Frag V) (hq : q ∈ Q) : q.seq ∈ P := hQ ▸ List.mem_map_of_mem hq
  refine ⟨⟨Q, fun q hq ↦ (hP _ (hm q hq)).1, fun q hq ↦ (hP _ (hm q hq)).2.2, ?_, ?_, ?_⟩⟩
  · simpa only [← hQ, List.flatMap_map] using he
  · simpa only [← hQ, List.length_map] using hlen
  · intro v
    simpa only [← hQ, List.flatMap_map, ends_seq] using hend v

open RouteBatch

/-- Route unrelated requests in a single graph, with no prescribed vertex deletions.
The oracle is called with the actual used edge set and the actual saturation set:
it sees a total edge bound in addition to the vertex and incident-degree bounds. -/
theorem routeMany {I : Type*} (D : List I) (x y : I → V) (G : SimpleGraph V)
    (keep : I → List V → Prop) {m L Λ T z0 d0 : ℕ}
    (hm : D.length ≤ m) (hΛ : 0 < Λ) (hend : ∀ v, (ends x y D).count v ≤ T)
    (hz : m * L / Λ ≤ z0) (hd : 2 * Λ + T ≤ d0)
    (oracle : ∀ i ∈ D, ∀ (E : Finset (Sym2 V)) (F : Finset V),
      E.card ≤ m * L → F.card ≤ z0 → (∀ v, edgeDegree E v ≤ d0) →
      ∃ t : List V, PathOK G (x i) (y i) L t ∧ keep i t ∧
        Disjoint t.toFinset F ∧ Disjoint (edges x y (i, t)) E) :
    ∃ P : List (I × List V), Solution D x y (fun _ ↦ G) (fun _ ↦ ∅) keep (fun _ _ ↦ False) L Λ T P := by
  induction D using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp [interiors], hend⟩
  | append_singleton pre i ih =>
    have hm' : pre.length ≤ m := by simp at hm; omega
    have he' (v : V) : (ends x y pre).count v ≤ T := by
      have he := hend v
      simp only [ends, List.flatMap_append, List.count_append] at he
      exact (Nat.le_add_right ..).trans he
    obtain ⟨P, hP⟩ := ih hm' he' fun j hj ↦ oracle j (List.mem_append_left _ hj)
    have hc := Nat.mul_le_mul_right L hm'
    obtain ⟨t, ht, hk, hv, he⟩ := oracle i (by simp) _ _ (hP.usedEdges_card.trans hc)
      ((hP.saturated_card hΛ).trans ((Nat.div_le_div_right hc).trans hz))
      (fun v ↦ (hP.degree v).trans hd)
    refine ⟨_, hP.snoc hΛ ht hk ?_ he hend⟩
    simpa [blocked, past, List.filter_false] using hv

variable {S B : Finset V} {G : SimpleGraph V} {P : Finpartition S} {r T : ℕ}

/-- Reserve the two families simultaneously. Indexing the requests by `(x, pool)`
prevents even oppositely directed choices from spending the same unordered edge. -/
theorem choosePorts (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition S)
    (B0 B1 : Finset V) (hT : 0 < T)
    (h0 : ∀ x ∈ S \ B0, r + 2 * S.card * r / T + T + 2 * r ≤ degreeOn G (P.part x ∩ B0) x)
    (h1 : ∀ x ∈ S \ B1, r + 2 * S.card * r / T + T + 2 * r ≤ degreeOn G (P.part x ∩ B1) x) :
    ∃ (Q0 : Ports G P B0 r T) (Q1 : Ports G P B1 r T), Disjoint Q0.edges Q1.edges := by
  let B (j : Bool) := bif j then B1 else B0
  obtain ⟨R⟩ := choosePoolEntrances G S (univ : Finset Bool) B P.part (r := r) hT (by
    intro x hx j _ hout
    cases j with
    | false => simpa [B, Nat.mul_comm S.card 2] using h0 x (mem_sdiff.mpr ⟨hx, hout⟩)
    | true => simpa [B, Nat.mul_comm S.card 2] using h1 x (mem_sdiff.mpr ⟨hx, hout⟩))
  have req {x : V} {j : Bool} (hx : x ∈ S \ B j) : (x, j) ∈ poolRequests S univ B :=
    mem_poolRequests.mpr ⟨(mem_sdiff.mp hx).1, mem_univ _, (mem_sdiff.mp hx).2⟩
  let port (j : Bool) : Ports G P (B j) r T :=
    { outlets := fun x ↦ R.ends (x, j)
      card_eq := fun x hx ↦ R.card_eq (x, j) (req hx)
      enters := fun x hx y hy ↦ mem_filter.mp (R.sub (x, j) (req hx) hy)
      load_le := by
        intro y
        apply le_trans ?_ (R.load_le y)
        apply card_le_card_of_injOn (fun x : V ↦ (x, j))
        · intro x hx
          obtain ⟨hx, hy⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨req hx, hy⟩
        · intro x _ w _ he
          exact congrArg Prod.fst he }
  refine ⟨port false, port true, disjoint_left.mpr ?_⟩
  intro e h0e h1e
  obtain ⟨x, hx, hex⟩ := mem_biUnion.mp h0e
  obtain ⟨y, hy, hey⟩ := mem_biUnion.mp h1e
  exact disjoint_left.mp (R.disjoint (req (j := false) hx) (req (j := true) hy) (by simp)) hex hey

namespace Ports

variable (Q : Ports G P B r T)

theorem mem_edges {e : Sym2 V} : e ∈ Q.edges ↔ ∃ x ∈ S \ B, ∃ y ∈ Q.outlets x, s(x, y) = e := by
  simp only [edges, mem_biUnion, entranceStar, mem_image]

/-- The entire reserve, including unused outlets, can be paid for with this many singletons. -/
theorem edges_card_le : Q.edges.card ≤ r * S.card := calc
  _ ≤ ∑ x ∈ S \ B, (entranceStar x (Q.outlets x)).card := card_biUnion_le
  _ = (S \ B).card * r := sum_const_nat fun x hx ↦ (card_entranceStar ..).trans (Q.card_eq x hx)
  _ ≤ S.card * r := Nat.mul_le_mul_right r (card_le_card sdiff_subset)
  _ = _ := Nat.mul_comm ..

/-- Each reserved edge really occurs in the ambient graph. -/
theorem edges_subset_edgeSet : (Q.edges : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := Q.mem_edges.mp he
  exact G.mem_edgeSet.mpr (Q.enters x hx y hy).2

/-- If all ambient edges are available, so are all chosen entrances. -/
theorem edges_sub_actual {E : Finset (Sym2 V)} (hG : G.edgeSet ⊆ (E : Set (Sym2 V))) :
    Q.edges ⊆ E := fun _ he ↦ hG (Q.edges_subset_edgeSet he)

/-- In particular, building the graph from the actual edge finset needs no additional hypothesis. -/
theorem edges_sub_fromEdgeSet {E : Finset (Sym2 V)} (Q : Ports (fromEdgeSet (E : Set _)) P B r T) :
    Q.edges ⊆ E := Q.edges_sub_actual (by rw [edgeSet_fromEdgeSet]; exact Set.sdiff_subset)

/-- Orient a reserve edge from outside its own pool to inside. This is the crossing
witness used by the two-pool gluing lemma, even for an edge between the pools. -/
theorem edges_crossing (e : Sym2 V) (he : e ∈ Q.edges) : ∃ x ∉ B, ∃ y ∈ B, e = s(x, y) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Q.mem_edges.mp he
  exact ⟨x, (mem_sdiff.mp hx).2, y, (mem_inter.mp (Q.enters x hx y hy).1).2, rfl⟩

theorem edges_disjoint_inner (E : Finset (Sym2 V)) : Disjoint Q.edges (inner E B) := by
  refine disjoint_left.mpr fun e he hin ↦ ?_
  obtain ⟨x, hx, y, _, rfl⟩ := Q.edges_crossing e he
  exact hx ((mem_filter.mp hin).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)))

theorem edges_disjoint_inner_of_disjoint (E : Finset (Sym2 V)) {C : Finset V} (hBC : Disjoint B C) :
    Disjoint Q.edges (inner E C) := by
  refine disjoint_left.mpr fun e he hin ↦ ?_
  obtain ⟨x, _, y, hy, rfl⟩ := Q.edges_crossing e he
  exact disjoint_left.mp hBC hy ((mem_filter.mp hin).2 (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)))

end Ports
end EG.Rich
