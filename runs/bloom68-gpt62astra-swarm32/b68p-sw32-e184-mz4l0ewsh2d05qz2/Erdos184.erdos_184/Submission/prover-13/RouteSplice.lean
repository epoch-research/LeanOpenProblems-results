import FormalConjecturesUtil

/-!
# Assembling routed paths into a simple cycle packing

A routed path consists of within-block walks separated by single proxy edges.
Only containment of its vertex and edge supports matters, so the blocks do not
have to be distinct: erasing loops in the aggregate return walk suffices.
-/
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Join the within-block walks using the crossing (proxy) edges. There is one more
within-block walk than crossing edges, so this includes the case of a single block. -/
lemma join_block_walks {k : ℕ} (a b : Fin (k+1) → V) (seg : ∀ i, G.Walk (a i) (b i))
    (hop : ∀ j : Fin k, G.Adj (b j.castSucc) (a j.succ)) :
    ∃ q : G.Walk (a 0) (b (Fin.last k)),
      (∀ z ∈ q.support, ∃ i, z ∈ (seg i).support) ∧
      (∀ e ∈ q.edgeSet, (∃ i, e ∈ (seg i).edgeSet) ∨
        (∃ j : Fin k, e = s(b j.castSucc, a j.succ))) := by
  induction k with
  | zero =>
    refine ⟨seg 0, fun z hz => ⟨0,hz⟩, fun e he => .inl ⟨0,he⟩⟩
  | succ k ih =>
    obtain ⟨r,hrv,hre⟩ := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => seg i.succ) (fun j => hop j.succ)
    refine ⟨(seg 0).append (r.cons (hop 0)), ?_, ?_⟩
    · intro z hz
      rcases Walk.mem_support_append_iff _ _ |>.mp hz with h0 | h0
      · exact ⟨0,h0⟩
      · rcases List.mem_cons.mp h0 with h | h
        · subst z; exact ⟨0, (seg 0).end_mem_support⟩
        · obtain ⟨i,hi⟩ := hrv z h
          exact ⟨i.succ,hi⟩
    · intro e he
      rw [Walk.edgeSet_append] at he
      rcases he with h0 | h0
      · exact .inl ⟨0,h0⟩
      · change e ∈ _ :: r.edges at h0
        rcases List.mem_cons.mp h0 with h | h
        · exact .inr ⟨0,h⟩
        · rcases hre e h with ⟨i,hi⟩ | ⟨j,hj⟩
          · exact .inl ⟨i.succ,hi⟩
          · exact .inr ⟨j.succ,hj⟩

private lemma path_not_mem_tail_start {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- Close a simple path of at least two edges using an arbitrary walk with interior away
from it. Edges on the arm `p` are kept; edges on `q` may be discarded by loop erasure.
The two inputs are presented in the same orientation. -/
lemma close_routed_path [DecidableEq V] {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hlen : 1 < p.length)
    (hsep : ∀ z ∈ p.support, z ∈ q.support → z = u ∨ z = v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ p.edgeSet ⊆ c.edgeSet ∧ c.edgeSet ⊆ p.edgeSet ∪ q.edgeSet := by
  let r := q.bypass.reverse
  have hr : r.IsPath := (Walk.isPath_reverse_iff _).mpr q.bypass_isPath
  have hdis : p.support.tail.Disjoint r.support.tail := by
    intro z hz hzr
    have hpz := p.mem_support_iff.mpr (.inr hz)
    have hrz := r.mem_support_iff.mpr (.inr hzr)
    have hqz : z ∈ q.support := q.support_bypass_subset_support (by simpa [r] using hrz)
    rcases hsep z hpz hqz with rfl | rfl
    · exact path_not_mem_tail_start hp hz
    · exact path_not_mem_tail_start hr hzr
  refine ⟨p.append r, hp.isCycle_append hr hdis (Or.inl hlen), ?_, ?_⟩
  · rw [Walk.edgeSet_append]; exact Set.subset_union_left
  · rw [Walk.edgeSet_append]
    refine Set.union_subset_union_right _ ?_
    rw [show r.edgeSet = q.bypass.edgeSet from q.bypass.edgeSet_reverse]
    exact q.edges_bypass_subset_edges

/-- Package a group of routes, omitting paths of length at most one. Each non-short path
is covered by a cycle. The cycles are edge-disjoint, and all edges used are source or
connector edges. The omitted short paths have at most one edge per path. -/
lemma routed_path_packing [Fintype V] [DecidableEq V] {I : Type*} [Fintype I]
    (u v : I → V) (p : ∀ i, G.Walk (u i) (v i)) (q : ∀ i, G.Walk (u i) (v i))
    (hp : ∀ i, (p i).IsPath)
    (hsep : ∀ i z, z ∈ (p i).support → z ∈ (q i).support → z = u i ∨ z = v i)
    (hd : Pairwise (fun i j => Disjoint ((p i).edgeSet ∪ (q i).edgeSet)
                                            ((p j).edgeSet ∪ (q j).edgeSet))) :
    ∃ (D : Finset G.Subgraph) (S : Finset (Sym2 V)),
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      D.card + S.card ≤ Fintype.card I ∧
      (∀ i, (p i).edgeSet ⊆ (⋃ H ∈ D, H.edgeSet) ∪ S) ∧
      (∀ e ∈ S, ∃ i, (p i).length ≤ 1 ∧ e ∈ (p i).edgeSet) ∧
      (∀ H ∈ D, ∃ i, (p i).edgeSet ⊆ H.edgeSet ∧ H.edgeSet ⊆ (p i).edgeSet ∪ (q i).edgeSet) := by
  classical
  let L := univ.filter (fun i : I => 1 < (p i).length)
  let K := univ \ L
  have len (i : L) : 1 < (p i).length := (mem_filter.mp i.prop).2
  choose c hc hpinc hinc using fun i : L => close_routed_path (p i.val) (q i.val) (hp i) (len i) (hsep i)
  let H := fun i : L => (c i).toSubgraph
  let D := univ.image H
  let S := K.biUnion (fun i => (p i).edges.toFinset)
  have hK {i : I} (hi : i ∈ K) : (p i).length ≤ 1 := by
    simpa [K, L] using hi
  have hDS (i : L) : (H i).edgeSet = (c i).edgeSet := Walk.edgeSet_toSubgraph _
  refine ⟨D, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    refine ⟨(c i).toSubgraph_connected, fun w => ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree]
    have hw := (hc i).ncard_neighborSet_toSubgraph_eq_two ((c i).mem_verts_toSubgraph.mp w.property)
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hw
  · intro T hT U hU hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    obtain ⟨j,_,rfl⟩ := mem_image.mp hU
    change Disjoint (H i).edgeSet (H j).edgeSet
    rw [hDS,hDS]
    exact (hd (fun hij => hne (congrArg H (Subtype.ext hij)))).mono (hinc i) (hinc j)
  · have hD : D.card ≤ L.card := by simpa [D] using card_image_le (s := (univ : Finset L)) (f := H)
    have hS : S.card ≤ K.card := calc
      S.card ≤ ∑ i ∈ K, (p i).edges.toFinset.card := card_biUnion_le
      _ ≤ ∑ _ ∈ K, 1 := sum_le_sum <| fun i hi => by
        exact (List.toFinset_card_le (l := (p i).edges)).trans (by simpa using hK hi)
      _ = K.card := by simp
    calc
      D.card + S.card ≤ L.card + K.card := Nat.add_le_add hD hS
      _ = Fintype.card I := by simp [K, Nat.add_comm L.card, card_sdiff_of_subset (subset_univ L), card_le_univ L]
  · intro i e he
    by_cases hi : i ∈ L
    · let x : L := ⟨i,hi⟩
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨H x, mem_image_of_mem _ (mem_univ x), (hDS x).symm ▸ hpinc x he⟩)
    · exact .inr <| mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,List.mem_toFinset.mpr he⟩
  · intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact ⟨i,hK hi,List.mem_toFinset.mp he⟩
  · intro T hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    exact ⟨i,(hDS i).symm ▸ hpinc i, (hDS i).symm ▸ hinc i⟩

end Erdos184Aux
