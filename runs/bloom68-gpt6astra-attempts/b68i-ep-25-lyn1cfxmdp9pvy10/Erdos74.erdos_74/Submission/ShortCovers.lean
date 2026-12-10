import Submission.Basic

/-!
# Small bipartizations cover short odd walks

A bounded branching certificate is built from closed walks. At a node, choose a
walk and branch over its distinct edges; the branch at `e` only uses walks that
avoid `e`. The union of the supports has at most `shortCoverBound L k` vertices.
Thus, if fewer than `k` edges cannot cover the short odd walks, an induced
subgraph on that many vertices also cannot be made bipartite by fewer than `k`
edge deletions. No finiteness assumption on the ambient vertex type is needed.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The vertex bound for a depth-`k` branching certificate with walk length at most `L`. -/
def shortCoverBound (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => L + 1 + L * shortCoverBound L k

/-- A convenient geometric upper bound for the branching recurrence. -/
theorem shortCoverBound_add_two_le (L k : ℕ) (hL : 3 ≤ L) :
    shortCoverBound L k + 2 ≤ 2 * L ^ k := by
  induction k with
  | zero => simp [shortCoverBound]
  | succ k ih =>
    have hm := Nat.mul_le_mul_left L ih
    rw [shortCoverBound, pow_succ]
    nlinarith

/-- A finite support certificate for any family of closed walks of bounded length.

The conclusion says that restricting to this finite set of vertices still
leaves a walk avoiding every set of fewer than `k` edges. The family is allowed
to change in the induction: in the branch indexed by `e`, it is restricted to
walks avoiding `e`. -/
theorem walk_support_certificate (L k : ℕ)
    (P : ∀ v : V, G.Walk v v → Prop)
    (hlen : ∀ v w, P v w → w.length ≤ L)
    (hno : ∀ E : Finset (Sym2 V), E.card < k →
      ∃ v w, P v w ∧ ∀ e ∈ w.edges, e ∉ E) :
    ∃ S : Finset V, S.card ≤ shortCoverBound L k ∧
      ∀ E : Finset (Sym2 V), E.card < k →
        ∃ v w, P v w ∧ (∀ e ∈ w.edges, e ∉ E) ∧
          (∀ x ∈ w.support, x ∈ S) := by
  classical
  induction k generalizing P with
  | zero =>
    refine ⟨∅, by simp [shortCoverBound], ?_⟩
    intro E hE
    omega
  | succ k ih =>
    obtain ⟨v, w, hPw, _⟩ := hno ∅ (by simp)
    have hno' (e : Sym2 V) : ∀ E : Finset (Sym2 V), E.card < k →
        ∃ v w, (P v w ∧ e ∉ w.edges) ∧ ∀ f ∈ w.edges, f ∉ E := by
      intro E hE
      have hcard : (insert e E).card < k + 1 :=
        lt_of_le_of_lt (Finset.card_insert_le e E) (Nat.add_lt_add_right hE 1)
      obtain ⟨u, q, hPq, hq⟩ := hno (insert e E) hcard
      refine ⟨u, q, ⟨hPq, ?_⟩, ?_⟩
      · intro he
        exact hq e he (Finset.mem_insert_self e E)
      · intro f hf hfE
        exact hq f hf (Finset.mem_insert_of_mem hfE)
    have hchild := fun e : Sym2 V =>
      ih (fun v w => P v w ∧ e ∉ w.edges)
        (fun v w hw => hlen v w hw.1) (hno' e)
    choose S hS hsurvive using hchild
    refine ⟨w.support.toFinset ∪ w.edges.toFinset.biUnion S, ?_, ?_⟩
    · have hvcard : w.support.toFinset.card ≤ L + 1 := by
        calc
          w.support.toFinset.card ≤ w.support.length := List.toFinset_card_le _
          _ = w.length + 1 := w.length_support
          _ ≤ L + 1 := Nat.add_le_add_right (hlen v w hPw) 1
      have hecard : w.edges.toFinset.card ≤ L := by
        calc
          w.edges.toFinset.card ≤ w.edges.length := List.toFinset_card_le _
          _ = w.length := w.length_edges
          _ ≤ L := hlen v w hPw
      have hbranches : (w.edges.toFinset.biUnion S).card ≤
          w.edges.toFinset.card * shortCoverBound L k := by
        calc
          (w.edges.toFinset.biUnion S).card ≤
              ∑ e ∈ w.edges.toFinset, (S e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ w.edges.toFinset, shortCoverBound L k :=
            Finset.sum_le_sum (fun e _ => hS e)
          _ = w.edges.toFinset.card * shortCoverBound L k := by simp
      calc
        (w.support.toFinset ∪ w.edges.toFinset.biUnion S).card ≤
            w.support.toFinset.card + (w.edges.toFinset.biUnion S).card :=
          Finset.card_union_le _ _
        _ ≤ (L + 1) + w.edges.toFinset.card * shortCoverBound L k :=
          Nat.add_le_add hvcard hbranches
        _ ≤ (L + 1) + L * shortCoverBound L k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hecard) _
        _ = shortCoverBound L (k + 1) := rfl
    · intro E hE
      by_cases hw : ∀ e ∈ w.edges, e ∉ E
      · refine ⟨v, w, hPw, hw, ?_⟩
        intro x hx
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
      · push Not at hw
        obtain ⟨e, hew, heE⟩ := hw
        have herase : (E.erase e).card < k := by
          have := Finset.card_erase_add_one heE
          omega
        obtain ⟨u, q, ⟨hPq, hqe⟩, hqE, hqS⟩ := hsurvive e (E.erase e) herase
        refine ⟨u, q, hPq, ?_, ?_⟩
        · intro f hf hfE
          by_cases hfe : f = e
          · subst f
            exact hqe hf
          · exact hqE f hf (Finset.mem_erase.mpr ⟨hfe, hfE⟩)
        · intro x hx
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hew, hqS x hx⟩)

/-- Every closed walk contained in a bipartite subgraph has even length. -/
private theorem even_length_of_bipartite_subgraph {v : V} (w : G.Walk v v)
    {A : G.Subgraph} (hw : w.toSubgraph ≤ A) (hA : A.coe.IsBipartite) :
    Even w.length := by
  obtain ⟨c⟩ := hA
  let c' : A.coe.Coloring Bool := recolorOfEquiv A.coe finTwoEquiv c
  let q := w.mapToSubgraph.map (Subgraph.inclusion hw)
  have hq : Even q.length := (c'.even_length_iff_congr q).mpr Iff.rfl
  have hlen : w.mapToSubgraph.length = w.length :=
    (Walk.length_map w.toSubgraph.hom w.mapToSubgraph).symm.trans
      (congrArg (fun p : G.Walk v v => p.length) w.map_mapToSubgraph_hom)
  simpa only [q, Walk.length_map, hlen] using hq

/-- A counterexample after edge deletion gives an odd walk in the original graph
whose edges all avoid the deleted finite set. -/
private theorem exists_short_odd_walk_avoiding (L : ℕ) (E : Finset (Sym2 V))
    (h : ¬ ShortOddFree (G.deleteEdges (E : Set (Sym2 V))) L) :
    ∃ (v : V) (w : G.Walk v v), (w.length ≤ L ∧ ¬ Even w.length) ∧
      ∀ e ∈ w.edges, e ∉ E := by
  classical
  simp only [ShortOddFree, not_forall] at h
  obtain ⟨v, w, hlen, hodd⟩ := h
  refine ⟨v, w.mapLe (deleteEdges_le (E : Set (Sym2 V))), ⟨?_, ?_⟩, ?_⟩
  · simpa only [Walk.length_mapLe] using hlen
  · simpa only [Walk.length_mapLe] using hodd
  · intro e he
    rw [Walk.edges_mapLe_eq_edges] at he
    have hemem := w.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at hemem
    exact hemem.2

/-- Finite vertex sets give finite edge sets, also for subgraphs of infinite graphs. -/
private theorem finite_edges_of_finite_verts (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite := by
  classical
  let : Fintype A.verts := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

/-- If fewer than `k` edges do not cover all odd closed walks of length at most `L`,
there is a finite subgraph of bounded order requiring at least `k` edge deletions
to become bipartite. -/
theorem short_walk_obstruction (L k : ℕ)
    (hno : ¬ ∃ E : Finset (Sym2 V), E.card < k ∧
      ShortOddFree (G.deleteEdges (E : Set (Sym2 V))) L) :
    ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard ≤ shortCoverBound L k ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.ncard < k →
        ¬ (A.deleteEdges E).coe.IsBipartite := by
  classical
  have hwalks : ∀ E : Finset (Sym2 V), E.card < k →
      ∃ (v : V) (w : G.Walk v v), (w.length ≤ L ∧ ¬ Even w.length) ∧
        ∀ e ∈ w.edges, e ∉ E := by
    intro E hE
    exact exists_short_odd_walk_avoiding L E (fun hs => hno ⟨E, hE, hs⟩)
  obtain ⟨S, hScard, hS⟩ := walk_support_certificate L k
    (fun _ w => w.length ≤ L ∧ ¬ Even w.length) (fun _ _ hw => hw.1) hwalks
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hAfin : A.verts.Finite := S.finite_toSet
  refine ⟨A, hAfin, ?_, ?_⟩
  · simpa only [A, Subgraph.induce_verts, Set.ncard_coe_finset] using hScard
  · intro E hEA hE hB
    have hEf : E.Finite := (finite_edges_of_finite_verts A hAfin).subset hEA
    have hEcard : hEf.toFinset.card < k := by
      rwa [← Set.ncard_eq_toFinset_card E hEf]
    obtain ⟨v, w, ⟨_, hodd⟩, hwE, hwS⟩ := hS hEf.toFinset hEcard
    apply hodd
    apply even_length_of_bipartite_subgraph w (A := A.deleteEdges E) _ hB
    constructor
    · intro x hx
      exact hwS x (w.mem_verts_toSubgraph.mp hx)
    · intro x y hxy
      change (x ∈ S ∧ y ∈ S ∧ G.Adj x y) ∧ s(x, y) ∉ E
      refine ⟨⟨hwS x (Walk.mem_support_of_adj_toSubgraph hxy),
        hwS y (Walk.mem_support_of_adj_toSubgraph hxy.symm),
        w.toSubgraph.adj_sub hxy⟩, ?_⟩
      intro he
      exact hwE s(x, y) (Walk.adj_toSubgraph_iff_mem_edges.mp hxy)
        (hEf.mem_toFinset.mpr he)

/-- The certificate fits within the size tested by `SmallBipartizations`. -/
theorem shortCoverBound_le_small (k : ℕ) (hk : 0 < k) :
    shortCoverBound (2 ^ (8 * k)) k ≤ 2 ^ (16 * k ^ 2) := by
  have hL : 3 ≤ 2 ^ (8 * k) := by
    calc
      3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    shortCoverBound (2 ^ (8 * k)) k ≤ 2 * (2 ^ (8 * k)) ^ k :=
      (Nat.le_add_right _ 2).trans (shortCoverBound_add_two_le _ _ hL)
    _ = 2 ^ (8 * k * k + 1) := by rw [← pow_mul, pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ (16 * k ^ 2) := by
      apply Nat.pow_le_pow_right (by decide)
      have hkk : 0 < k * k := Nat.mul_pos hk hk
      nlinarith [hkk]

/-- The local bipartization condition yields fewer than `k` edges covering all
odd closed walks of length at most `2 ^ (8 * k)`. -/
theorem short_covers_of_small (h : SmallBipartizations G) (k : ℕ) (hk : 0 < k) :
    ∃ E : Finset (Sym2 V), E.card < k ∧
      ShortOddFree (G.deleteEdges (E : Set _)) (2 ^ (8 * k)) := by
  classical
  by_contra hno
  obtain ⟨A, hAfin, hAcard, hA⟩ := short_walk_obstruction (2 ^ (8 * k)) k hno
  obtain ⟨E, hEA, hEcard, hB⟩ :=
    h k hk A hAfin (hAcard.trans (shortCoverBound_le_small k hk))
  exact hA E hEA hEcard hB

end Erdos74Proof
