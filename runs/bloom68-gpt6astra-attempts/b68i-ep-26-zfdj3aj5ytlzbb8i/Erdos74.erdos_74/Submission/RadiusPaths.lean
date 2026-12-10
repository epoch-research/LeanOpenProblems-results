import Submission.Radius

/-!
# Counting path runs separated by extra edges

A simple path with at most `d` edges outside a graph whose simple paths all have
length at most `K` has length plus one at most `(d + 1) * (K + 1)`. The proof
splits at the first outside edge, and uses edge-nodup to pass from occurrences
to the cardinality of the set of extra edges.
-/

namespace Erdos74Radius

open Finset SimpleGraph

/-- A walk either lies in `B`, or has an initial `B`-run followed by its first
edge outside `B` and the remaining walk. -/
lemma walk_good_prefix_or_split {V : Type*} {F : SimpleGraph V}
    (B : SimpleGraph V) {u v : V} (p : F.Walk u v) :
    (∀ e ∈ p.edges, e ∈ B.edgeSet) ∨
      ∃ (x y : V) (q : F.Walk u x) (h : F.Adj x y) (s : F.Walk y v),
        p = q.append (SimpleGraph.Walk.cons h s) ∧
        (∀ e ∈ q.edges, e ∈ B.edgeSet) ∧ s(x, y) ∉ B.edgeSet := by
  classical
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons u w v h p ih =>
      by_cases he : s(u, w) ∈ B.edgeSet
      · rcases ih with hg | ⟨x, y, q, hxy, s, hp, hq, hbad⟩
        · exact Or.inl (by simpa only [SimpleGraph.Walk.edges_cons,
            List.mem_cons, forall_eq_or_imp] using And.intro he hg)
        · refine Or.inr ⟨x, y, SimpleGraph.Walk.cons h q, hxy, s, ?_, ?_, hbad⟩
          · simp only [hp, SimpleGraph.Walk.cons_append]
          · simpa only [SimpleGraph.Walk.edges_cons, List.mem_cons,
              forall_eq_or_imp] using And.intro he hq
      · exact Or.inr ⟨u, w, SimpleGraph.Walk.nil, h, p, rfl, by simp, he⟩

/-- The run bound, counting occurrences of edges outside `B`. This version
needs no finiteness assumption on the vertex type. -/
lemma path_length_le_count_outside {V : Type*} {F B : SimpleGraph V}
    [DecidablePred (· ∈ B.edgeSet)] (K : ℕ)
    (hB : ∀ {x y : V} (q : B.Walk x y), q.IsPath → q.length ≤ K)
    {u v : V} (p : F.Walk u v) (hp : p.IsPath) :
    p.length + 1 ≤
      (p.edges.countP (fun e => decide (e ∉ B.edgeSet)) + 1) * (K + 1) := by
  classical
  let bad : Sym2 V → Bool := fun e => decide (e ∉ B.edgeSet)
  have hgood {x y : V} (q : F.Walk x y) (hq : q.IsPath)
      (he : ∀ e ∈ q.edges, e ∈ B.edgeSet) : q.length ≤ K := by
    simpa only [SimpleGraph.Walk.length_transfer] using
      hB (q.transfer B he) (hq.transfer he)
  have hmain : ∀ n : ℕ, ∀ {x y : V} (q : F.Walk x y),
      q.length = n → q.IsPath →
      q.length + 1 ≤ (q.edges.countP bad + 1) * (K + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro x y q hlen hq
        rcases walk_good_prefix_or_split B q with hg | ⟨a, b, q₁, hab, q₂, heq, hg, hb⟩
        · have hqK := hgood q hq hg
          have hcount : q.edges.countP bad = 0 := by
            apply List.countP_eq_zero.mpr
            intro e he
            simp [bad, hg e he]
          simp only [hcount, zero_add, one_mul]
          omega
        · have hpath : (q₁.append (SimpleGraph.Walk.cons hab q₂)).IsPath := heq ▸ hq
          have hq₁ : q₁.IsPath := hpath.of_append_left
          have hq₂ : q₂.IsPath := hpath.of_append_right.of_cons
          have hlength : q.length = q₁.length + (q₂.length + 1) := by
            simp only [heq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
          have hq₁K := hgood q₁ hq₁ hg
          have hi := ih q₂.length (by omega) q₂ rfl hq₂
          have hcount₁ : q₁.edges.countP bad = 0 := by
            apply List.countP_eq_zero.mpr
            intro e he
            simp [bad, hg e he]
          have hcount : q.edges.countP bad = q₂.edges.countP bad + 1 := by
            simp only [heq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
              List.countP_append, List.countP_cons, hcount₁]
            simp [bad, hb]
          rw [hcount, hlength]
          nlinarith
  exact hmain p.length p rfl hp

/-- A simple path uses each outside edge at most once, so the number of runs
is controlled by the global extra-edge set. -/
theorem path_length_le_of_bounded_subgraph_paths {V : Type*} [Fintype V]
    [DecidableEq V] {F B : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel B.Adj]
    (K : ℕ) (hB : ∀ {x y : V} (q : B.Walk x y), q.IsPath → q.length ≤ K)
    {u v : V} (p : F.Walk u v) (hp : p.IsPath) :
    p.length + 1 ≤ ((F.edgeFinset \ B.edgeFinset).card + 1) * (K + 1) := by
  classical
  have hcount : p.edges.countP (fun e => decide (e ∉ B.edgeSet)) ≤
      (F.edgeFinset \ B.edgeFinset).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _)]
    apply Finset.card_le_card
    intro e he
    obtain ⟨hem, heb⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet hem)
    · simpa only [SimpleGraph.mem_edgeFinset, decide_eq_true_eq] using heb
  exact (path_length_le_count_outside K hB p hp).trans
    (Nat.mul_le_mul_right (K + 1) (Nat.add_le_add_right hcount 1))

/-- After deleting `D` from a height-`R` tree, every simple path in an acyclic
extension of the surviving forest has length plus one at most
`(D.card + 1) * (2 * R + 1)`. -/
theorem forest_path_length_le_faults {V : Type*} [Fintype V]
    [DecidableEq V] {F T G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel T.Adj]
    (hG : G.Connected) (hFG : F ≤ G) (hF : F.IsAcyclic) (hT : T.IsTree)
    (r : V) (R : ℕ) (hR : ∀ v, T.dist r v ≤ R)
    (D : Finset (Sym2 V)) (hTF : T.deleteEdges D ≤ F)
    {u v : V} (p : F.Walk u v) (hp : p.IsPath) :
    p.length + 1 ≤ (D.card + 1) * (2 * R + 1) := by
  classical
  have hB : ∀ {x y : V} (q : (T.deleteEdges D).Walk x y),
      q.IsPath → q.length ≤ 2 * R := by
    intro x y q hq
    let he : ∀ e ∈ q.edges, e ∈ T.edgeSet :=
      fun e hem => (SimpleGraph.edgeSet_mono (T.deleteEdges_le D)) (q.edges_subset_edgeSet hem)
    simpa only [SimpleGraph.Walk.length_transfer] using
      tree_path_length_le hT r R hR (q.transfer T he) (hq.transfer he)
  have hpath := path_length_le_of_bounded_subgraph_paths (2 * R) hB p hp
  have hcount := forest_extra_edges_le_faults hG hFG hF hT D hTF
  exact hpath.trans (Nat.mul_le_mul_right (2 * R + 1) (Nat.add_le_add_right hcount 1))

end Erdos74Radius
