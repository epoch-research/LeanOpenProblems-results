import FormalConjecturesUtil

/-!
# Bounded transversals for short odd walks

If no global deletion set works, branching on the edges of a short odd walk produces a
bounded vertex set on which no local deletion set works either.
-/

namespace Erdos74

open _root_.SimpleGraph

/-- Vertex budget for a branching tree: one short walk at the root and, if a deletion
is available, one subtree for each of its distinct edges. -/
def hitCost (k L : ℕ) : ℕ :=
  match k with
  | 0 => L + 1
  | j + 1 => L + 1 + L * hitCost j L

private def HasTransversal {V : Type*} (G : SimpleGraph V) (k L : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ k ∧
    ∀ (x : V) (p : (G.deleteEdges (F : Set (Sym2 V))).Walk x x), p.length ≤ L → Even p.length

private lemma badWalk {V : Type*} {G : SimpleGraph V} {k L : ℕ}
    (hn : ¬ HasTransversal G k L) :
    ∃ (x : V) (p : G.Walk x x), p.length ≤ L ∧ ¬ Even p.length := by
  by_contra! good
  apply hn
  refine ⟨∅, by simp, ?_⟩
  rw [Finset.coe_empty, deleteEdges_empty]
  exact good

private lemma noTransversal_delete {V : Type*} {G : SimpleGraph V} {k L : ℕ}
    (hn : ¬ HasTransversal G (k + 1) L) (e : Sym2 V) :
    ¬ HasTransversal (G.deleteEdges {e}) k L := by
  classical
  rintro ⟨F, hF, heven⟩
  apply hn
  refine ⟨insert e F, (Finset.card_insert_le e F).trans (Nat.add_le_add_right hF 1), ?_⟩
  rw [Finset.coe_insert, ← Set.singleton_union, ← deleteEdges_deleteEdges]
  exact heven

/-- A local repair must delete an edge of every odd loop supported on its vertex set. -/
private lemma mustHit {V : Type*} {G : SimpleGraph V} {x : V} (p : G.Walk x x)
    (hp : ¬ Even p.length) {s : Set V} {F : Finset (Sym2 V)}
    (hs : ∀ v ∈ p.support, v ∈ s)
    (hc : ((G.deleteEdges (F : Set (Sym2 V))).induce s).Colorable 2) :
    ∃ e ∈ p.edges, e ∈ F := by
  by_contra! avoid
  let q := p.toDeleteEdges (F : Set (Sym2 V)) avoid
  have hq : ∀ v ∈ q.support, v ∈ s := by
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer] using hs
  have heven := two_colorable_iff_forall_loop_even.mp hc _ (q.induce s hq)
  have hlen := congrArg Walk.length (q.map_induce hq)
  rw [Walk.length_map] at hlen
  rw [hlen] at heven
  have hqlen : q.length = p.length := p.length_transfer _
  exact hp (hqlen ▸ heven)

private lemma finiteObstruction {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (hn : ¬ HasTransversal G k L) :
    ∃ s : Finset V, s.card ≤ hitCost k L ∧ ∀ F : Finset (Sym2 V), F.card ≤ k →
      ¬ ((G.deleteEdges (F : Set (Sym2 V))).induce (s : Set V)).Colorable 2 := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨x, p, hlen, hodd⟩ := badWalk hn
    refine ⟨p.support.toFinset, p.support.toFinset_card_le.trans ?_, ?_⟩
    · simpa only [Walk.length_support, hitCost] using Nat.succ_le_succ hlen
    · intro F hF hc
      obtain ⟨e, _, he⟩ := mustHit p hodd (fun v hv => List.mem_toFinset.mpr hv) hc
      exact (Nat.not_lt_of_ge hF) (Finset.card_pos.mpr ⟨e, he⟩)
  | succ k ih =>
    obtain ⟨x, p, hlen, hodd⟩ := badWalk hn
    have branch (e : Sym2 V) := ih (G.deleteEdges {e}) (noTransversal_delete hn e)
    choose S hcard hbad using branch
    let E := p.edges.toFinset
    refine ⟨p.support.toFinset ∪ E.biUnion S, ?_, ?_⟩
    · have hv : p.support.toFinset.card ≤ L + 1 := p.support.toFinset_card_le.trans
        (by simpa only [Walk.length_support] using Nat.succ_le_succ hlen)
      have he : E.card ≤ L := p.edges.toFinset_card_le.trans
        (by simpa only [Walk.length_edges] using hlen)
      have hbranches := Finset.card_biUnion_le_card_mul E S (hitCost k L) (fun e _ => hcard e)
      exact (Finset.card_union_le ..).trans
        (Nat.add_le_add hv (hbranches.trans (Nat.mul_le_mul_right _ he)))
    · intro F hF hc
      obtain ⟨e, hpe, heF⟩ := mustHit p hodd
        (fun v hv => Finset.mem_union_left _ (List.mem_toFinset.mpr hv)) hc
      -- Spend the deletion of `e` at the root; all other deletions must repair its branch.
      apply hbad e (F.erase e) (by rw [Finset.card_erase_of_mem heF]; omega)
      rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert, Finset.insert_erase heF]
      apply hc.of_hom
      refine ((G.deleteEdges (F : Set (Sym2 V))).induceHomOfLE ?_).toHom
      intro v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hpe, hv⟩)

/-- Uniformly cheap local bipartite repairs give a single deletion set hitting all short
odd loops. -/
lemma shortTransversal {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (h : ∀ s : Finset V, s.card ≤ hitCost k L → ∃ F : Finset (Sym2 V), F.card ≤ k ∧
      ((G.deleteEdges (F : Set (Sym2 V))).induce (s : Set V)).Colorable 2) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧
      ∀ (x : V) (p : (G.deleteEdges (F : Set (Sym2 V))).Walk x x), p.length ≤ L → Even p.length := by
  by_contra hn
  obtain ⟨s, hsize, hbad⟩ := finiteObstruction G k L hn
  obtain ⟨F, hF, hc⟩ := h s hsize
  exact hbad F hF hc

end Erdos74
