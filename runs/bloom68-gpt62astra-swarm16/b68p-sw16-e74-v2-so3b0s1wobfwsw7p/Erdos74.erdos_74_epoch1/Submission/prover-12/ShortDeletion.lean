import FormalConjecturesUtil

/-! # From local deletion bounds to large odd girth after a global deletion

A finite search tree gives a certificate: if `k` deletions don't suffice to
remove all odd closed walks of length at most `L`, there is already a small
induced subgraph not made bipartite by `k` deletions.  To form a node of the
tree, choose a short odd walk; at least one of its edges must be deleted.
-/

namespace Erdos74
open SimpleGraph
variable {V : Type*}

private def ShortEven (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.length ≤ L → Even p.length

private def GoodDel (G : SimpleGraph V) (L k : ℕ) : Prop :=
  ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ShortEven (G.deleteEdges E) L

/-- In a bipartizable vertex set every odd walk requires one of its edges
among the deletions. -/
private theorem oddWalk_hit (G : SimpleGraph V) {v : V} (p : G.Walk v v)
    (hp : ¬Even p.length) (X : Finset V) (hx : ∀ x ∈ p.support, x ∈ X)
    (E : Finset (Sym2 V)) (he : ((G.deleteEdges E).induce (X : Set V)).IsBipartite) :
    ∃ e ∈ p.edges, e ∈ E := by
  by_contra! hn
  let w := p.toDeleteEdges E hn
  have hws : ∀ x ∈ w.support, x ∈ (X : Set V) := by simpa [w] using hx
  have hEven := two_colorable_iff_forall_loop_even.mp he _ (w.induce (X : Set V) hws)
  have hlen : (w.induce (X : Set V) hws).length = p.length := by
    rw [← Walk.length_map ((Embedding.induce _).toHom), Walk.map_induce]
    simp [w]
  exact hp (hlen ▸ hEven)

private theorem exists_bad_set (G : SimpleGraph V) (L k : ℕ) (hg : ¬GoodDel G L k) :
    ∃ X : Finset V, X.card ≤ (L+1)^(k+1) ∧
    ∀ E : Finset (Sym2 V), E.card ≤ k → ¬((G.deleteEdges E).induce (X : Set V)).IsBipartite := by
  classical
  have takeWalk (H : SimpleGraph V) (m : ℕ) (h : ¬GoodDel H L m) :
      ∃ v, ∃ p : H.Walk v v, p.length ≤ L ∧ ¬Even p.length := by
    have hn : ¬ShortEven H L := by
      intro hc
      exact h ⟨∅, by simp, by simpa [deleteEdges_empty] using hc⟩
    simpa [ShortEven] using hn
  induction k generalizing G with
  | zero =>
    obtain ⟨v,p,hl,ho⟩ := takeWalk G _ hg
    refine ⟨p.support.toFinset, ?_, ?_⟩
    · simpa using p.support.toFinset_card_le.trans
        (show p.support.length ≤ L+1 by simpa using Nat.succ_le_succ hl)
    · intro E hE he
      obtain ⟨e, _, heE⟩ := oddWalk_hit G p ho _ (by simp) _ he
      have : E = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [this] at heE
  | succ k ih =>
    obtain ⟨v,p,hl,ho⟩ := takeWalk G _ hg
    have noChild (e : Sym2 V) : ¬ GoodDel (G.deleteEdges {e}) L k := by
      rintro ⟨E, hE, h⟩
      apply hg
      refine ⟨insert e E, ?_, ?_⟩
      · exact Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ hE)
      · simpa [Set.singleton_union] using h
    choose X hX hbad using fun e => ih _ (noChild e)
    let B := p.edges.toFinset
    let S := p.support.toFinset ∪ B.biUnion X
    have hsup : p.support.toFinset.card ≤ L+1 := p.support.toFinset_card_le.trans
        (by simpa using Nat.succ_le_succ hl)
    have hB : B.card ≤ L := p.edges.toFinset_card_le.trans (by simpa using hl)
    have hrec : L+1 ≤ (L+1)^(k+1) := by
      simpa using Nat.pow_le_pow_right (show 0 < L+1 by omega) (show 1 ≤ k+1 by omega)
    refine ⟨S, ?_, ?_⟩
    · dsimp only [S]
      calc _ ≤ p.support.toFinset.card + (B.biUnion X).card := Finset.card_union_le _ _
           _ ≤ (L+1) + B.card * (L+1)^(k+1) := Nat.add_le_add hsup
               (Finset.card_biUnion_le_card_mul B X _ fun e _ => hX e)
           _ ≤ (L+1)^(k+1) + L * (L+1)^(k+1) := Nat.add_le_add hrec (Nat.mul_le_mul_right _ hB)
           _ = _ := by ring
    · intro E hE h
      obtain ⟨e,heP,heE⟩ := oddWalk_hit G p ho S (fun x hx => Finset.mem_union_left _
        (List.mem_toFinset.mpr hx)) E h
      have hle : (X e : Set V) ⊆ S := fun x hx => Finset.mem_union_right _ <|
        Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr heP, hx⟩
      have hrest := Colorable.of_hom ((G.deleteEdges E).induceHomOfLE hle).toHom h
      apply hbad e (E.erase e) (by rw [Finset.card_erase_of_mem heE]; omega)
      convert hrest using 1
      rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert, Finset.insert_erase heE]

theorem short_deletion_of_local (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ X : Finset V, X.card ≤ (L+1)^(k+1) → ∃ E : Finset (Sym2 V),
      E.card ≤ k ∧ ((G.deleteEdges E).induce (X : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ (x : V) (p : (G.deleteEdges E).Walk x x), p.length ≤ L → Even p.length := by
  change GoodDel G L k
  by_contra hn
  obtain ⟨X,hX,hb⟩ := exists_bad_set G L k hn
  obtain ⟨E,hE,he⟩ := h X hX
  exact hb E hE he

end Erdos74
