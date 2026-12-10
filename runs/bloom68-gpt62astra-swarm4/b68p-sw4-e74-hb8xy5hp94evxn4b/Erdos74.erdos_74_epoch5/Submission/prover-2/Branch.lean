import FormalConjecturesUtil

/-!
# A bounded search for short odd walks

Branching on the edges of each odd walk gives a finite certificate for a lower
bound on the number of deletions needed to destroy all short odd walks.
-/

open SimpleGraph

namespace Erdos74

/-- Bound for the number of vertices in a certificate that no `k` edges
meet all the odd closed walks of length at most `L`. -/
def branchBound (L : ℕ) : ℕ → ℕ
  | 0 => L + 1
  | k+1 => L + 1 + L * branchBound L k

/-- A bounded branching search for a transversal. Each object `i` involves at
most `L` edges `F i` and can be presented on at most `L + 1` vertices `N i`.
If, after forbidding `P`, no `k` edges can meet all objects, this fact is
already witnessed inside a bounded set of vertices. -/
private theorem branch_certificate {I α V : Type*} (F : I → Finset α) (N : I → Finset V)
    (L : ℕ) (hF : ∀ i, (F i).card ≤ L) (hN : ∀ i, (N i).card ≤ L + 1)
    (k : ℕ) (P : Finset α)
    (noHit : ∀ X : Finset α, X.card ≤ k → ∃ i, ∀ e ∈ F i, e ∉ P ∧ e ∉ X) :
    ∃ S : Finset V, S.card ≤ branchBound L k ∧
      ∀ X : Finset α, X.card ≤ k → ∃ i, N i ⊆ S ∧ ∀ e ∈ F i, e ∉ P ∧ e ∉ X := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨i, hi⟩ := noHit ∅ (by simp)
    refine ⟨N i, hN i, ?_⟩
    intro X hX
    have hX' : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)
    subst X
    exact ⟨i, Finset.Subset.rfl, hi⟩
  | succ k ih =>
    obtain ⟨i₀, hi₀⟩ := noHit ∅ (by simp)
    have aux (a : α) := ih (insert a P) (by
      intro X hX
      obtain ⟨i, hi⟩ := noHit (insert a X) (le_trans (Finset.card_insert_le _ _) (by omega))
      refine ⟨i, fun e he ↦ ?_⟩
      have h := hi e he
      simp only [Finset.mem_insert, not_or] at h ⊢
      exact ⟨⟨h.2.1, h.1⟩, h.2.2⟩)
    choose S hS hW using aux
    let W := N i₀ ∪ (F i₀).biUnion S
    refine ⟨W, ?_, ?_⟩
    · calc W.card ≤ (N i₀).card + ((F i₀).biUnion S).card := Finset.card_union_le _ _
           _ ≤ (L + 1) + (F i₀).card * branchBound L k :=
             Nat.add_le_add (hN _) (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ hS a))
           _ ≤ branchBound L (k+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hF _)) _
    · intro X hX
      by_cases h : ∃ a ∈ F i₀, a ∈ X
      · obtain ⟨a, haF, haX⟩ := h
        have hd : (X.erase a).card ≤ k := by rw [Finset.card_erase_of_mem haX]; omega
        obtain ⟨i, hi, he⟩ := hW a (X.erase a) hd
        refine ⟨i, ?_, ?_⟩
        · exact fun v hv ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haF, hi hv⟩)
        · intro e hF'
          have h' := he e hF'
          simp only [Finset.mem_insert, not_or] at h'
          exact ⟨h'.1.2, fun hx ↦ h'.2 (Finset.mem_erase.mpr ⟨h'.1.1, hx⟩)⟩
      · exact ⟨i₀, fun _ hv ↦ Finset.mem_union_left _ hv,
          fun e he ↦ ⟨(hi₀ e he).1, fun he' ↦ h ⟨e, he, he'⟩⟩⟩

/-- We can simultaneously hit every short odd walk with `k` edges whenever
every bounded-size vertex set admits such a set of edges locally. -/
theorem shortWalk_hitting {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (hlocal : ∀ S : Finset V, S.card ≤ branchBound L k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
          (∀ y ∈ p.support, y ∈ S) → p.length ≤ L → Even p.length) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x), p.length ≤ L → Even p.length := by
  classical
  let I := {w : (x : V) × G.Walk x x // w.2.length ≤ L ∧ ¬Even w.2.length}
  let F (i : I) := i.val.2.edges.toFinset
  let N (i : I) := i.val.2.support.toFinset
  have hF (i : I) : (F i).card ≤ L := by
    calc (F i).card ≤ i.val.2.edges.length := List.toFinset_card_le _
         _ = i.val.2.length := i.val.2.length_edges
         _ ≤ L := i.2.1
  have hN (i : I) : (N i).card ≤ L+1 := by
    calc (N i).card ≤ i.val.2.support.length := List.toFinset_card_le _
         _ = i.val.2.length + 1 := i.val.2.length_support
         _ ≤ L+1 := Nat.succ_le_succ i.2.1
  by_contra! hno
  have hn (X : Finset (Sym2 V)) (hX : X.card ≤ k) :
      ∃ i : I, ∀ e ∈ F i, e ∉ (∅ : Finset (Sym2 V)) ∧ e ∉ X := by
    obtain ⟨x, p, hp, hodd⟩ := hno X hX
    let q : G.Walk x x := p.mapLe (G.deleteEdges_le _)
    have hq : q.length = p.length := p.length_mapLe _
    let i : I := ⟨⟨x,q⟩, hq ▸ hp, hq ▸ hodd⟩
    refine ⟨i, fun e he ↦ ⟨Finset.notMem_empty _, ?_⟩⟩
    have hep : e ∈ p.edges := by simpa [F, i, q, Walk.edges_mapLe_eq_edges] using he
    have hmem := p.edges_subset_edgeSet hep
    rw [edgeSet_deleteEdges] at hmem
    exact hmem.2
  obtain ⟨S, hS, hbad⟩ := branch_certificate F N L hF hN k ∅ hn
  obtain ⟨E, hE, heven⟩ := hlocal S hS
  obtain ⟨i, hiN, hiE⟩ := hbad E hE
  let p := i.val.2
  have havoid : ∀ e ∈ p.edges, e ∉ (E : Set (Sym2 V)) :=
    fun e he ↦ (hiE e (List.mem_toFinset.mpr he)).2
  let q := p.toDeleteEdges (E : Set (Sym2 V)) havoid
  have hq : q.length = p.length := Walk.length_transfer _ _
  have hqs : q.support = p.support := Walk.support_transfer _ _
  apply i.2.2
  rw [← hq]
  apply heven
  · exact fun y hy ↦ hiN (List.mem_toFinset.mpr (hqs ▸ hy))
  · exact hq ▸ i.2.1

end Erdos74
