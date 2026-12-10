import Mathlib

/-!
# Bounded certificates for hitting short odd walks

If no set of `t` edges meets every odd closed walk of length at most `L`,
there is a certificate of this fact on at most `(L+2)^(t+1)` vertices. At each node
of the certificate tree, take one as yet unhit walk and branch on the edge used to hit it.
-/

namespace E74

open SimpleGraph

private theorem witness_tree {I X A : Type*} (vertices : I → Finset X) (edges : I → Finset A)
    (L : ℕ) (hv : ∀ i, (vertices i).card ≤ L + 1) (he : ∀ i, (edges i).card ≤ L)
    (t : ℕ) (P : I → Prop)
    (hn : ∀ E : Finset A, E.card ≤ t → ∃ i, P i ∧ Disjoint (edges i) E) :
    ∃ S : Finset X, S.card ≤ (L + 2) ^ (t + 1) ∧
      ∀ E : Finset A, E.card ≤ t → ∃ i, P i ∧ vertices i ⊆ S ∧ Disjoint (edges i) E := by
  classical
  induction t generalizing P with
  | zero =>
    obtain ⟨i, hi, _⟩ := hn ∅ (by simp)
    refine ⟨vertices i, ?_, ?_⟩
    · simpa using (hv i).trans (Nat.le_succ _)
    · intro E hE
      have h0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨i, hi, Finset.Subset.rfl, by simp [h0]⟩
  | succ t ih =>
    obtain ⟨root, hroot, _⟩ := hn ∅ (by simp)
    have branch (a : A) := ih (fun i ↦ P i ∧ a ∉ edges i) (by
      intro E hE
      obtain ⟨i, hi, hdis⟩ := hn (insert a E)
        ((Finset.card_insert_le a E).trans (Nat.succ_le_succ hE))
      exact ⟨i, ⟨hi, (Finset.disjoint_insert_right.mp hdis).1⟩,
        (Finset.disjoint_insert_right.mp hdis).2⟩)
    choose T hT hsuccess using branch
    refine ⟨vertices root ∪ (edges root).biUnion T, ?_, ?_⟩
    · calc
        _ ≤ (vertices root).card + ((edges root).biUnion T).card := Finset.card_union_le ..
        _ ≤ L + 1 + (edges root).card * (L + 2) ^ (t + 1) :=
          Nat.add_le_add (hv root) (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ hT a))
        _ ≤ L + 1 + L * (L + 2) ^ (t + 1) := by gcongr; exact he root
        _ ≤ _ := by
          rw [pow_succ (L + 2) (t + 1)]
          have hp : L + 2 ≤ (L + 2) ^ (t + 1) :=
            (Nat.le_self_pow (by omega : t + 1 ≠ 0) (L + 2))
          nlinarith
    · intro E hE
      by_cases h : Disjoint (edges root) E
      · exact ⟨root, hroot, Finset.subset_union_left, h⟩
      · obtain ⟨a, ha, haE⟩ := Finset.not_disjoint_iff.mp h
        obtain ⟨i, ⟨hi, hai⟩, hiT, hdis⟩ := hsuccess a (E.erase a) (by
          have := Finset.card_erase_lt_of_mem haE
          omega)
        refine ⟨i, hi, ?_, ?_⟩
        · intro x hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hiT hx⟩)
        · rw [← Finset.insert_erase haE]
          exact Finset.disjoint_insert_right.mpr ⟨hai, hdis⟩

/-- Locally bipartizing small induced subgraphs suffices to eliminate, globally,
all short odd walks with the same edge budget. -/
theorem globalDelete {V : Type*} (G : SimpleGraph V) (t L : ℕ)
    (hlocal : ∀ s : Finset V, s.card ≤ (L + 2) ^ (t + 1) → ∃ E : Finset (Sym2 V),
      E.card ≤ t ∧ ((G.deleteEdges (E : Set (Sym2 V))).induce (s : Set V)).Colorable 2) :
    ∃ E : Finset (Sym2 V), E.card ≤ t ∧
      ∀ v (p : (G.deleteEdges (E : Set (Sym2 V))).Walk v v), p.length ≤ L → Even p.length := by
  classical
  let I := Σ v : V, {p : G.Walk v v // p.length ≤ L ∧ ¬Even p.length}
  let verts : I → Finset V := fun i ↦ i.2.val.support.toFinset
  let edges : I → Finset (Sym2 V) := fun i ↦ i.2.val.edges.toFinset
  have hv (i : I) : (verts i).card ≤ L + 1 := by
    change i.2.val.support.toFinset.card ≤ _
    have h := i.2.property.1
    grw [List.toFinset_card_le, Walk.length_support, h]
  have he (i : I) : (edges i).card ≤ L := by
    change i.2.val.edges.toFinset.card ≤ _
    grw [List.toFinset_card_le, Walk.length_edges, i.2.property.1]
  by_contra hn
  have avoid (E : Finset (Sym2 V)) (hE : E.card ≤ t) :
      ∃ i : I, True ∧ Disjoint (edges i) E := by
    by_contra hnone
    apply hn ⟨E, hE, ?_⟩
    intro v p hpL
    by_contra hodd
    let q := p.mapLe (G.deleteEdges_le (E : Set (Sym2 V)))
    have hl : q.length = p.length := Walk.length_mapLe ..
    let i : I := ⟨v, q, hl ▸ hpL, hl ▸ hodd⟩
    apply hnone ⟨i, trivial, Finset.disjoint_left.mpr ?_⟩
    intro a ha
    change a ∈ q.edges.toFinset at ha
    have hap : a ∈ p.edges := by simpa [q] using ha
    have hset := p.edges_subset_edgeSet hap
    rw [SimpleGraph.edgeSet_deleteEdges] at hset
    exact hset.2
  obtain ⟨S, hS, hbad⟩ := witness_tree verts edges L hv he t (fun _ ↦ True) avoid
  obtain ⟨E, hE, hbip⟩ := hlocal S hS
  obtain ⟨i, _, hiS, hdis⟩ := hbad E hE
  let p := i.2.val
  have havoid (a : Sym2 V) (ha : a ∈ p.edges) : a ∉ (E : Set (Sym2 V)) :=
    Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr ha)
  let q := p.toDeleteEdges (E : Set _) havoid
  have hq : ∀ x ∈ q.support, x ∈ (S : Set V) := by
    intro x hx
    apply hiS
    exact List.mem_toFinset.mpr (by simpa [q, Walk.toDeleteEdges] using hx)
  have hpEven := SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip _ (q.induce _ hq)
  have hlen : (q.induce _ hq).length = q.length := by
    have h := (q.induce (S : Set V) hq).length_support
    rw [Walk.support_induce, List.length_attachWith, q.length_support] at h
    exact (Nat.add_right_cancel h).symm
  apply i.2.property.2
  rwa [hlen, show q.length = p.length from Walk.length_transfer ..] at hpEven

end E74
