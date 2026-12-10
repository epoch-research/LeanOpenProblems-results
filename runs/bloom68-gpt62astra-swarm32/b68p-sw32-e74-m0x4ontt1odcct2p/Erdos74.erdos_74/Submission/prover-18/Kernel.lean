import FormalConjecturesUtil

/-! # Finite branching certificates for transversals

Failure to meet every short odd walk with a `k`-edge set can be witnessed on
boundedly many vertices, by branching on the possible edges used to meet the
first obstruction and retaining all the smaller certificates at its children.
-/

open SimpleGraph
namespace Erdos74.Disproof

/-- Vertex budget sufficient to witness a hitting-set obstruction for short walks. -/
def witnessCount (L : ℕ) : ℕ → ℕ
  | 0 => L+1
  | k+1 => L+1 + L * witnessCount L k

private def hits {α : Type*} (s t : Finset α) : Prop := ∃ e ∈ s, e ∈ t

private theorem extractNonhit {α β I : Type*} (es : I → Finset α) (vs : I → Finset β) (L : ℕ)
    (hes : ∀ i, (es i).card ≤ L) (hvs : ∀ i, (vs i).card ≤ L+1)
    (k : ℕ) (P : I → Prop)
    (hbad : ¬∃ t : Finset α, t.card ≤ k ∧ ∀ i, P i → hits (es i) t) :
    ∃ S : Finset β, S.card ≤ witnessCount L k ∧
      ¬∃ t : Finset α, t.card ≤ k ∧ ∀ i, P i → vs i ⊆ S → hits (es i) t := by
  classical
  have nonempty (j : ℕ) (Q : I → Prop)
      (h : ¬∃ t : Finset α, t.card ≤ j ∧ ∀ i, Q i → hits (es i) t) : ∃ i, Q i := by
    by_contra! hn
    exact h ⟨∅, by simp, fun i hi => (hn i hi).elim⟩
  induction k generalizing P with
  | zero =>
    obtain ⟨i, hi⟩ := nonempty _ _ hbad
    refine ⟨vs i, hvs i, ?_⟩
    rintro ⟨t, ht, hh⟩
    obtain ⟨e, _, he⟩ := hh i hi Finset.Subset.rfl
    have := Finset.card_pos.mpr ⟨e,he⟩
    omega
  | succ k ih =>
    obtain ⟨i, hi⟩ := nonempty _ _ hbad
    have subbad (e : α) : ¬∃ t : Finset α, t.card ≤ k ∧
        ∀ j, (P j ∧ e ∉ es j) → hits (es j) t := by
      rintro ⟨t, ht, h⟩
      refine hbad ⟨insert e t, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      intro j hj
      by_cases he : e ∈ es j
      · exact ⟨e, he, Finset.mem_insert_self ..⟩
      · obtain ⟨a, ha, hb⟩ := h j ⟨hj, he⟩
        exact ⟨a, ha, Finset.mem_insert_of_mem hb⟩
    choose S hS hnot using fun e => ih (fun j => P j ∧ e ∉ es j) (subbad e)
    let T := vs i ∪ (es i).biUnion S
    refine ⟨T, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans (Nat.add_le_add (hvs i) ?_)
      exact (Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ hS e).trans
        (Nat.mul_le_mul_right _ (hes i))
    · rintro ⟨t, ht, h⟩
      obtain ⟨e, he, he'⟩ := h i hi Finset.subset_union_left
      refine hnot e ⟨t.erase e, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem he']; omega
      · intro j hj hS'
        obtain ⟨a, ha, hb⟩ := h j hj.1 fun x hx =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hS' hx⟩)
        exact ⟨a, ha, Finset.mem_erase.mpr ⟨fun h' => hj.2 (h' ▸ ha), hb⟩⟩

/-- A transversal of all short odd closed walks is forced by a local bipartization
    bound on all vertex sets up to the size of a certificate tree. -/
theorem global_short {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (hloc : ∀ S : Finset V, S.card ≤ witnessCount L k → ∃ t : Finset (Sym2 V),
      t.card ≤ k ∧ ((G.deleteEdges ↑t).induce (↑S : Set V)).IsBipartite) :
    ∃ t : Finset (Sym2 V), t.card ≤ k ∧ ∀ x (p : (G.deleteEdges ↑t).Walk x x),
      p.length ≤ L → Even p.length := by
  classical
  let I := {d : (Σ x, G.Walk x x) // d.2.length ≤ L ∧ ¬ Even d.2.length}
  let es : I → Finset (Sym2 V) := fun i => i.val.2.edges.toFinset
  let vs : I → Finset V := fun i => i.val.2.support.toFinset
  have hes : ∀ i, (es i).card ≤ L := fun i =>
    i.val.2.edges.toFinset_card_le.trans (by simpa using i.prop.1)
  have hvs : ∀ i, (vs i).card ≤ L+1 := fun i =>
    i.val.2.support.toFinset_card_le.trans (by simpa using Nat.add_le_add_right i.prop.1 1)
  have global : ∃ t : Finset (Sym2 V), t.card ≤ k ∧ ∀ i : I, True → hits (es i) t := by
    by_contra hbad
    obtain ⟨S, hS, hop⟩ := extractNonhit es vs L hes hvs k (fun _ => True) hbad
    obtain ⟨t, ht, hbip⟩ := hloc S hS
    refine hop ⟨t, ht, ?_⟩
    intro i _ hi
    by_contra hmiss
    let p := i.val.2
    have hfree : ∀ e, e ∈ p.edges → e ∉ (↑t : Set (Sym2 V)) := by
      intro e he hmem
      exact hmiss ⟨e, List.mem_toFinset.mpr he, hmem⟩
    let p' := p.toDeleteEdges ↑t hfree
    have supp : ∀ x ∈ p'.support, x ∈ (↑S : Set V) := by
      intro x hx
      exact hi (List.mem_toFinset.mpr (by simpa [p', Walk.toDeleteEdges] using hx))
    let q := p'.induce (↑S : Set V) supp
    have hq : Even q.length := two_colorable_iff_forall_loop_even.mp hbip _ q
    have hlen : q.length = p.length := by
      calc
        q.length = (q.map (Embedding.induce (↑S : Set V)).toHom).length := (Walk.length_map ..).symm
        _ = p'.length := congrArg Walk.length (Walk.map_induce p' supp)
        _ = p.length := Walk.length_transfer ..
    exact i.prop.2 (hlen ▸ hq)
  obtain ⟨t, ht, hit⟩ := global
  refine ⟨t, ht, ?_⟩
  intro x p hp
  by_contra! hodd
  let q := p.mapLe (G.deleteEdges_le ↑t)
  have hlen : q.length = p.length := Walk.length_mapLe ..
  let i : I := ⟨⟨x,q⟩, by rw [hlen]; exact ⟨hp,hodd⟩⟩
  obtain ⟨e, he, ht⟩ := hit i trivial
  have he' : e ∈ p.edges := by
    have heq : e ∈ q.edges := List.mem_toFinset.mp he
    simpa [q, Walk.edges_mapLe_eq_edges] using heq
  exact ((SimpleGraph.edgeSet_deleteEdges .. ▸ p.edges_subset_edgeSet he').2 ht)

end Erdos74.Disproof
