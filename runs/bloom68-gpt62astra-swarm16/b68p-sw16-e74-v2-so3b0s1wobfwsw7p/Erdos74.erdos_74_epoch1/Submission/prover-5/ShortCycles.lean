import FormalConjecturesUtil

/-! # Finite certificates against hitting all short odd closed walks -/

namespace Erdos74
open SimpleGraph

/-- Consider a family of obstructions, each with a finite support and set of candidate
repairs. If no `k` repairs hit the whole family, there is a bounded support in which
the same failure occurs. Branch on the repairs which hit the first obstruction. -/
private theorem finite_certificate {I V A : Type*} (S : I → Finset V) (T : I → Finset A)
    (L : ℕ) (hS : ∀ i, (S i).card ≤ L+1) (hT : ∀ i, (T i).card ≤ L) (k : ℕ)
    (P : I → Prop)
    (h : ∀ E : Finset A, E.card ≤ k → ∃ i, P i ∧ Disjoint (T i) E) :
    ∃ X : Finset V, X.card ≤ (L+1)^(k+1) ∧
      ∀ E : Finset A, E.card ≤ k → ∃ i, P i ∧ S i ⊆ X ∧ Disjoint (T i) E := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨j,hj,-⟩ := h ∅ (by simp)
    exact ⟨S j, by simpa using hS j, fun E hE ↦
      ⟨j,hj,Finset.Subset.rfl,by simp [Finset.card_eq_zero.mp (by omega : E.card = 0)]⟩⟩
  | succ k ih =>
    obtain ⟨j,hj,-⟩ := h ∅ (by simp)
    have hc (a : A) (E : Finset A) (hE : E.card ≤ k) :
        ∃ i, (P i ∧ a ∉ T i) ∧ Disjoint (T i) E := by
      obtain ⟨i, hp, hd⟩ := h (insert a E) ((Finset.card_insert_le ..).trans (by omega))
      obtain ⟨ha, he⟩ := Finset.disjoint_insert_right.mp hd
      exact ⟨i,⟨hp,ha⟩,he⟩
    choose X hx hw using fun a ↦ ih _ (hc a)
    refine ⟨S j ∪ (T j).biUnion X, ?_, ?_⟩
    · calc
        _ ≤ (S j).card + ((T j).biUnion X).card := Finset.card_union_le ..
        _ ≤ (L+1)^(k+1) + L * (L+1)^(k+1) := Nat.add_le_add
          ((hS j).trans (Nat.le_self_pow (by omega) _))
          ((Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ hx a)).trans
            (Nat.mul_le_mul_right _ (hT j)))
        _ = _ := by rw [pow_succ _ (k+1)]; ring
    · intro E hE
      by_cases hd : Disjoint (T j) E
      · exact ⟨j,hj,Finset.subset_union_left,hd⟩
      obtain ⟨a,h1,h2⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨i, ⟨hi,hm⟩, hs, ht⟩ := hw a (E.erase a) (by rw [Finset.card_erase_of_mem h2]; omega)
      refine ⟨i, hi, hs.trans ((Finset.subset_biUnion_of_mem X h1).trans Finset.subset_union_right), ?_⟩
      exact Finset.disjoint_left.mpr fun e he he' ↦ Finset.disjoint_left.mp ht he <|
        Finset.mem_erase.mpr ⟨fun h' ↦ hm (h' ▸ he), he'⟩

/-- A local edge bipartization budget of `k` on small vertex sets gives a global
set of `k` edges meeting all odd closed walks of length at most `L`. -/
theorem bounded_short_walks {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (hloc : ∀ X : Finset V, X.card ≤ (L+1)^(k+1) → ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (X : Set V)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ (x : V) (p : (G.deleteEdges E).Walk x x), p.length ≤ L → Even p.length := by
  classical
  let I := (x : V) × G.Walk x x
  let S (i : I) := i.2.support.toFinset
  let T (i : I) := i.2.edges.toFinset
  let P (i : I) := i.2.length ≤ L ∧ ¬ Even i.2.length
  let I' := {i : I // P i}
  by_contra! hn
  have hex (E : Finset (Sym2 V)) (he : E.card ≤ k) :
      ∃ i : I', True ∧ Disjoint (T i.1) E := by
    obtain ⟨x, p, hl, hb⟩ := hn E he
    let q := p.mapLe (G.deleteEdges_le E)
    refine ⟨⟨⟨x,q⟩, by simpa [q, P] using And.intro hl hb⟩, trivial, ?_⟩
    refine Finset.disjoint_left.mpr fun e h ↦ ?_
    have h' : e ∈ p.edges := by simpa [T,q,Walk.edges_mapLe_eq_edges] using h
    have := p.edges_subset_edgeSet h'
    exact (show e ∈ G.edgeSet \ (E : Set (Sym2 V)) by simpa using this).2
  obtain ⟨X, hX, hw⟩ := finite_certificate (fun i : I' ↦ S i.1) (fun i : I' ↦ T i.1) L
    (fun i ↦ (List.toFinset_card_le _).trans (by rw [Walk.length_support]; exact Nat.add_le_add_right i.2.1 1))
    (fun i ↦ (List.toFinset_card_le _).trans (by rw [Walk.length_edges]; exact i.2.1))
    k _ hex
  obtain ⟨E, hE, hb⟩ := hloc X hX
  obtain ⟨i, -, hs, ht⟩ := hw E hE
  let p := i.1.2
  let q := p.toDeleteEdges E fun e he ↦ Finset.disjoint_left.mp ht (List.mem_toFinset.mpr he)
  have hq : ∀ x ∈ q.support, x ∈ (X : Set V) := by
    intro x hx
    apply hs
    simpa [q,Walk.toDeleteEdges, S] using hx
  let w := q.induce X hq
  have hlen : w.length = p.length := by
    calc
      w.length = (w.map (SimpleGraph.Embedding.induce _).toHom).length := (Walk.length_map ..).symm
      _ = q.length := congrArg Walk.length (Walk.map_induce q hq)
      _ = p.length := Walk.length_transfer ..
  exact i.2.2 (hlen ▸ two_colorable_iff_forall_loop_even.mp hb _ w)

end Erdos74
