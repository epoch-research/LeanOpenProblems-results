import FormalConjecturesUtil

/-! Finite transversal kernels for bounded-length odd closed walks. -/

open SimpleGraph

namespace E74Work

private theorem kernel {I P K : Type*} (pts : I → Finset P) (keys : I → Finset K)
    (L k : ℕ) (hp : ∀ i, (pts i).card ≤ L+1) (he : ∀ i, (keys i).card ≤ L)
    (good : Set I)
    (hbad : ∀ D : Finset K, D.card ≤ k → ∃ i ∈ good, Disjoint (keys i) D) :
    ∃ S : Finset P, S.card ≤ (L+2)^(k+1) ∧ ∀ D : Finset K, D.card ≤ k →
      ∃ i ∈ good, pts i ⊆ S ∧ Disjoint (keys i) D := by
  classical
  induction k generalizing good with
  | zero =>
    obtain ⟨i, hi, _⟩ := hbad ∅ (by simp)
    refine ⟨pts i, ?_, fun D hD ↦ ⟨i, hi, Finset.Subset.rfl, ?_⟩⟩
    · simpa using (hp i).trans (Nat.le_succ (L+1))
    · have : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hD)
      simp [this]
  | succ k ih =>
    obtain ⟨i, hi, _⟩ := hbad ∅ (by simp)
    have child (e : K) : ∃ S : Finset P, S.card ≤ (L+2)^(k+1) ∧
        ∀ D : Finset K, D.card ≤ k →
          ∃ j ∈ good, e ∉ keys j ∧ pts j ⊆ S ∧ Disjoint (keys j) D := by
      have hh : ∀ D : Finset K, D.card ≤ k →
          ∃ j ∈ {j ∈ good | e ∉ keys j}, Disjoint (keys j) D := by
        intro D hD
        have hc : (insert e D).card ≤ k+1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hD 1)
        obtain ⟨j, hj, hdj⟩ := hbad (insert e D) hc
        exact ⟨j, ⟨hj, fun h ↦ Finset.disjoint_left.mp hdj h (Finset.mem_insert_self ..)⟩,
          hdj.mono_right (Finset.subset_insert ..)⟩
      obtain ⟨S, hS, hs⟩ := ih _ hh
      exact ⟨S, hS, fun D hD ↦ by
        obtain ⟨j, ⟨hj, hej⟩, hpt, hdj⟩ := hs D hD
        exact ⟨j, hj, hej, hpt, hdj⟩⟩
    choose S hS hs using child
    refine ⟨pts i ∪ (keys i).biUnion S, ?_, ?_⟩
    · calc
        _ ≤ (pts i).card + ((keys i).biUnion S).card := Finset.card_union_le ..
        _ ≤ L+1 + ∑ e ∈ keys i, (S e).card := Nat.add_le_add (hp i) Finset.card_biUnion_le
        _ ≤ L+1 + (keys i).card * (L+2)^(k+1) := by
          gcongr
          simpa using (Finset.sum_le_sum fun e (_ : e ∈ keys i) ↦ hS e)
        _ ≤ L+1 + L * (L+2)^(k+1) := by gcongr; exact he i
        _ ≤ (L+2)^((k+1)+1) := by
          have hw : L+2 ≤ (L+2)^(k+1) := Nat.le_self_pow (by omega) (L+2)
          rw [pow_succ (L+2) (k+1)]
          nlinarith
    · intro D hD
      by_cases h : Disjoint (keys i) D
      · exact ⟨i, hi, Finset.subset_union_left, h⟩
      obtain ⟨e, hekd⟩ := Finset.not_disjoint_iff_nonempty_inter.mp h
      obtain ⟨hek, hed⟩ := Finset.mem_inter.mp hekd
      have hc : (D.erase e).card ≤ k := by rw [Finset.card_erase_of_mem hed]; omega
      obtain ⟨j, hj, hej, hpt, hdj⟩ := hs e _ hc
      refine ⟨j, hj, ?_, ?_⟩
      · exact hpt.trans ((Finset.subset_biUnion_of_mem _ hek).trans Finset.subset_union_right)
      · exact Finset.disjoint_left.mpr fun {a} haf had ↦
          Finset.disjoint_left.mp hdj haf (Finset.mem_erase.mpr ⟨fun h ↦ hej (h ▸ haf), had⟩)

private def Obstr {V : Type*} (G : SimpleGraph V) (L : ℕ) :=
  Σ x : V, { p : G.Walk x x // p.length ≤ L ∧ Odd p.length }

theorem local_to_global {V : Type*} (G : SimpleGraph V) (k L : ℕ)
  (hlocal : ∀ S : Finset V, S.card ≤ (L+2)^(2*k+4) → ∃ E : Finset (Sym2 V), E.card ≤ k ∧
    ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).IsBipartite) :
  ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ∀ v (w : (G.deleteEdges (E : Set (Sym2 V))).Walk v v),
    w.length ≤ L → ¬ Odd w.length := by
  classical
  by_contra! h
  let pts : Obstr G L → Finset V := fun i ↦ i.2.1.support.toFinset
  let keys : Obstr G L → Finset (Sym2 V) := fun i ↦ i.2.1.edges.toFinset
  have hbad (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
      ∃ i ∈ (Set.univ : Set (Obstr G L)), Disjoint (keys i) D := by
    obtain ⟨x, w, hlen, hodd⟩ := h D hD
    have hsub : ∀ e ∈ w.edges, e ∈ G.edgeSet := fun e he ↦
      (SimpleGraph.edgeSet_mono (G.deleteEdges_le (D : Set (Sym2 V)))) (w.edges_subset_edgeSet he)
    let q := w.transfer G hsub
    have hlq : q.length = w.length := w.length_transfer _
    refine ⟨⟨x, q, hlq ▸ hlen, hlq ▸ hodd⟩, Set.mem_univ _, ?_⟩
    apply Finset.disjoint_left.mpr
    intro e he he'
    have hew : e ∈ w.edges := by simpa [keys, q] using he
    have hh := w.edges_subset_edgeSet hew
    rw [edgeSet_deleteEdges] at hh
    exact hh.2 he'
  obtain ⟨S, hS, badS⟩ := kernel pts keys L k
    (fun i ↦ (List.toFinset_card_le _).trans (by simpa using Nat.add_le_add_right i.2.2.1 1))
    (fun i ↦ (List.toFinset_card_le _).trans (by simpa using i.2.2.1))
    Set.univ hbad
  obtain ⟨E, hE, hbip⟩ := hlocal S (hS.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨i, _, hpts, hkeys⟩ := badS E hE
  have ha : ∀ e ∈ i.2.1.edges, e ∉ (E : Set (Sym2 V)) := fun e he he' ↦
    Finset.disjoint_left.mp hkeys (List.mem_toFinset.mpr he) he'
  let q := i.2.1.toDeleteEdges (E : Set (Sym2 V)) ha
  have hv : ∀ x ∈ q.support, x ∈ (S : Set V) := by
    intro x hx
    apply hpts
    exact List.mem_toFinset.mpr (by simpa [q, Walk.toDeleteEdges] using hx)
  let r := q.induce (S : Set V) hv
  have hl : r.length = i.2.1.length := by
    let inc := (SimpleGraph.Embedding.induce (G := G.deleteEdges (E : Set (Sym2 V))) (S : Set V)).toHom
    calc r.length = (r.map inc).length := (Walk.length_map inc r).symm
         _ = q.length := congrArg Walk.length (Walk.map_induce q hv)
         _ = _ := i.2.1.length_transfer _
  have h3 := r.three_le_chromaticNumber_of_odd_loop (hl ▸ i.2.2.2)
  exact (show ¬ (3:ℕ∞) ≤ 2 by decide) (h3.trans hbip.chromaticNumber_le)

end E74Work
