import Submission.Common

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- A two-coloring of the vertices supporting a closed walk forces its length to be even. -/
private theorem even_of_colorable_on_support {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (U : Finset V)
    (hU : ∀ x ∈ p.support, x ∈ U)
    (hc : (G.induce (U : Set V)).Colorable 2) : Even p.length := by
  have hlen : (p.induce (U : Set V) hU).length = p.length := by
    exact (Walk.length_map (Embedding.induce (U : Set V)).toHom _).symm.trans
      (congrArg (fun q : G.Walk v v => q.length) (p.map_induce hU))
  have he := two_colorable_iff_forall_loop_even.mp hc _ (p.induce (U : Set V) hU)
  simpa only [hlen] using he

/-- An odd closed walk survives any deletion set disjoint from its edges. -/
private theorem not_colorable_of_surviving_odd_walk {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : ¬ Even p.length) (U : Finset V)
    (hU : ∀ x ∈ p.support, x ∈ U) (D : Finset (Sym2 V))
    (hD : ∀ e ∈ p.edges, e ∉ D) :
    ¬ ((G.deleteEdges (D : Set (Sym2 V))).induce (U : Set V)).Colorable 2 := by
  intro hc
  let q := p.toDeleteEdges (D : Set (Sym2 V)) hD
  have hqU : ∀ x ∈ q.support, x ∈ U := by
    simpa only [q, Walk.support_transfer] using hU
  have he := even_of_colorable_on_support q U hqU hc
  apply hp
  simpa only [q, Walk.length_transfer] using he

private theorem exists_short_odd_walk_of_no_cover (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ D : Finset (Sym2 V), D.card ≤ k →
      ¬ ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L) :
    ∃ (v : V) (p : G.Walk v v), p.length ≤ L ∧ ¬ Even p.length := by
  have hG : ¬ ShortOddFree G L := by
    simpa only [Finset.coe_empty, deleteEdges_empty] using h ∅ (by simp)
  obtain ⟨v, hv⟩ := not_forall.mp hG
  obtain ⟨p, hp⟩ := not_forall.mp hv
  exact ⟨v, p, Classical.not_imp.mp hp⟩

/-- If no `k` edges cover the short odd closed walks, an actual finite vertex set of
size at most `certBound L k` witnesses that no `k` edge deletions make it two-colorable.
The induction branches on the edges of one short odd closed walk, not on a quotient graph. -/
theorem short_odd_finite_certificate (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ D : Finset (Sym2 V), D.card ≤ k →
      ¬ ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L) :
    ∃ U : Finset V, U.card ≤ certBound L k ∧
      ∀ D : Finset (Sym2 V), D.card ≤ k →
        ¬ ((G.deleteEdges (D : Set (Sym2 V))).induce (U : Set V)).Colorable 2 := by
  classical
  induction k generalizing G with
  | zero =>
      obtain ⟨v, p, hp, ho⟩ := exists_short_odd_walk_of_no_cover G L 0 h
      refine ⟨p.support.toFinset, ?_, ?_⟩
      · exact p.support.toFinset_card_le.trans (by
          simpa [certBound] using Nat.add_le_add_right hp 1)
      · intro D hD
        have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
        subst D
        exact not_colorable_of_surviving_odd_walk p ho p.support.toFinset
          (by intro x hx; exact List.mem_toFinset.mpr hx) ∅ (by simp)
  | succ k ih =>
      obtain ⟨v, p, hp, ho⟩ := exists_short_odd_walk_of_no_cover G L (k + 1) h
      have hrec : ∀ e : Sym2 V, ∃ U : Finset V, U.card ≤ certBound L k ∧
          ∀ D : Finset (Sym2 V), D.card ≤ k →
            ¬ (((G.deleteEdges {e}).deleteEdges (D : Set (Sym2 V))).induce
              (U : Set V)).Colorable 2 := by
        intro e
        apply ih (G.deleteEdges {e})
        intro D hD hs
        apply h (insert e D)
          ((Finset.card_insert_le e D).trans (Nat.add_le_add_right hD 1))
        simpa only [deleteEdges_deleteEdges, Set.singleton_union, Finset.coe_insert] using hs
      choose W hWcard hWbad using hrec
      let E := p.edges.toFinset
      let U := p.support.toFinset ∪ E.biUnion W
      refine ⟨U, ?_, ?_⟩
      · have hs : p.support.toFinset.card ≤ L + 1 :=
          p.support.toFinset_card_le.trans (by
            simpa only [Walk.length_support] using Nat.add_le_add_right hp 1)
        have he : E.card ≤ L := p.edges.toFinset_card_le.trans (by
          simpa only [Walk.length_edges] using hp)
        have hM : L + 1 ≤ certBound L k :=
          le_self_pow (by omega : 1 ≤ L + 1) (by omega : k + 1 ≠ 0)
        have hW : (E.biUnion W).card ≤ E.card * certBound L k := by
          apply Finset.card_biUnion_le.trans
          simpa [nsmul_eq_mul] using
            Finset.sum_le_card_nsmul E (fun e => (W e).card) (certBound L k)
              (fun e _ => hWcard e)
        calc
          U.card ≤ p.support.toFinset.card + (E.biUnion W).card := Finset.card_union_le _ _
          _ ≤ (L + 1) + E.card * certBound L k := Nat.add_le_add hs hW
          _ ≤ (L + 1) + L * certBound L k := by gcongr
          _ ≤ certBound L k + L * certBound L k := Nat.add_le_add_right hM _
          _ = certBound L (k + 1) := by simp only [certBound, pow_succ]; ring
      · intro D hD hc
        by_cases hinter : ∃ e, e ∈ p.edges ∧ e ∈ D
        · obtain ⟨e, hep, heD⟩ := hinter
          have herase : (D.erase e).card ≤ k := by
            rw [Finset.card_erase_of_mem heD]
            omega
          apply hWbad e (D.erase e) herase
          have hsub : (W e : Set V) ⊆ (U : Set V) := by
            intro x hx
            apply Finset.mem_union_right
            exact Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr hep, hx⟩
          have hc' : ((G.deleteEdges (D : Set (Sym2 V))).induce
              (W e : Set V)).Colorable 2 :=
            Colorable.of_hom ((G.deleteEdges (D : Set (Sym2 V))).induceHomOfLE hsub).toHom hc
          have hdel : (G.deleteEdges {e}).deleteEdges (D.erase e : Set (Sym2 V)) =
              G.deleteEdges (D : Set (Sym2 V)) := by
            rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert,
              Finset.insert_erase heD]
          simpa only [hdel] using hc'
        · apply not_colorable_of_surviving_odd_walk p ho U ?_ D ?_ hc
          · intro x hx
            exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
          · intro e he heD
            exact hinter ⟨e, he, heD⟩

/-- A hereditary bipartization bound on the finite branching certificates gives a
single set of at most `k` edges meeting every odd closed walk of length at most `L`. -/
theorem short_cover_of_bound (G : SimpleGraph V) (f : ℕ → ℕ) (L k : ℕ)
    (hf : HasBound G f) (hb : ∀ n, n ≤ certBound L k → f n ≤ k) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L := by
  classical
  by_contra h
  have hno : ∀ D : Finset (Sym2 V), D.card ≤ k →
      ¬ ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L := by
    intro D hD hs
    exact h ⟨D, hD, hs⟩
  obtain ⟨U, hU, hbad⟩ := short_odd_finite_certificate G L k hno
  obtain ⟨D, hD, hc⟩ := hf U
  exact hbad D (hD.trans (hb U.card hU)) hc

end Erdos74Proof
