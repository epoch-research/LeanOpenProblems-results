import Submission.Basic

/-!
# Finite certificates for short odd-walk transversals

Failure to destroy all short odd closed walks with `r` edge deletions has a
finite vertex certificate of size at most `certificateBound L r`.  The proof
branches over the distinct edges of one odd closed walk, so it does not need
any finiteness assumption on the ambient graph.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- A deletion that makes an induced graph bipartite must meet every odd
closed walk supported on its vertices. -/
private lemma odd_loop_hits_deletion {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) {S : Finset V} {D : Finset (Sym2 V)}
    (hS : ∀ x ∈ p.support, x ∈ S) (hodd : ¬ Even p.length)
    (hc : ((G.deleteEdges (D : Set (Sym2 V))).induce (S : Set V)).Colorable 2) :
    ∃ e ∈ p.edges, e ∈ D := by
  classical
  by_contra hhit
  push Not at hhit
  let q := p.toDeleteEdges (D : Set (Sym2 V)) hhit
  have hq : ∀ x ∈ q.support, x ∈ (S : Set V) := by
    simpa only [q, Walk.support_transfer, Finset.mem_coe] using hS
  have heven := (two_colorable_iff_forall_loop_even.mp hc) _
    (q.induce (S : Set V) hq)
  have hlength : (q.induce (S : Set V) hq).length = p.length := calc
    _ = q.length := by
      rw [← Walk.length_map (Embedding.induce (S : Set V)).toHom, Walk.map_induce]
      rfl
    _ = p.length := Walk.length_transfer _ _
  exact hodd (hlength ▸ heven)

/-- In particular, failure of any deletion budget gives an odd short loop
in the original graph. -/
private lemma exists_short_odd_loop {G : SimpleGraph V} {L r : ℕ}
    (h : ¬ ∃ D : Finset (Sym2 V), D.card ≤ r ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L) :
    ∃ (v : V) (p : G.Walk v v), p.length ≤ L ∧ ¬ Even p.length := by
  classical
  have hG : ¬ ShortOddFree G L := by
    intro hf
    apply h
    refine ⟨∅, by simp, ?_⟩
    simpa only [Finset.coe_empty, deleteEdges_empty] using hf
  unfold ShortOddFree at hG
  push Not at hG
  exact hG

/-- The branching certificate for failure of a short odd-walk transversal. -/
private theorem exists_nonrepairable_certificate (G : SimpleGraph V) (L r : ℕ)
    (h : ¬ ∃ D : Finset (Sym2 V), D.card ≤ r ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L) :
    ∃ S : Finset V, S.card ≤ certificateBound L r ∧ ¬ Repairable G S r := by
  classical
  induction r generalizing G with
  | zero =>
      obtain ⟨v, p, hp, hodd⟩ := exists_short_odd_loop h
      have hsupp : p.support.toFinset.card ≤ L + 1 := calc
        p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
        _ = p.length + 1 := p.length_support
        _ ≤ L + 1 := Nat.add_le_add_right hp 1
      refine ⟨p.support.toFinset, by simpa [certificateBound] using hsupp, ?_⟩
      rintro ⟨D, hD, hc⟩
      have hDempty : D = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨e, _, heD⟩ := odd_loop_hits_deletion p
        (fun x hx => List.mem_toFinset.mpr hx) hodd hc
      simp [hDempty] at heD
  | succ r ih =>
      obtain ⟨v, p, hp, hodd⟩ := exists_short_odd_loop h
      have hchild (e : Sym2 V) :
          ¬ ∃ D : Finset (Sym2 V), D.card ≤ r ∧
            ShortOddFree ((G.deleteEdges {e}).deleteEdges (D : Set (Sym2 V))) L := by
        rintro ⟨D, hD, hf⟩
        apply h
        refine ⟨insert e D, (Finset.card_insert_le e D).trans (by omega), ?_⟩
        simpa only [deleteEdges_deleteEdges, Finset.coe_insert, Set.insert_eq] using hf
      have hcert (e : Sym2 V) := ih (G.deleteEdges {e}) (hchild e)
      choose S hScard hSbad using hcert
      let T := p.support.toFinset ∪ p.edges.toFinset.biUnion S
      have hsupp : p.support.toFinset.card ≤ L + 1 := calc
        p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
        _ = p.length + 1 := p.length_support
        _ ≤ L + 1 := Nat.add_le_add_right hp 1
      have hedges : p.edges.toFinset.card ≤ L := calc
        p.edges.toFinset.card ≤ p.edges.length := List.toFinset_card_le _
        _ = p.length := p.length_edges
        _ ≤ L := hp
      have hTcard : T.card ≤ certificateBound L (r + 1) := calc
        T.card ≤ p.support.toFinset.card + (p.edges.toFinset.biUnion S).card :=
          Finset.card_union_le _ _
        _ ≤ (L + 1) + p.edges.toFinset.card * certificateBound L r :=
          Nat.add_le_add hsupp
            (Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => hScard e))
        _ ≤ (L + 1) + L * certificateBound L r :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hedges) _
        _ ≤ certificateBound L r + L * certificateBound L r :=
          Nat.add_le_add_right (Nat.le_self_pow (Nat.succ_ne_zero r) (L + 1)) _
        _ = certificateBound L (r + 1) := by
          simp only [certificateBound, pow_succ]
          ring
      have hsupport : ∀ x ∈ p.support, x ∈ T := by
        intro x hx
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr hx)
      have hsubset : ∀ e ∈ p.edges, S e ⊆ T := by
        intro e he x hx
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hx⟩)
      refine ⟨T, hTcard, ?_⟩
      rintro ⟨D, hD, hc⟩
      obtain ⟨e, he, heD⟩ := odd_loop_hits_deletion p hsupport hodd hc
      apply hSbad e
      refine ⟨D.erase e, ?_, ?_⟩
      · have := Finset.card_erase_add_one heD
        omega
      · have hdelete : (G.deleteEdges {e}).deleteEdges
            ((D.erase e : Finset (Sym2 V)) : Set (Sym2 V)) =
            G.deleteEdges (D : Set (Sym2 V)) := by
          rw [deleteEdges_deleteEdges, Set.singleton_union,
            ← Finset.coe_insert, Finset.insert_erase heD]
        rw [hdelete]
        exact Colorable.of_hom
          ((G.deleteEdges (D : Set (Sym2 V))).induceHomOfLE
            (Finset.coe_subset.mpr (hsubset e he))).toHom hc

/-- If every vertex set up to the certificate bound can be made bipartite
with `r` edge deletions, then `r` edge deletions destroy every short odd
closed walk in the whole graph, even when the ambient vertex type is infinite. -/
theorem exists_shortOddFree_deletion (G : SimpleGraph V) (L r : ℕ)
    (h : ∀ S : Finset V, S.card ≤ certificateBound L r → Repairable G S r) :
    ∃ D : Finset (Sym2 V), D.card ≤ r ∧
      ShortOddFree (G.deleteEdges (D : Set (Sym2 V))) L := by
  classical
  by_contra hfail
  obtain ⟨S, hS, hbad⟩ := exists_nonrepairable_certificate G L r hfail
  exact hbad (h S hS)

end Erdos74Proof
