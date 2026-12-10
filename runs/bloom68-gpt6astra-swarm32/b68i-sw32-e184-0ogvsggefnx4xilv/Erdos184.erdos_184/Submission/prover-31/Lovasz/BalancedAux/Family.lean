import Submission.Lovasz.BalancedAux.Pendant

/-! Restricting a path partition of a pendant extension to its original graph. -/

open SimpleGraph
open scoped BigOperators

namespace Lovasz.BalancedAux

set_option backward.isDefEq.respectTransparency false

private noncomputable local instance (priority := 2000) familyAdjDecidable
    {W : Type*} (G : SimpleGraph W) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _

variable {V : Type*} [DecidableEq V]

/-- Endpoint occurrences counted after sending the new leaves to their parents. -/
def projectedEnds {S : V → Prop} (p : PathPiece (V ⊕ {v // S v})) (v : V) : ℕ :=
  (if root p.first = v then 1 else 0) + (if root p.last = v then 1 else 0)

omit [DecidableEq V] in
lemma root_eq_iff_of_not_mem {S : V → Prop} {v : V} (hv : ¬S v)
    (w : V ⊕ {v // S v}) : root w = v ↔ w = .inl v := by
  cases w with
  | inl w => simp
  | inr w =>
    have hw : w.val ≠ v := fun h => hv (h ▸ w.property)
    simp [hw]

lemma projected_ends_sum (S : V → Prop) [DecidablePred S] {k : ℕ}
    (P : Fin k → PathPiece (V ⊕ {v // S v})) (v : V) :
    (∑ i, projectedEnds (P i) v) =
      endpointCount P (.inl v) +
        (if hv : S v then endpointCount P (.inr ⟨v, hv⟩) else 0) := by
  classical
  by_cases hv : S v
  · have hi (w : V ⊕ {v // S v}) :
        (if root w = v then 1 else 0 : ℕ) =
          (if w = .inl v then 1 else 0) + (if w = .inr ⟨v, hv⟩ then 1 else 0) := by
      cases w with
      | inl w => simp
      | inr w => simp [Subtype.ext_iff]
    simp only [projectedEnds, hi, dif_pos hv, endpointCount, Finset.sum_add_distrib]
    omega
  · simp [projectedEnds, root_eq_iff_of_not_mem hv, hv, endpointCount]

variable [Fintype V]

open scoped Classical in
/-- Contract the new pendant edges in a path partition, discard empty paths,
and reindex the remaining paths. No path is split by this operation. -/
lemma contract_family (G : SimpleGraph V) (S : V → Prop) [DecidablePred S]
    {k : ℕ} (P : Fin k → PathPiece (V ⊕ {v // S v}))
    (hP : Covers P (pendantGraph G S).edgeFinset) :
    ∃ k' ≤ k, ∃ Q : Fin k' → PathPiece V,
      Covers Q G.edgeFinset ∧
      (∀ v, endpointCount Q v ≤ ∑ i, projectedEnds (P i) v) ∧
      ∀ v, ¬S v → endpointCount Q v = endpointCount P (.inl v) := by
  classical
  have hc (i : Fin k) :
      ∃ q : G.Walk (root (P i).first) (root (P i).last), q.IsPath ∧
        ∀ u v, s(u, v) ∈ q.edges ↔ s(Sum.inl u, Sum.inl v) ∈ (P i).edgeFinset := by
    have ht : ∀ e, e ∈ (P i).walk.edges → e ∈ (pendantGraph G S).edgeSet := by
      intro e he
      apply mem_edgeFinset.mp
      exact (hP.1 e).2 ⟨i, by simpa [PathPiece.edgeFinset] using he⟩
    obtain ⟨q, he, _, hq⟩ := contract_walk G S ((P i).walk.transfer _ ht)
    refine ⟨q, hq ((P i).simple.transfer ht), ?_⟩
    intro u v
    simpa [PathPiece.edgeFinset] using he u v
  choose q hq he using hc
  let active : Fin k → Prop := fun i => root (P i).first ≠ root (P i).last
  let I := {i // active i}
  let R (i : I) : PathPiece V :=
    ⟨root (P i.val).first, root (P i.val).last, (q i.val).mapLe le_top,
      (hq i.val).map Function.injective_id, i.property⟩
  have hR (i : I) (u v : V) :
      s(u, v) ∈ (R i).edgeFinset ↔ s(Sum.inl u, Sum.inl v) ∈ (P i.val).edgeFinset := by
    simpa [R, PathPiece.edgeFinset, Walk.edges_mapLe_eq_edges] using he i.val u v
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let f : Fin (Fintype.card I) → Fin k := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let Q : Fin (Fintype.card I) → PathPiece V := fun i => R (e i)
  have hsum (v : V) :
      endpointCount Q v = ∑ i ∈ Finset.univ.image f, projectedEnds (P i) v := by
    rw [Finset.sum_image]
    · rfl
    · exact hf.injOn
  have hmem (i : Fin k) (hi : active i) : i ∈ Finset.univ.image f := by
    refine Finset.mem_image.mpr ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    simp [f]
  refine ⟨Fintype.card I, ?_, Q, ?_, ?_, ?_⟩
  · simpa [I] using Fintype.card_subtype_le active
  · constructor
    · intro d
      induction d using Sym2.inductionOn with
      | _ u v =>
        constructor
        · intro huv
          have hp : s(Sum.inl u, Sum.inl v) ∈ (pendantGraph G S).edgeFinset := by
            simpa using huv
          obtain ⟨i, hi⟩ := (hP.1 _).1 hp
          have hqi := (he i u v).2 hi
          have hai : active i := by
            intro hnil
            have hnil' : (q i).Nil := (hq i).nil_iff_eq.mpr hnil
            have hed := Walk.edges_eq_nil.mpr hnil'
            simp [hed] at hqi
          let a : I := ⟨i, hai⟩
          refine ⟨e.symm a, ?_⟩
          change s(u, v) ∈ (R (e (e.symm a))).edgeFinset
          rw [e.apply_symm_apply]
          exact (hR a u v).2 hi
        · rintro ⟨i, hi⟩
          have hp := (hP.1 _).2 ⟨f i, (hR (e i) u v).1 hi⟩
          simpa using hp
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro d hi hj
      induction d using Sym2.inductionOn with
      | _ u v =>
        exact Finset.disjoint_left.mp (hP.2 (f i) (f j) (hf.ne hij))
          ((hR (e i) u v).1 hi) ((hR (e j) u v).1 hj)
  · intro v
    rw [hsum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro v hv
    calc
      endpointCount Q v = ∑ i ∈ Finset.univ.image f, projectedEnds (P i) v := hsum v
      _ = ∑ i, projectedEnds (P i) v := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hn : ¬active i := fun h => hi (hmem i h)
        have heq : root (P i).first = root (P i).last := not_not.mp hn
        have hfirst : root (P i).first ≠ v := by
          intro hfv
          have hlf := (root_eq_iff_of_not_mem hv (P i).first).1 hfv
          have hll := (root_eq_iff_of_not_mem hv (P i).last).1 (heq.symm.trans hfv)
          exact (P i).nontrivial (hlf.trans hll.symm)
        have hlast : root (P i).last ≠ v := fun h => hfirst (heq.trans h)
        simp [projectedEnds, hfirst, hlast]
      _ = endpointCount P (.inl v) := by rw [projected_ends_sum]; simp [hv]

end Lovasz.BalancedAux
