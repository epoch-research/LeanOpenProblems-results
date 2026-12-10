import Submission.FlagConverse713

/-! # Removing low-degree vertices without changing the order -/
namespace FlagGraph713
open SimpleGraph Finset

open scoped Classical in
private theorem peel_aux {V : Type*} [Fintype V] (N s : ℕ) (D : SimpleGraph V)
    (hs : D.support.ncard ≤ s) : ∃ R : SimpleGraph V, R ≤ D ∧
    (∀ v, ¬ R.IsIsolated v → N ≤ R.degree v) ∧
    D.edgeSet.ncard ≤ R.edgeSet.ncard + N * s := by
  induction s generalizing D with
  | zero =>
    refine ⟨D, le_rfl, ?_, by simp⟩
    intro v hv
    have : 0 < D.support.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v,(D.mem_support_iff_not_isIsolated).mpr hv⟩
    omega
  | succ s ih =>
    by_cases done : ∀ v, ¬ D.IsIsolated v → N ≤ D.degree v
    · exact ⟨D,le_rfl,done, Nat.le_add_right ..⟩
    push Not at done
    obtain ⟨v,hv,hd⟩ := done
    let D' := D.deleteIncidenceSet v
    have hlt : D'.support ⊂ D.support := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨support_mono (D.deleteIncidenceSet_le v), ?_⟩
      intro eq
      have : v ∈ D'.support := eq.symm ▸ ((D.mem_support_iff_not_isIsolated).mpr hv)
      exact (D.support_deleteIncidenceSet_subset v this).2 rfl
    have hcount := Set.ncard_lt_ncard hlt (Set.toFinite _)
    obtain ⟨R,hR,good,hbound⟩ := ih D' (by omega)
    refine ⟨R, hR.trans (D.deleteIncidenceSet_le v), good, ?_⟩
    have he : D'.edgeSet.ncard = D.edgeSet.ncard - D.degree v := by
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      exact D.card_edgeFinset_deleteIncidenceSet v
    rw [Nat.mul_succ]; omega

open scoped Classical in
theorem exists_peel {V : Type*} [Fintype V] (D : SimpleGraph V) (N : ℕ) :
    ∃ R : SimpleGraph V, R ≤ D ∧ (∀ v, ¬ R.IsIsolated v → N ≤ R.degree v) ∧
      D.edgeSet.ncard ≤ R.edgeSet.ncard + N * Fintype.card V :=
  peel_aux N _ D <| by rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _

/-- A dense lift avoiding the compiler contains an almost equally dense lift of a
base literally free of *each* of the two ordinary obstructions. -/
theorem peel_of_free_blow {V : Type*} [Fintype V] (k : ℕ) (D : SimpleGraph V)
    (h : (H k).Free (blow D (cap k))) : ∃ R : SimpleGraph V, R ≤ D ∧ J.Free R ∧
      (cycleGraph 4).Free R ∧ D.edgeSet.ncard ≤ R.edgeSet.ncard + converseDegree k * Fintype.card V := by
  classical
  obtain ⟨R,sub,good,edges⟩ := exists_peel D (converseDegree k)
  have hsub : (blow R (cap k)) ⊑ (blow D (cap k)) :=
    ⟨Copy.ofLE _ _ (fun _ _ e => sub e)⟩
  have no (obstr : J ⊑ R ∨ cycleGraph 4 ⊑ R) : False :=
    h ((contained_blow_of_nonisolated_degree k R good obstr).trans hsub)
  exact ⟨R,sub,fun a => no (.inl a), fun b => no (.inr b),edges⟩

end FlagGraph713
#print axioms FlagGraph713.peel_of_free_blow
