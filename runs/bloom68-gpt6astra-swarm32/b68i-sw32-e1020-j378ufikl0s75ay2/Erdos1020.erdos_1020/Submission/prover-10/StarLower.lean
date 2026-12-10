import Submission.FiniteMatching

/-! The elementary star construction for the matching extremal problem.
This module does not import `Spec` or assume any extremal upper bound. -/

namespace Erdos1020Aux

/-- Disjoint sets meeting a fixed finite set can be injected into that set. -/
lemma pairwiseDisjoint_ncard_le_of_meets {α : Type*} [Finite α]
    {M : Set (Set α)} {S : Set α} (hM : M.PairwiseDisjoint id)
    (hmeets : ∀ e ∈ M, (e ∩ S).Nonempty) : M.ncard ≤ S.ncard := by
  classical
  choose g hg using fun e : M => hmeets e.val e.property
  let j : M → S := fun e => ⟨g e, (hg e).2⟩
  have hj : Function.Injective j := by
    intro e d hed
    apply Subtype.ext
    by_contra hne
    have hgd : g e ∈ (d : Set α) := by
      rw [show g e = g d from congrArg Subtype.val hed]
      exact (hg d).1
    exact Set.disjoint_left.mp (hM e.property d.property hne) (hg e).1 hgd
  exact Nat.card_le_card_of_injective j hj

/-- All `r`-sets meeting the fixed centre `S`, on the full ambient vertex set. -/
noncomputable def starUniform (n r : ℕ) (S : Set (Fin n)) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r ∧ (e ∩ S).Nonempty}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

lemma starUniform_ncard (n r : ℕ) (S : Set (Fin n)) :
    (starUniform n r S).edgeSet.ncard = n.choose r - (n - S.ncard).choose r := by
  classical
  have hdiff : (starUniform n r S).edgeSet =
      {e : Set (Fin n) | e ⊆ Set.univ ∧ e.ncard = r} \
      {e : Set (Fin n) | e ⊆ Sᶜ ∧ e.ncard = r} := by
    ext e
    change (e.ncard = r ∧ (e ∩ S).Nonempty) ↔
      (e ⊆ Set.univ ∧ e.ncard = r) ∧ ¬ (e ⊆ Sᶜ ∧ e.ncard = r)
    constructor
    · rintro ⟨he, x, hxe, hxS⟩
      exact ⟨⟨Set.subset_univ _, he⟩, fun h => h.1 hxe hxS⟩
    · rintro ⟨⟨_, he⟩, hn⟩
      refine ⟨he, ?_⟩
      by_contra h
      apply hn
      exact ⟨fun x hx hxS => h ⟨x, hx, hxS⟩, he⟩
  have hsub : {e : Set (Fin n) | e ⊆ Sᶜ ∧ e.ncard = r} ⊆
      {e : Set (Fin n) | e ⊆ Set.univ ∧ e.ncard = r} :=
    fun _ he => ⟨Set.subset_univ _, he.2⟩
  rw [hdiff, Set.ncard_sdiff hsub,
    Set.ncard_powerset_ncard (Set.toFinite Set.univ),
    Set.ncard_powerset_ncard (Set.toFinite Sᶜ), Set.ncard_compl]
  simp

lemma starUniform_no_matching {n r k : ℕ} {S : Set (Fin n)} (hS : S.ncard < k) :
    ¬ ∃ M ⊆ (starUniform n r S).edgeSet,
      M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hME, hMk, hM⟩
  have hc := pairwiseDisjoint_ncard_le_of_meets hM (fun e he => (hME he).2)
  omega

end Erdos1020Aux
