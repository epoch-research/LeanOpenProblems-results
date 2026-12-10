import FormalConjecturesUtil

namespace Erdos1020

/-- A pairwise-disjoint family of `r`-sets uses `r` times its cardinality vertices. -/
lemma matching_card_le {α : Type*} [Finite α] (U : Set α) (M : Set (Set α))
    (r : ℕ) (hsub : ∀ e ∈ M, e ⊆ U) (hcard : ∀ e ∈ M, e.ncard = r)
    (hdisj : M.PairwiseDisjoint id) : r * M.ncard ≤ U.ncard := by
  classical
  have hU : (⋃ e ∈ M, e) ⊆ U := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨e, he, hxe⟩
    exact hsub e he hxe
  have hsum : (⋃ e ∈ M, e).ncard = r * M.ncard := by
    rw [(Set.toFinite M).ncard_biUnion (fun e _ => Set.toFinite e) hdisj]
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M)]
    rw [Finset.sum_congr rfl (fun e he => hcard e (by simpa using he))]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card M]
    exact Nat.mul_comm _ _
  rw [← hsum]
  exact Set.ncard_le_ncard hU

lemma uniform_family_card_le {α : Type*} [Finite α] (F : Set (Set α)) (r : ℕ)
    (hu : ∀ e ∈ F, e.ncard = r) : F.ncard ≤ (Nat.card α).choose r := by
  have hsub : F ⊆ {e ⊆ (Set.univ : Set α) | e.ncard = r} :=
    fun e he => ⟨Set.subset_univ e, hu e he⟩
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_powerset_ncard (Set.toFinite (Set.univ : Set α)) r, Set.ncard_univ] at h
  exact h

lemma clique_matching_free {α : Type*} [Finite α] (U : Set α) (r k : ℕ)
    (h : U.ncard < r * k) :
    ¬ ∃ M ⊆ {e ⊆ U | e.ncard = r}, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hMk, hdisj⟩
  have hc := matching_card_le U M r (fun e he => (hM he).1)
    (fun e he => (hM he).2) hdisj
  rw [hMk] at hc
  exact h.not_ge hc


/-- Disjoint nonempty traces on a set inject into that set. -/
lemma meeting_matching_card_le {α : Type*} [Finite α] (U : Set α) (M : Set (Set α))
    (hmeet : ∀ e ∈ M, (e ∩ U).Nonempty) (hdisj : M.PairwiseDisjoint id) :
    M.ncard ≤ U.ncard := by
  classical
  choose g hg using hmeet
  let j : M → U := fun e => ⟨g e e.property, (hg e e.property).2⟩
  have hj : Function.Injective j := by
    intro e f hef
    apply Subtype.ext
    by_contra hne
    have hd := hdisj e.property f.property hne
    have heq : g e e.property = g f f.property := congrArg Subtype.val hef
    exact Set.disjoint_left.mp hd (hg e e.property).1 (heq ▸ (hg f f.property).1)
  simpa using Nat.card_le_card_of_injective j hj

end Erdos1020
