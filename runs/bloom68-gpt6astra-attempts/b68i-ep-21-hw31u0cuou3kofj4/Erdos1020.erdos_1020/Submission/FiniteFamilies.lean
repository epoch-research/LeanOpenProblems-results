import FormalConjecturesUtil

/-!
# Finite-family infrastructure for the Erdős matching problem

This file proves the two standard lower-bound constructions, not the
conjectural upper bound. It does not depend on `Submission.Spec`.
-/

namespace EMCFiniteFamilies

variable {α : Type*}

/-- All members have cardinality `r`. -/
def Uniform (r : ℕ) (F : Set (Set α)) : Prop :=
  ∀ e ∈ F, e.ncard = r

/-- There is no subfamily of exactly `k` pairwise disjoint members. -/
def MatchingFree (k : ℕ) (F : Set (Set α)) : Prop :=
  ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id

/-- The complete `r`-uniform family supported on `A`. -/
def cliqueFamily (A : Set α) (r : ℕ) : Set (Set α) :=
  {e | e ⊆ A ∧ e.ncard = r}

/-- The `r`-sets meeting the fixed set `A`. -/
def starFamily (A : Set α) (r : ℕ) : Set (Set α) :=
  {e | e.ncard = r ∧ (e ∩ A).Nonempty}

lemma cliqueFamily_uniform (A : Set α) (r : ℕ) : Uniform r (cliqueFamily A r) :=
  fun _ he => he.2

lemma starFamily_uniform (A : Set α) (r : ℕ) : Uniform r (starFamily A r) :=
  fun _ he => he.1

variable [Finite α]

lemma ncard_cliqueFamily (A : Set α) (r : ℕ) :
    (cliqueFamily A r).ncard = A.ncard.choose r :=
  Set.ncard_powerset_ncard A.toFinite r

/-- Every uniform family is contained in the finite uniform powerset. -/
lemma uniform_ncard_le_choose {F : Set (Set α)} {r : ℕ} (hF : Uniform r F) :
    F.ncard ≤ (Nat.card α).choose r := by
  calc
    F.ncard ≤ (cliqueFamily Set.univ r).ncard :=
      Set.ncard_le_ncard (fun e he => ⟨Set.subset_univ e, hF e he⟩)
    _ = (Nat.card α).choose r := by rw [ncard_cliqueFamily, Set.ncard_univ]

/-- Disjoint `r`-sets supported on `A` occupy `|M| * r` distinct vertices. -/
lemma matching_card_mul_le {M : Set (Set α)} {A : Set α} {r : ℕ}
    (hU : Uniform r M) (hA : ∀ e ∈ M, e ⊆ A)
    (hD : M.PairwiseDisjoint id) : M.ncard * r ≤ A.ncard := by
  have hsub : (⋃ e ∈ M, e) ⊆ A := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    exact hA e he hxe
  have hcard : (⋃ e ∈ M, e).ncard = M.ncard * r := by
    rw [M.toFinite.ncard_biUnion (fun e _ => e.toFinite) hD]
    rw [finsum_mem_congr rfl (fun e he => hU e he)]
    simp [finsum_mem_eq_finite_toFinset_sum _ M.toFinite,
      Set.ncard_eq_toFinset_card M M.toFinite]
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

lemma cliqueFamily_matchingFree {A : Set α} {r k : ℕ}
    (hA : A.ncard < r * k) : MatchingFree k (cliqueFamily A r) := by
  rintro ⟨M, hM, hcard, hD⟩
  have hle := matching_card_mul_le (fun e he => (hM he).2)
    (fun e he => (hM he).1) hD
  rw [hcard, Nat.mul_comm] at hle
  exact (not_le_of_gt hA) hle

/-- Disjoint sets meeting `A` can be injected into `A` by choosing a representative. -/
lemma matching_card_le_of_meets {M : Set (Set α)} {A : Set α}
    (hmeet : ∀ e ∈ M, (e ∩ A).Nonempty) (hD : M.PairwiseDisjoint id) :
    M.ncard ≤ A.ncard := by
  classical
  choose g hg using fun e : M => hmeet e.1 e.2
  let j : M → A := fun e => ⟨g e, (hg e).2⟩
  have hinj : Function.Injective j := by
    intro e f hef
    apply Subtype.ext
    have hgf : g e = g f := congrArg Subtype.val hef
    exact hD.elim_set e.2 f.2 (g e) (hg e).1 (hgf ▸ (hg f).1)
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective j hinj

lemma starFamily_matchingFree {A : Set α} {r k : ℕ}
    (hA : A.ncard < k) : MatchingFree k (starFamily A r) := by
  rintro ⟨M, hM, hcard, hD⟩
  have hle := matching_card_le_of_meets (fun e he => (hM he).2) hD
  rw [hcard] at hle
  exact (not_le_of_gt hA) hle

/-- Count the star by removing the uniform powerset of the complement. -/
lemma ncard_starFamily (A : Set α) (r : ℕ) :
    (starFamily A r).ncard =
      (Nat.card α).choose r - (Nat.card α - A.ncard).choose r := by
  classical
  have heq : starFamily A r = cliqueFamily Set.univ r \ cliqueFamily Aᶜ r := by
    ext e
    simp only [starFamily, cliqueFamily, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.subset_univ, true_and]
    constructor
    · rintro ⟨hr, x, hxe, hxA⟩
      refine ⟨hr, ?_⟩
      rintro ⟨he, _⟩
      exact he hxe hxA
    · rintro ⟨hr, hn⟩
      refine ⟨hr, ?_⟩
      by_contra h
      apply hn
      refine ⟨?_, hr⟩
      intro x hx hxA
      exact h ⟨x, hx, hxA⟩
  have hsub : cliqueFamily Aᶜ r ⊆ cliqueFamily Set.univ r :=
    fun e he => ⟨Set.subset_univ e, he.2⟩
  rw [heq, Set.ncard_sdiff hsub,
    ncard_cliqueFamily, ncard_cliqueFamily, Set.ncard_univ, Set.ncard_compl]

/-- The precise remaining EMC upper-bound assertion, with no reference to `f`.
Every family here is finite, because the ground type is `Fin n`. Expanded, the
assumptions say every edge has `ncard = r` and no subfamily of `ncard = k` is
pairwise disjoint. This is a proposition to be supplied as a hypothesis, NOT an
asserted theorem. -/
def FiniteFamilyUpperBound (n r k : ℕ) : Prop :=
  ∀ F : Set (Set (Fin n)), Uniform r F → MatchingFree k F →
    F.ncard ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

end EMCFiniteFamilies
