import Submission.QuadraticLower.FiniteRamsey

/-!
# Finite first moment for uniform hypergraph colorings

A coloring is sampled uniformly by choosing the set of edges receiving `true`.
For each `n`-vertex set, the all-false and all-true colorings are each
parametrized by the subsets of the remaining edges.  The union bound then
produces a clique-free coloring whenever `2 * choose m n < 2 ^ choose n r`.
-/

namespace QuadraticLower

open Finset

/-- The `r`-edges of the complete hypergraph on `m` vertices. -/
def edges (m r : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard r

/-- Colorings in which all edges of `A` have one color, represented by the set
of edges receiving `true`.  The first part gives all-false on `A`; the second,
all-true on `A`. -/
def monochromaticChoices {α : Type*} [DecidableEq α] (E A : Finset α) : Finset (Finset α) :=
  (E \ A).powerset ∪ ((E \ A).powerset.image fun T => T ∪ A)

/-- A fixed set of edges is monochromatic for at most the indicated number of
colorings.  This is valid even when `A` is empty. -/
theorem monochromaticChoices_card_le {α : Type*} [DecidableEq α] (E A : Finset α)
    (hAE : A ⊆ E) :
    (monochromaticChoices E A).card ≤ 2 * 2 ^ (E.card - A.card) := by
  calc
    (monochromaticChoices E A).card
        ≤ (E \ A).powerset.card + ((E \ A).powerset.image fun T => T ∪ A).card :=
          Finset.card_union_le _ _
    _ ≤ (E \ A).powerset.card + (E \ A).powerset.card :=
          Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * 2 ^ (E.card - A.card) := by
          rw [Finset.card_powerset, Finset.card_sdiff_of_subset hAE]
          omega

/-- A sample is in a fixed monochromatic event exactly when it is a valid
coloring and the distinguished edges are all false or all true. -/
theorem mem_monochromaticChoices_iff {α : Type*} [DecidableEq α]
    (E A T : Finset α) (hAE : A ⊆ E) :
    T ∈ monochromaticChoices E A ↔ T ⊆ E ∧ (Disjoint T A ∨ A ⊆ T) := by
  simp only [monochromaticChoices, Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro (h | ⟨U, hU, rfl⟩)
    · exact ⟨(Finset.subset_sdiff.mp h).1, Or.inl (Finset.subset_sdiff.mp h).2⟩
    · exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) hAE,
        Or.inr Finset.subset_union_right⟩
  · rintro ⟨hTE, hdis | hAT⟩
    · exact Or.inl (Finset.subset_sdiff.mpr ⟨hTE, hdis⟩)
    · exact Or.inr ⟨T \ A, Finset.sdiff_subset_sdiff_left A hTE,
        Finset.sdiff_union_of_subset hAT⟩

/-- The union of all monochromatic-clique events in the finite sample space. -/
def badColorings (m r n : ℕ) : Finset (Finset (Finset (Fin m))) :=
  ((Finset.univ : Finset (Fin m)).powersetCard n).biUnion fun S =>
    monochromaticChoices (edges m r) (S.powersetCard r)

/-- The sample space has exactly one element per coloring of the `r`-edges. -/
theorem sample_card (m r : ℕ) :
    (edges m r).powerset.card = 2 ^ Nat.choose m r := by
  simp [edges]

/-- The counted bad samples are exactly the valid colorings that have a
monochromatic `n`-vertex set. -/
theorem mem_badColorings_iff (m r n : ℕ) (T : Finset (Finset (Fin m))) :
    T ∈ badColorings m r n ↔
      T ⊆ edges m r ∧
        ∃ S : Finset (Fin m), S.card = n ∧
          ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = r →
            decide (e ∈ T) = color := by
  classical
  constructor
  · intro hbad
    obtain ⟨S, hS, hchoice⟩ := Finset.mem_biUnion.mp hbad
    have hsub : S.powersetCard r ⊆ edges m r :=
      Finset.powersetCard_mono (Finset.subset_univ S)
    obtain ⟨hTE, hmono⟩ := (mem_monochromaticChoices_iff _ _ _ hsub).mp hchoice
    refine ⟨hTE, S, (Finset.mem_powersetCard.mp hS).2, ?_⟩
    rcases hmono with hdis | hAT
    · refine ⟨false, ?_⟩
      intro e he hecard
      have heA : e ∈ S.powersetCard r := Finset.mem_powersetCard.mpr ⟨he, hecard⟩
      have heT : e ∉ T := fun h => (Finset.disjoint_left.mp hdis h) heA
      simp [heT]
    · refine ⟨true, ?_⟩
      intro e he hecard
      have heT : e ∈ T := hAT (Finset.mem_powersetCard.mpr ⟨he, hecard⟩)
      simp [heT]
  · rintro ⟨hTE, S, hS, color, hmono⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩, ?_⟩
    have hsub : S.powersetCard r ⊆ edges m r :=
      Finset.powersetCard_mono (Finset.subset_univ S)
    apply (mem_monochromaticChoices_iff _ _ _ hsub).mpr
    refine ⟨hTE, ?_⟩
    cases color with
    | false =>
      left
      apply Finset.disjoint_left.mpr
      intro e heT heA
      obtain ⟨hesub, hecard⟩ := Finset.mem_powersetCard.mp heA
      have hh := hmono e hesub hecard
      simp [heT] at hh
    | true =>
      right
      intro e heA
      obtain ⟨hesub, hecard⟩ := Finset.mem_powersetCard.mp heA
      have hh := hmono e hesub hecard
      simpa using hh

/-- The requested union bound: at most `2 * choose m n * 2^(choose m r -
choose n r)` colorings have a monochromatic `n`-set. -/
theorem badColorings_card_le (m r n : ℕ) :
    (badColorings m r n).card ≤
      2 * Nat.choose m n * 2 ^ (Nat.choose m r - Nat.choose n r) := by
  classical
  let sets := (Finset.univ : Finset (Fin m)).powersetCard n
  let f := fun S : Finset (Fin m) => monochromaticChoices (edges m r) (S.powersetCard r)
  have hbound : ∀ S ∈ sets, (f S).card ≤
      2 * 2 ^ (Nat.choose m r - Nat.choose n r) := by
    intro S hS
    have hS' : S.card = n := (Finset.mem_powersetCard.mp hS).2
    have hsub : S.powersetCard r ⊆ edges m r :=
      Finset.powersetCard_mono (Finset.subset_univ S)
    have he := monochromaticChoices_card_le (edges m r) (S.powersetCard r) hsub
    simpa [f, edges, Finset.card_powersetCard, hS'] using he
  calc
    (badColorings m r n).card = (sets.biUnion f).card := rfl
    _ ≤ sets.card * (2 * 2 ^ (Nat.choose m r - Nat.choose n r)) :=
      Finset.card_biUnion_le_card_mul sets f _ hbound
    _ = 2 * Nat.choose m n * 2 ^ (Nat.choose m r - Nat.choose n r) := by
      simp [sets, Finset.card_powersetCard, Nat.mul_assoc, Nat.mul_comm]

/-- If the union bound is strictly less than the whole sample space, some
coloring has no monochromatic `n`-set.  It is extended to all finsets, exactly
as in the definition of `Combinatorics.hypergraphRamsey`. -/
theorem exists_coloring_of_bad_card_lt (m r n : ℕ)
    (hcount : 2 * Nat.choose m n * 2 ^ (Nat.choose m r - Nat.choose n r) <
      2 ^ Nat.choose m r) :
    ∃ c : Finset (Fin m) → Bool,
      ¬ ∃ S : Finset (Fin m), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color := by
  classical
  let E := edges m r
  let bad := badColorings m r n
  have hlt : bad.card < E.powerset.card := by
    calc
      bad.card ≤ 2 * Nat.choose m n * 2 ^ (Nat.choose m r - Nat.choose n r) :=
        badColorings_card_le m r n
      _ < 2 ^ Nat.choose m r := hcount
      _ = E.powerset.card := (sample_card m r).symm
  have hnot : ¬ E.powerset ⊆ bad := fun h => (not_le_of_gt hlt) (Finset.card_le_card h)
  obtain ⟨T, hTE, hTbad⟩ := Finset.not_subset.mp hnot
  have hTsub : T ⊆ E := Finset.mem_powerset.mp hTE
  refine ⟨fun e => decide (e ∈ T), ?_⟩
  intro hmono
  apply hTbad
  exact (mem_badColorings_iff m r n T).mpr ⟨hTsub, hmono⟩

/-- The standard first-moment condition for an `r`-uniform hypergraph. -/
theorem exists_coloring_of_first_moment (m r n : ℕ)
    (h : 2 * Nat.choose m n < 2 ^ Nat.choose n r) :
    ∃ c : Finset (Fin m) → Bool,
      ¬ ∃ S : Finset (Fin m), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = r → c e = color := by
  classical
  by_cases hnm : n ≤ m
  · have hchoose : Nat.choose n r ≤ Nat.choose m r := Nat.choose_le_choose r hnm
    apply exists_coloring_of_bad_card_lt
    calc
      2 * Nat.choose m n * 2 ^ (Nat.choose m r - Nat.choose n r)
          < 2 ^ Nat.choose n r * 2 ^ (Nat.choose m r - Nat.choose n r) :=
            Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = 2 ^ Nat.choose m r := by
        rw [← pow_add]
        congr 1
        omega
  · refine ⟨fun _ => false, ?_⟩
    rintro ⟨S, hS, _, _⟩
    have hn : n ≤ m := by
      simpa [hS] using Finset.card_le_univ S
    exact hnm hn

/-- First-moment criterion for the exact three-uniform Ramsey number. -/
theorem ramsey_three_gt_of_first_moment (m n : ℕ)
    (h : 2 * Nat.choose m n < 2 ^ Nat.choose n 3) :
    m < Combinatorics.hypergraphRamsey 3 n := by
  obtain ⟨c, hc⟩ := exists_coloring_of_first_moment m 3 n h
  exact Erdos564Research.FiniteRamsey.bad_three_coloring_lt c hc

#print axioms sample_card
#print axioms mem_badColorings_iff
#print axioms badColorings_card_le
#print axioms exists_coloring_of_first_moment
#print axioms ramsey_three_gt_of_first_moment

end QuadraticLower
