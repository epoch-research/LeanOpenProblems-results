import Submission.PairDifferenceUpper

/-!
# Order-sensitive displacement of restricted pair matchings

The complements of the two endpoint matchings pay for their displacement.
This is a finite constraint, not the sharp constant-one asymptotic theorem.
-/

namespace Erdos241Research.PairDifference
open Finset

lemma neg_notMem_differences {A : Finset ℕ} {d : ℤ}
    (hd : d ∉ differences A) : -d ∉ differences A := by
  intro h
  obtain ⟨a, ha, b, hb, heq⟩ := mem_differences.mp h
  exact hd (mem_differences.mpr ⟨b, hb, a, ha, by omega⟩)

lemma mem_fiber_swap {A s t : Finset ℕ} {d : ℤ}
    (h : (s, t) ∈ fiber A d) : (t, s) ∈ fiber A (-d) := by
  obtain ⟨hs, ht, heq⟩ := mem_fiber.mp h
  exact mem_fiber.mpr ⟨ht, hs, by omega⟩

lemma negative_pairs_matching {A : Finset ℕ} (hA : IsBh 3 A) {d : ℤ}
    (hd : d ∉ differences A) :
    (fiber A d : Set (Finset ℕ × Finset ℕ)).PairwiseDisjoint Prod.snd := by
  rintro ⟨s, t⟩ hs ⟨u, v⟩ hu hne
  exact positive_pairs_matching hA (neg_notMem_differences hd)
    (mem_fiber_swap hs) (mem_fiber_swap hu)
    (fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))

lemma pairSum_eq_sum (s : Finset ℕ) : pairSum s = ∑ a ∈ s, (a : ℤ) := by
  simp only [pairSum, Finset.sum_val, Nat.cast_sum, id_eq]

/-- A general bound from equal-cardinality complements in a bounded interval. -/
lemma equal_card_sum_displacement {N : ℕ} {A P Q : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hP : P ⊆ A) (hQ : Q ⊆ A)
    (hcard : P.card = Q.card) :
    |(∑ a ∈ P, (a : ℤ)) - ∑ a ∈ Q, (a : ℤ)| ≤
      ((A.card : ℤ) - (P.card : ℤ)) * ((N : ℤ) - 1) := by
  have hpc : (A \ P).card = A.card - P.card := card_sdiff_of_subset hP
  have hqc : (A \ Q).card = A.card - P.card := by
    rw [card_sdiff_of_subset hQ, hcard]
  have hpA : P.card ≤ A.card := card_le_card hP
  have hsizeP : ((A \ P).card : ℤ) = (A.card : ℤ) - (P.card : ℤ) := by
    rw [hpc, Nat.cast_sub hpA]
  have hsizeQ : ((A \ Q).card : ℤ) = (A.card : ℤ) - (P.card : ℤ) := by
    rw [hqc, Nat.cast_sub hpA]
  have bounds (B : Finset ℕ) (hB : B ⊆ A) :
      (B.card : ℤ) ≤ ∑ a ∈ B, (a : ℤ) ∧
        (∑ a ∈ B, (a : ℤ)) ≤ B.card * (N : ℤ) := by
    constructor
    · calc
        (B.card : ℤ) = ∑ _a ∈ B, (1 : ℤ) := by simp
        _ ≤ _ := sum_le_sum fun a ha ↦ by
          have := (mem_Icc.mp (hAN (hB ha))).1
          exact_mod_cast this
    · calc
        _ ≤ ∑ _a ∈ B, (N : ℤ) := sum_le_sum fun a ha ↦ by
          have := (mem_Icc.mp (hAN (hB ha))).2
          exact_mod_cast this
        _ = _ := by simp
  have hp := bounds (A \ P) sdiff_subset
  have hq := bounds (A \ Q) sdiff_subset
  rw [hsizeP] at hp
  rw [hsizeQ] at hq
  have hsumP := sum_sdiff hP (f := fun a : ℕ ↦ (a : ℤ))
  have hsumQ := sum_sdiff hQ (f := fun a : ℕ ↦ (a : ℤ))
  apply abs_le.mpr
  constructor <;> nlinarith

/-- An exact, denominator-free transport bound outside the original difference
set. Signed differences and the interval length are interpreted in `ℤ`. -/
theorem matching_displacement_bound {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) {d : ℤ}
    (hd : d ∉ differences A) :
    (2 * ((N : ℤ) - 1) + |d|) * (count A d : ℤ) ≤
      (A.card : ℤ) * ((N : ℤ) - 1) := by
  let P := (fiber A d).biUnion Prod.fst
  let Q := (fiber A d).biUnion Prod.snd
  have hP : P ⊆ A := by
    intro a ha
    obtain ⟨p, hp, ha⟩ := mem_biUnion.mp ha
    exact (mem_fiber.mp hp).1.1 ha
  have hQ : Q ⊆ A := by
    intro a ha
    obtain ⟨p, hp, ha⟩ := mem_biUnion.mp ha
    exact (mem_fiber.mp hp).2.1.1 ha
  have hpc : P.card = 2 * count A d := by
    rw [card_biUnion (positive_pairs_matching hA hd)]
    calc
      _ = ∑ _p ∈ fiber A d, 2 := sum_congr rfl fun p hp ↦ (mem_fiber.mp hp).1.2
      _ = _ := by simp [count, mul_comm]
  have hqc : Q.card = 2 * count A d := by
    rw [card_biUnion (negative_pairs_matching hA hd)]
    calc
      _ = ∑ _p ∈ fiber A d, 2 := sum_congr rfl fun p hp ↦ (mem_fiber.mp hp).2.1.2
      _ = _ := by simp [count, mul_comm]
  have hsum : (∑ a ∈ P, (a : ℤ)) - ∑ a ∈ Q, (a : ℤ) =
      (count A d : ℤ) * d := by
    rw [sum_biUnion (positive_pairs_matching hA hd),
      sum_biUnion (negative_pairs_matching hA hd), ← sum_sub_distrib]
    calc
      _ = ∑ _p ∈ fiber A d, d := by
        apply sum_congr rfl
        intro p hp
        simpa only [← pairSum_eq_sum] using (mem_fiber.mp hp).2.2
      _ = _ := by simp [count]
  have hb := equal_card_sum_displacement hAN hP hQ (hpc.trans hqc.symm)
  rw [hsum, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hpc] at hb
  push_cast at hb
  nlinarith

/-- A nonzero integer displacement excludes a perfect endpoint matching.
This is a strict finite improvement, not an asymptotic constant improvement. -/
theorem two_mul_count_lt {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : IsBh 3 A) (hAn : A.Nonempty) {d : ℤ}
    (hd : d ∉ differences A) : 2 * count A d < A.card := by
  have hd0 : d ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := hAn
    exact hd (mem_differences.mpr ⟨a, ha, a, ha, by simp [hz]⟩)
  by_contra h
  have heq : 2 * count A d = A.card :=
    le_antisymm (two_mul_count_le hA hd) (Nat.le_of_not_gt h)
  have hk : 0 < A.card := card_pos.mpr hAn
  have hr : (0 : ℤ) < (count A d : ℤ) := by exact_mod_cast (show 0 < count A d by omega)
  have hb := matching_displacement_bound hAN hA hd
  have hc : (A.card : ℤ) = 2 * (count A d : ℤ) := by exact_mod_cast heq.symm
  rw [hc] at hb
  nlinarith [mul_pos (abs_pos.mpr hd0) hr]

end Erdos241Research.PairDifference
