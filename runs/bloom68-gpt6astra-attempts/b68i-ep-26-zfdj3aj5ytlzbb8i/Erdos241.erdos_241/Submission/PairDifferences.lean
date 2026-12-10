import Submission.MixedSums

/-!
# A finite bound for pair-difference representations

For a strong B₃ set `A` and an integer `t` outside `A - A`, the number of
representations `a + b - sum(q) = t` with `a < b` in `A` and `q ∈ A.sym 2`
is at most half of `A.card`. The negative pair may have repeated entries.
This is only a finite counting lemma, not a sharp asymptotic result.
-/

namespace Erdos241.PairDifferences

open Finset Erdos241.Basic

/-- A record `(a, b, q)` with two ordered positive labels and an unordered
negative pair; repetitions within the negative pair are permitted. -/
abbrev Representation := ℕ × ℕ × Sym ℕ 2

/-- The value of a pair-difference record, with subtraction in the integers. -/
def pairDifference (r : Representation) : ℤ :=
  (r.1 : ℤ) + r.2.1 - ((r.2.2 : Multiset ℕ).sum : ℤ)

/-- All representations of `t` with distinct ordered positive labels. -/
def orderedReps (A : Finset ℕ) (t : ℤ) : Finset Representation :=
  (A ×ˢ (A ×ˢ A.sym 2)).filter fun r ↦ r.1 ≠ r.2.1 ∧ pairDifference r = t

/-- Representations counted once by requiring the positive labels to increase. -/
def increasingReps (A : Finset ℕ) (t : ℤ) : Finset Representation :=
  (A ×ˢ (A ×ˢ A.sym 2)).filter fun r ↦ r.1 < r.2.1 ∧ pairDifference r = t

@[simp] theorem mem_orderedReps {A : Finset ℕ} {t : ℤ} {r : Representation} :
    r ∈ orderedReps A t ↔
      r.1 ∈ A ∧ r.2.1 ∈ A ∧ r.2.2 ∈ A.sym 2 ∧
        r.1 ≠ r.2.1 ∧ pairDifference r = t := by
  simp [orderedReps, and_assoc]

@[simp] theorem mem_increasingReps {A : Finset ℕ} {t : ℤ} {r : Representation} :
    r ∈ increasingReps A t ↔
      r.1 ∈ A ∧ r.2.1 ∈ A ∧ r.2.2 ∈ A.sym 2 ∧
        r.1 < r.2.1 ∧ pairDifference r = t := by
  simp [increasingReps, and_assoc]

/-- Outside `A - A`, the second positive label cannot occur in the negative
pair: cancellation would give a forbidden single difference. No B₃ hypothesis
is needed for this step. -/
theorem notMem_negativePair {A : Finset ℕ} {t : ℤ}
    (ht : ∀ x ∈ A, ∀ y ∈ A, (x : ℤ) - y ≠ t)
    {r : Representation} (hr : r ∈ orderedReps A t) : r.2.1 ∉ r.2.2 := by
  obtain ⟨ha, _, hqA, _, hv⟩ := mem_orderedReps.mp hr
  intro hbq
  change r.2.1 ∈ (r.2.2 : Multiset ℕ) at hbq
  obtain ⟨q, hq⟩ := Multiset.exists_cons_of_mem hbq
  have hcard : q.card = 1 := by
    have hp := Sym.card_coe (s := r.2.2)
    rw [hq, Multiset.card_cons] at hp
    omega
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.mp hcard
  have hz : z ∈ A := Finset.mem_sym_iff.mp hqA z (by
    change z ∈ (r.2.2 : Multiset ℕ)
    rw [hq]
    simp)
  apply ht r.1 ha z hz
  dsimp [pairDifference] at hv
  rw [hq] at hv
  simp only [Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_add] at hv
  omega

/-- For a strong B₃ set, each first positive label occurs in at most one
ordered representation of a difference outside `A - A`. -/
theorem first_injOn_orderedReps {A : Finset ℕ} {t : ℤ}
    (hA : StrongBh 3 A)
    (ht : ∀ x ∈ A, ∀ y ∈ A, (x : ℤ) - y ≠ t) :
    Set.InjOn (fun r : Representation ↦ r.1) (orderedReps A t) := by
  intro r hr s hs hfirst
  change r.1 = s.1 at hfirst
  have hnc := notMem_negativePair ht hr
  obtain ⟨_, hb, hq, _, hv⟩ := mem_orderedReps.mp hr
  obtain ⟨_, hb', hq', _, hv'⟩ := mem_orderedReps.mp hs
  have heq : ((r.2.2 : Multiset ℕ).sum : ℤ) - r.2.1 =
      ((s.2.2 : Multiset ℕ).sum : ℤ) - s.2.1 := by
    dsimp [pairDifference] at hv hv'
    rw [hfirst] at hv
    omega
  obtain ⟨hpairs, hlabels⟩ := Erdos241.MixedSums.noncancelling_mixed_eq hA
    (Sym.card_coe (s := r.2.2)) (Sym.card_coe (s := s.2.2))
    (Finset.mem_sym_iff.mp hq) (Finset.mem_sym_iff.mp hq') hb hb' hnc heq
  exact Prod.ext hfirst (Prod.ext hlabels (Sym.ext hpairs))

/-- Injecting ordered representations into their first labels bounds their
number by the size of the original set. -/
theorem card_orderedReps_le {A : Finset ℕ} {t : ℤ}
    (hA : StrongBh 3 A)
    (ht : ∀ x ∈ A, ∀ y ∈ A, (x : ℤ) - y ≠ t) :
    (orderedReps A t).card ≤ A.card := by
  exact Finset.card_le_card_of_injOn (fun r : Representation ↦ r.1)
    (fun _ hr ↦ (mem_orderedReps.mp hr).1) (first_injOn_orderedReps hA ht)

/-- Swap the positive labels, leaving the unordered negative pair fixed. -/
def swapRep (r : Representation) : Representation := (r.2.1, r.1, r.2.2)

@[simp] theorem swapRep_swapRep (r : Representation) : swapRep (swapRep r) = r := rfl

@[simp] theorem pairDifference_swapRep (r : Representation) :
    pairDifference (swapRep r) = pairDifference r := by
  simp [pairDifference, swapRep, add_comm]

/-- Every ordered representation is either increasing or the swap of an
increasing representation. This partition does not require the B₃ property. -/
theorem orderedReps_eq_union (A : Finset ℕ) (t : ℤ) :
    orderedReps A t = increasingReps A t ∪ (increasingReps A t).image swapRep := by
  ext r
  constructor
  · intro hr
    obtain ⟨ha, hb, hq, hab, hv⟩ := mem_orderedReps.mp hr
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Finset.mem_union_left _ (mem_increasingReps.mpr ⟨ha, hb, hq, hlt, hv⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨swapRep r,
        mem_increasingReps.mpr ⟨hb, ha, hq, hgt, by simpa using hv⟩,
        swapRep_swapRep r⟩
  · intro hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨ha, hb, hq, hab, hv⟩ := mem_increasingReps.mp hr
      exact mem_orderedReps.mpr ⟨ha, hb, hq, ne_of_lt hab, hv⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ha, hb, hq, hab, hv⟩ := mem_increasingReps.mp hs
      exact mem_orderedReps.mpr ⟨hb, ha, hq, ne_of_gt hab, by simpa using hv⟩

/-- Increasing and decreasing representations are disjoint. -/
theorem increasingReps_disjoint_swap (A : Finset ℕ) (t : ℤ) :
    Disjoint (increasingReps A t) ((increasingReps A t).image swapRep) := by
  apply Finset.disjoint_left.mpr
  intro r hr himage
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp himage
  have hlt := (mem_increasingReps.mp hr).2.2.2.1
  have hgt := (mem_increasingReps.mp hs).2.2.2.1
  change s.2.1 < s.1 at hlt
  omega

/-- Exact factor of two between ordered and increasing representations. -/
theorem card_orderedReps_eq_two_mul (A : Finset ℕ) (t : ℤ) :
    (orderedReps A t).card = 2 * (increasingReps A t).card := by
  rw [orderedReps_eq_union,
    Finset.card_union_of_disjoint (increasingReps_disjoint_swap A t),
    Finset.card_image_of_injective _
      (Function.LeftInverse.injective swapRep_swapRep)]
  omega

/-- The support-disjointness counting bound: for a strong B₃ set and a
shift outside `A - A`, twice the number of increasing pair-difference
representations is at most `A.card`. The negative pair may repeat. -/
theorem two_mul_card_increasingReps_le {A : Finset ℕ} {t : ℤ}
    (hA : StrongBh 3 A)
    (ht : ∀ x ∈ A, ∀ y ∈ A, (x : ℤ) - y ≠ t) :
    2 * (increasingReps A t).card ≤ A.card := by
  rw [← card_orderedReps_eq_two_mul]
  exact card_orderedReps_le hA ht

end Erdos241.PairDifferences

