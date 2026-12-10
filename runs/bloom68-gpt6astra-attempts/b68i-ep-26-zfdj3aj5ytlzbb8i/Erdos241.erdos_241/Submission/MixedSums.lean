import Submission.Basic

/-!
# Mixed sums of strong B₃ sets

For a strong B₃ set `A` of natural numbers, the integer mixed sumset `2A - A`
has exactly `m + m^2 * (m - 1) / 2` elements, where `m = A.card`.
The positive entries form a multiset of cardinality two, so repetitions are
allowed throughout. A representation is noncancelling if its negative entry
does not occur among its positive entries.

Only elementary finite counting is used. This file is independent of the
specification and makes no assertion resolving an asymptotic conjecture.
-/

namespace Erdos241.MixedSums

open Finset Erdos241.Basic
open scoped Pointwise

/-- The integer value of a negative entry and an unordered positive pair. -/
def mixedValue (r : ℕ × Sym ℕ 2) : ℤ :=
  ((r.2 : Multiset ℕ).sum : ℤ) - (r.1 : ℤ)

/-- The mixed sumset `2A - A`, computed in the integers, not with truncated
natural-number subtraction. -/
def mixedSums (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A.sym 2).image mixedValue

/-- Representations whose negative entry does not occur in the positive pair.
The two positive entries may still be equal to each other. -/
def noncancellingReps (A : Finset ℕ) : Finset (ℕ × Sym ℕ 2) :=
  (A ×ˢ A.sym 2).filter fun r ↦ r.1 ∉ r.2

@[simp] theorem mem_noncancellingReps {A : Finset ℕ} {r : ℕ × Sym ℕ 2} :
    r ∈ noncancellingReps A ↔ r.1 ∈ A ∧ r.2 ∈ A.sym 2 ∧ r.1 ∉ r.2 := by
  simp [noncancellingReps, and_assoc]

/-- Equality of mixed sums gives equality of triples. The absence of the
negative entry from the first positive multiset then identifies both parts.
No distinctness assumption on the two positive entries is made; indeed only
the first representation needs to be assumed noncancelling. -/
theorem noncancelling_mixed_eq {A : Finset ℕ} (hA : StrongBh 3 A)
    {p q : Multiset ℕ} {c d : ℕ}
    (hp : p.card = 2) (hq : q.card = 2)
    (hpA : ∀ x ∈ p, x ∈ A) (hqA : ∀ x ∈ q, x ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hcp : c ∉ p)
    (heq : (p.sum : ℤ) - c = (q.sum : ℤ) - d) :
    p = q ∧ c = d := by
  have hsum : (d ::ₘ p).sum = (c ::ₘ q).sum := by
    simp only [Multiset.sum_cons]
    omega
  have htriple : d ::ₘ p = c ::ₘ q :=
    hA _ _ (by simp [hp]) (by simp [hq])
      (by simpa only [Multiset.mem_cons, forall_eq_or_imp] using And.intro hd hpA)
      (by simpa only [Multiset.mem_cons, forall_eq_or_imp] using And.intro hc hqA)
      hsum
  have hcd : c = d := by
    have hmem : c ∈ d ::ₘ p := htriple.symm ▸ Multiset.mem_cons_self c q
    exact (Multiset.mem_cons.mp hmem).resolve_right hcp
  subst d
  exact ⟨(Multiset.cons_inj_right c).mp htriple, rfl⟩

/-- The mixed-value map is injective on all noncancelling representations. -/
theorem mixedValue_injOn {A : Finset ℕ} (hA : StrongBh 3 A) :
    Set.InjOn mixedValue (noncancellingReps A) := by
  intro r hr s hs heq
  rcases mem_noncancellingReps.mp hr with ⟨hc, hp, hcp⟩
  rcases mem_noncancellingReps.mp hs with ⟨hd, hq, _⟩
  obtain ⟨hpq, hcd⟩ := noncancelling_mixed_eq hA
    (Sym.card_coe (s := r.2)) (Sym.card_coe (s := s.2))
    (Finset.mem_sym_iff.mp hp) (Finset.mem_sym_iff.mp hq) hc hd hcp heq
  exact Prod.ext hcd (Sym.ext hpq)

/-- A noncancelling mixed sum cannot be an element of `A` itself. -/
theorem mixedValue_ne_of_mem {A : Finset ℕ} (hA : StrongBh 3 A)
    {r : ℕ × Sym ℕ 2} (hr : r ∈ noncancellingReps A)
    {a : ℕ} (ha : a ∈ A) : mixedValue r ≠ (a : ℤ) := by
  rcases mem_noncancellingReps.mp hr with ⟨hc, hp, hcp⟩
  intro heq
  have hsum : (r.2 : Multiset ℕ).sum = ({r.1, a} : Multiset ℕ).sum := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    dsimp [mixedValue] at heq
    omega
  have hpq : (r.2 : Multiset ℕ) = {r.1, a} :=
    hA.b3_to_b2 _ _ Sym.card_coe (by simp)
      (Finset.mem_sym_iff.mp hp)
      (by simpa only [Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton, forall_eq_or_imp, forall_eq] using And.intro hc ha)
      hsum
  apply hcp
  change r.1 ∈ (r.2 : Multiset ℕ)
  rw [hpq]
  simp

/-- Membership in `mixedSums` is exactly an integer expression `a + b - c`
with all three entries in `A`, without any distinctness restriction. -/
theorem mem_mixedSums {A : Finset ℕ} {z : ℤ} :
    z ∈ mixedSums A ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (a : ℤ) + b - c = z := by
  constructor
  · intro hz
    obtain ⟨⟨c, p⟩, hrep, hz⟩ := Finset.mem_image.mp hz
    obtain ⟨hc, hp⟩ := Finset.mem_product.mp hrep
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp (Sym.card_coe (s := p))
    have ha : a ∈ A := Finset.mem_sym_iff.mp hp a (by
      change a ∈ (p : Multiset ℕ)
      rw [hab]
      simp)
    have hb : b ∈ A := Finset.mem_sym_iff.mp hp b (by
      change b ∈ (p : Multiset ℕ)
      rw [hab]
      simp)
    exact ⟨a, ha, b, hb, c, hc, by simpa [mixedValue, hab] using hz⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    refine Finset.mem_image.mpr ⟨(c, Sym.mk {a, b} (by simp)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hc, Finset.mem_sym_iff.mpr (by
        simpa only [Sym.mem_mk, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton, forall_eq_or_imp, forall_eq] using And.intro ha hb)⟩
    · simp [mixedValue]

/-- The representation-based definition is the usual pointwise sum-difference
of the integer image of `A`. -/
theorem mixedSums_eq_add_sub (A : Finset ℕ) :
    mixedSums A =
      (A.image (fun a : ℕ ↦ (a : ℤ)) + A.image (fun a : ℕ ↦ (a : ℤ))) -
        A.image (fun a : ℕ ↦ (a : ℤ)) := by
  ext z
  simp only [mem_mixedSums, Finset.mem_sub, Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact ⟨(a : ℤ) + b, ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, rfl⟩,
      c, ⟨c, hc, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩,
      _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, c, hc, rfl⟩

/-- Cancelled representations produce elements of `A`; the remaining
representations give the other part of the mixed sumset. This decomposition
holds for every finite set, without a B₃ hypothesis. -/
theorem mixedSums_eq_union (A : Finset ℕ) :
    mixedSums A = A.image (fun a : ℕ ↦ (a : ℤ)) ∪
      (noncancellingReps A).image mixedValue := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    by_cases hc : r.1 ∈ r.2
    · apply Finset.mem_union_left
      change r.1 ∈ (r.2 : Multiset ℕ) at hc
      obtain ⟨q, hq⟩ := Multiset.exists_cons_of_mem hc
      have hcard : q.card = 1 := by
        have hp := Sym.card_coe (s := r.2)
        rw [hq, Multiset.card_cons] at hp
        omega
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
      have ha : a ∈ A := Finset.mem_sym_iff.mp (Finset.mem_product.mp hr).2 a (by
        change a ∈ (r.2 : Multiset ℕ)
        rw [hq]
        simp)
      exact Finset.mem_image.mpr ⟨a, ha, by simp [mixedValue, hq]⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨hr, hc⟩, rfl⟩)
  · apply Finset.union_subset
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact mem_mixedSums.mpr ⟨a, ha, a, ha, a, ha, by omega⟩
    · exact Finset.image_subset_image (Finset.filter_subset _ _)

/-- For a strong B₃ set the two parts of the mixed-sum decomposition are disjoint. -/
theorem mixedSums_parts_disjoint {A : Finset ℕ} (hA : StrongBh 3 A) :
    Disjoint (A.image (fun a : ℕ ↦ (a : ℤ)))
      ((noncancellingReps A).image mixedValue) := by
  apply Finset.disjoint_left.mpr
  intro z hzA hzR
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzA
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hzR
  exact mixedValue_ne_of_mem hA hr ha heq

/-- Removing a fixed possible negative entry from the positive pairs is the
same as taking the symmetric square of the set with that entry erased. -/
theorem sym_two_filter_notMem (A : Finset ℕ) (c : ℕ) :
    (A.sym 2).filter (fun p ↦ c ∉ p) = (A.erase c).sym 2 := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_sym_iff, Finset.mem_erase]
  constructor
  · rintro ⟨hA, hc⟩ a ha
    exact ⟨fun heq ↦ hc (heq ▸ ha), hA a ha⟩
  · intro h
    exact ⟨fun a ha ↦ (h a ha).2, fun hc ↦ (h c hc).1 rfl⟩

/-- There are `m * choose m 2` noncancelling representations. For each of the
`m` negative entries, choose an unordered pair with repetition from the other
`m - 1` entries. -/
theorem card_noncancellingReps (A : Finset ℕ) :
    (noncancellingReps A).card = A.card * A.card.choose 2 := by
  calc
    (noncancellingReps A).card =
        ∑ c ∈ A, ((A.sym 2).filter (fun p ↦ c ∉ p)).card := by
      simp only [noncancellingReps, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.sum_product]
    _ = ∑ c ∈ A, ((A.erase c).sym 2).card := by
      simp_rw [sym_two_filter_notMem]
    _ = ∑ _c ∈ A, A.card.choose 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [card_sym_eq_choose, Finset.card_erase_of_mem hc]
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨c, hc⟩
      congr 1
      omega
    _ = A.card * A.card.choose 2 := by simp

/-- Exact cardinality in division-free binomial form. -/
theorem card_mixedSums_choose {A : Finset ℕ} (hA : StrongBh 3 A) :
    (mixedSums A).card = A.card + A.card * A.card.choose 2 := by
  rw [mixedSums_eq_union, Finset.card_union_of_disjoint (mixedSums_parts_disjoint hA),
    Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_image_of_injOn (mixedValue_injOn hA), card_noncancellingReps]

/-- A doubled count, with no division. -/
theorem two_mul_card_noncancellingReps (A : Finset ℕ) :
    2 * (noncancellingReps A).card = A.card ^ 2 * (A.card - 1) := by
  have hchoose : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
    simpa [Nat.descFactorial, Nat.factorial, mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose A.card 2).symm
  rw [card_noncancellingReps]
  calc
    2 * (A.card * A.card.choose 2) = A.card * (2 * A.card.choose 2) := by ring
    _ = A.card * (A.card * (A.card - 1)) := by rw [hchoose]
    _ = A.card ^ 2 * (A.card - 1) := by ring

/-- The exact number of noncancelling representations, including repetitions
in the positive pair. Natural division here is exact. -/
theorem card_noncancellingReps_eq (A : Finset ℕ) :
    (noncancellingReps A).card = A.card ^ 2 * (A.card - 1) / 2 := by
  have h := congrArg (fun n : ℕ ↦ n / 2) (two_mul_card_noncancellingReps A)
  simpa using h

/-- Exact cardinality of the integer mixed sumset `2A - A`. This also covers
the empty set and singletons. -/
theorem card_mixedSums {A : Finset ℕ} (hA : StrongBh 3 A) :
    (mixedSums A).card = A.card + A.card ^ 2 * (A.card - 1) / 2 := by
  rw [card_mixedSums_choose hA, ← card_noncancellingReps, card_noncancellingReps_eq]

/-- Division-free polynomial form of the exact mixed-sum cardinality. -/
theorem two_mul_card_mixedSums {A : Finset ℕ} (hA : StrongBh 3 A) :
    2 * (mixedSums A).card = A.card ^ 3 - A.card ^ 2 + 2 * A.card := by
  have hcount := two_mul_card_noncancellingReps A
  rw [card_noncancellingReps] at hcount
  have hpoly : A.card ^ 3 - A.card ^ 2 = A.card ^ 2 * (A.card - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
  rw [card_mixedSums_choose hA, hpoly]
  omega

/-- Mixed sums of elements of `[1,N]` lie in the integer interval
`[2 - N, 2*N - 1]`. -/
theorem mixedSums_subset_Icc {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Icc 1 N) :
    mixedSums A ⊆ Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  intro z hz
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_mixedSums.mp hz
  have haN := Finset.mem_Icc.mp (hAN ha)
  have hbN := Finset.mem_Icc.mp (hAN hb)
  have hcN := Finset.mem_Icc.mp (hAN hc)
  apply Finset.mem_Icc.mpr
  constructor <;> omega

/-- The containing interval has `3*N - 2` integer points. At `N = 0` both
the interval and this natural-number expression are empty/zero. -/
theorem card_mixedSum_interval (N : ℕ) :
    (Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1)).card = 3 * N - 2 := by
  rw [Int.card_Icc]
  omega

/-- The elementary interval upper bound for the mixed sumset. -/
theorem card_mixedSums_le {N : ℕ} {A : Finset ℕ} (hAN : A ⊆ Icc 1 N) :
    (mixedSums A).card ≤ 3 * N - 2 := by
  simpa only [card_mixedSum_interval] using Finset.card_le_card (mixedSums_subset_Icc hAN)

/-- The exact mixed-sum count bounded by the length of its containing interval. -/
theorem card_mixed_count_le {N : ℕ} {A : Finset ℕ}
    (hA : StrongBh 3 A) (hAN : A ⊆ Icc 1 N) :
    A.card + A.card ^ 2 * (A.card - 1) / 2 ≤ 3 * N - 2 := by
  rw [← card_mixedSums hA]
  exact card_mixedSums_le hAN

/-- The improved elementary cubic upper bound for a nonempty ambient interval:
`m^3 - m^2 + 2*m ≤ 6*N - 4`. -/
theorem card_cubic_le {N : ℕ} {A : Finset ℕ}
    (hA : StrongBh 3 A) (hAN : A ⊆ Icc 1 N) (hN : 1 ≤ N) :
    A.card ^ 3 - A.card ^ 2 + 2 * A.card ≤ 6 * N - 4 := by
  have hcount := two_mul_card_mixedSums hA
  have hbound := card_mixedSums_le hAN
  omega

/-- A robust version of the improved bound, with no positivity hypothesis
on the ambient endpoint: `m^3 ≤ 6*N + m^2`. -/
theorem card_cube_le {N : ℕ} {A : Finset ℕ}
    (hA : StrongBh 3 A) (hAN : A ⊆ Icc 1 N) :
    A.card ^ 3 ≤ 6 * N + A.card ^ 2 := by
  have hcount := two_mul_card_mixedSums hA
  have hbound := card_mixedSums_le hAN
  omega

/-- The improved cubic bound for the attained extremal cardinality. -/
theorem intervalMax_cubic_le {N : ℕ} (hN : 1 ≤ N) :
    intervalMax N 3 ^ 3 - intervalMax N 3 ^ 2 + 2 * intervalMax N 3 ≤ 6 * N - 4 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_intervalMax N 3
  rw [← hcard]
  exact card_cubic_le hA hAN hN

/-- The robust improved bound for the extremal function, valid also at zero. -/
theorem intervalMax_cube_le (N : ℕ) :
    intervalMax N 3 ^ 3 ≤ 6 * N + intervalMax N 3 ^ 2 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_intervalMax N 3
  rw [← hcard]
  exact card_cube_le hA hAN

end Erdos241.MixedSums
