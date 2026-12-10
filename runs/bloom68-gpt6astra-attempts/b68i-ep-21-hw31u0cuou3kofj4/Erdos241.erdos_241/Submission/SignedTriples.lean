/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.BoseChowla

/-!
# Signed triples in a strict B₃ set

We count `a + b - c` in the integers, with an unordered positive pair and with
`c` absent from that pair. Strict B₃ makes these representations unique and
puts their values outside the original set. Repeated positive summands are
allowed throughout.

This gives an exact formula for `|2A - A|` and an elementary finite interval
bound. These results are finite combinatorial infrastructure, not an
asymptotic optimality statement.
-/

namespace BoseChowla.SignedTriples

/-- Off-set signed representations: the negative summand and an unordered
pair, with repetition allowed, from the set with that summand erased. -/
abbrev OffRep (A : Finset ℕ) := Σ c : A, Sym ↥(A.erase (c : ℕ)) 2

/-- The multiset of the two positive summands of an off-set representation. -/
def OffRep.positive {A : Finset ℕ} (r : OffRep A) : Multiset ℕ :=
  (r.2 : Multiset ↥(A.erase (r.1 : ℕ))).map Subtype.val

/-- Its signed value; subtraction is in `ℤ`, not truncated subtraction. -/
def OffRep.value {A : Finset ℕ} (r : OffRep A) : ℤ :=
  (r.positive.sum : ℤ) - (r.1 : ℕ)

@[simp] theorem OffRep.card_positive {A : Finset ℕ} (r : OffRep A) :
    r.positive.card = 2 := by
  simp [OffRep.positive]

theorem OffRep.mem_positive {A : Finset ℕ} (r : OffRep A) {x : ℕ}
    (hx : x ∈ r.positive) : x ∈ A ∧ x ≠ (r.1 : ℕ) := by
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨(Finset.mem_erase.mp y.property).2, (Finset.mem_erase.mp y.property).1⟩

@[simp] theorem OffRep.not_mem_positive {A : Finset ℕ} (r : OffRep A) :
    (r.1 : ℕ) ∉ r.positive := by
  intro hx
  exact (r.mem_positive hx).2 rfl

/-- Multiset recovery for a signed pair whose negative summand does not occur
in its positive pair. Only the first representation needs this restriction. -/
theorem signed_pair_recovery {A : Finset ℕ} (hA : StrictB3 A)
    {p q : Multiset ℕ} {c d : ℕ}
    (hp : p.card = 2) (hq : q.card = 2)
    (hpA : ∀ x ∈ p, x ∈ A) (hqA : ∀ x ∈ q, x ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (hcp : c ∉ p)
    (heq : (p.sum : ℤ) - c = (q.sum : ℤ) - d) :
    c = d ∧ p = q := by
  have hs : d + p.sum = c + q.sum := by omega
  have hm : d ::ₘ p = c ::ₘ q := hA _ _
    (by simp [hp]) (by simp [hq])
    (by intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hd
        · exact hpA x hx)
    (by intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hqA x hx)
    (by simpa only [Multiset.sum_cons] using hs)
  have hcd : c = d := by
    have hm' : c ∈ d ::ₘ p := by rw [hm]; simp
    exact (Multiset.mem_cons.mp hm').resolve_right hcp
  refine ⟨hcd, ?_⟩
  subst d
  exact (Multiset.cons_inj_right c).mp hm

/-- Strict B₃ recovers the negative summand and the unordered positive pair. -/
theorem offRep_value_injective {A : Finset ℕ} (hA : StrictB3 A) :
    Function.Injective (OffRep.value (A := A)) := by
  intro r s hrs
  obtain ⟨hcd, hpq⟩ := signed_pair_recovery hA r.card_positive s.card_positive
    (fun x hx => (r.mem_positive hx).1) (fun x hx => (s.mem_positive hx).1)
    r.1.property s.1.property r.not_mem_positive hrs
  rcases r with ⟨c, p⟩
  rcases s with ⟨d, q⟩
  have hcd' : c = d := Subtype.ext hcd
  subst d
  have hpq' : p = q := by
    apply Sym.ext
    exact Multiset.map_injective Subtype.val_injective hpq
  subst q
  rfl

/-- An off-set signed value cannot be an element of the original set. -/
theorem offRep_value_ne {A : Finset ℕ} (hA : StrictB3 A) (r : OffRep A)
    {x : ℕ} (hx : x ∈ A) : r.value ≠ (x : ℤ) := by
  intro heq
  have hv : (r.positive.sum : ℤ) - (r.1 : ℕ) =
      (({x, (r.1 : ℕ)} : Multiset ℕ).sum : ℤ) - (r.1 : ℕ) := by
    simpa [OffRep.value] using heq
  have hp := (signed_pair_recovery hA r.card_positive (by simp)
    (fun y hy => (r.mem_positive hy).1)
    (by
      intro y hy
      have hy' : y = x ∨ y = (r.1 : ℕ) := by simpa using hy
      rcases hy' with rfl | rfl
      · exact hx
      · exact r.1.property)
    r.1.property r.1.property r.not_mem_positive hv).2
  exact r.not_mem_positive (by rw [hp]; simp)

/-- The off-set domain has `m * choose m 2` elements, including when `A` is empty. -/
theorem card_offRep (A : Finset ℕ) :
    Fintype.card (OffRep A) = A.card * Nat.choose A.card 2 := by
  classical
  rw [Fintype.card_sigma]
  have hc (c : A) : Fintype.card (Sym ↥(A.erase (c : ℕ)) 2) =
      Nat.choose A.card 2 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, Finset.card_erase_of_mem c.property]
    congr 1
    have hm : 0 < A.card := Finset.card_pos.mpr ⟨c, c.property⟩
    omega
  simp_rw [hc]
  simp

/-- The values of off-set signed representations. -/
def offValues (A : Finset ℕ) : Finset ℤ :=
  Finset.univ.image (OffRep.value (A := A))

/-- Off-set signed values have exactly the cardinality of their representations. -/
theorem card_offValues {A : Finset ℕ} (hA : StrictB3 A) :
    (offValues A).card = A.card * Nat.choose A.card 2 := by
  rw [offValues, Finset.card_image_of_injective _ (offRep_value_injective hA),
    Finset.card_univ, card_offRep]

/-- The integer sumset `2A - A`, with all three choices taken independently. -/
def signedSums (A : Finset ℕ) : Finset ℤ :=
  ((A ×ˢ A) ×ˢ A).image (fun t => (t.1.1 : ℤ) + (t.1.2 : ℤ) - (t.2 : ℤ))

@[simp] theorem mem_signedSums {A : Finset ℕ} {z : ℤ} :
    z ∈ signedSums A ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (a : ℤ) + (b : ℤ) - (c : ℤ) = z := by
  simp only [signedSums, Finset.mem_image, Finset.mem_product, Prod.exists]
  aesop

/-- Every off-set representation is a signed triple in the usual sense. -/
theorem offValues_subset_signedSums (A : Finset ℕ) :
    offValues A ⊆ signedSums A := by
  intro z hz
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp r.card_positive
  have ha : a ∈ A := (r.mem_positive (by rw [hab]; simp)).1
  have hb : b ∈ A := (r.mem_positive (by rw [hab]; simp)).1
  apply mem_signedSums.mpr
  refine ⟨a, ha, b, hb, r.1, r.1.property, ?_⟩
  simp [OffRep.value, hab]

/-- All signed triples are either in `A` or have an off-set representation. -/
theorem signedSums_eq_union (A : Finset ℕ) :
    signedSums A = A.image (fun a : ℕ => (a : ℤ)) ∪ offValues A := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_signedSums.mp hz
    by_cases hac : a = c
    · subst c
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨b, hb, by omega⟩
    by_cases hbc : b = c
    · subst c
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨a, ha, by omega⟩
    apply Finset.mem_union_right
    let a' : ↥(A.erase c) := ⟨a, Finset.mem_erase.mpr ⟨hac, ha⟩⟩
    let b' : ↥(A.erase c) := ⟨b, Finset.mem_erase.mpr ⟨hbc, hb⟩⟩
    let r : OffRep A := ⟨⟨c, hc⟩, ⟨{a', b'}, by simp⟩⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by
      simp [OffRep.value, OffRep.positive, r, a', b']⟩
  · apply Finset.union_subset
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact mem_signedSums.mpr ⟨a, ha, a, ha, a, ha, by omega⟩
    · exact offValues_subset_signedSums A

/-- The two parts of the signed sumset are disjoint for a strict B₃ set. -/
theorem disjoint_image_offValues {A : Finset ℕ} (hA : StrictB3 A) :
    Disjoint (A.image (fun a : ℕ => (a : ℤ))) (offValues A) := by
  apply Finset.disjoint_left.mpr
  intro z hz ho
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ho
  exact offRep_value_ne hA r ha hr

/-- Exact generic cardinality of `2A - A`. No nonemptiness or interval assumption
is needed, and doubled positive summands are included. -/
theorem card_signedSums {A : Finset ℕ} (hA : StrictB3 A) :
    (signedSums A).card = A.card + A.card * Nat.choose A.card 2 := by
  rw [signedSums_eq_union, Finset.card_union_of_disjoint (disjoint_image_offValues hA),
    Finset.card_image_of_injective _ Nat.cast_injective, card_offValues hA]

/-- The signed sumset of a set in `[1, N]` lies in the integer interval
`[2 - N, 2N - 1]`. This also holds when `N = 0` (both sets are empty). -/
theorem signedSums_subset_Icc {A : Finset ℕ} {N : ℕ}
    (hAN : A ⊆ Finset.Icc 1 N) :
    signedSums A ⊆ Finset.Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  intro z hz
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_signedSums.mp hz
  have ha' := Finset.mem_Icc.mp (hAN ha)
  have hb' := Finset.mem_Icc.mp (hAN hb)
  have hc' := Finset.mem_Icc.mp (hAN hc)
  apply Finset.mem_Icc.mpr
  constructor <;> omega

/-- Exact interval capacity, with natural subtraction on the right; valid also
for `N = 0`, without assuming that the integer interval is nonempty. -/
theorem card_signed_interval (N : ℕ) :
    (Finset.Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1)).card = 3 * N - 2 := by
  rw [Int.card_Icc]
  omega

/-- **Finite signed-triple bound.** For a strict B₃ subset of `[1, N]`, the
original elements and all off-set signed values occupy distinct positions in
an interval of cardinality `3N - 2`. No positivity assumption on `N` is needed. -/
theorem finite_bound {A : Finset ℕ} {N : ℕ} (hA : StrictB3 A)
    (hAN : A ⊆ Finset.Icc 1 N) :
    A.card + A.card * Nat.choose A.card 2 ≤ 3 * N - 2 := by
  calc
    A.card + A.card * Nat.choose A.card 2 = (signedSums A).card :=
      (card_signedSums hA).symm
    _ ≤ (Finset.Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1)).card :=
      Finset.card_le_card (signedSums_subset_Icc hAN)
    _ = 3 * N - 2 := card_signed_interval N

/-- Exact natural-number polynomial conversion. Distributivity over truncated
subtraction proves the identity even for `m = 0`; no illicit cancellation of
natural subtraction or division is used. -/
theorem cubic_identity (m : ℕ) :
    m ^ 3 - m ^ 2 + 2 * m = 2 * (m + m * Nat.choose m 2) := by
  have hchoose : 2 * Nat.choose m 2 = m * (m - 1) := by
    simpa [Nat.descFactorial_succ, mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose m 2).symm
  calc
    m ^ 3 - m ^ 2 + 2 * m = m * (m * (m - 1)) + 2 * m := by
      simp [Nat.mul_sub, pow_succ, mul_assoc]
    _ = 2 * (m + m * Nat.choose m 2) := by rw [← hchoose]; ring

/-- Polynomial form of the exact cardinality of `2A - A`, entirely in `ℕ`. -/
theorem two_mul_card_signedSums {A : Finset ℕ} (hA : StrictB3 A) :
    2 * (signedSums A).card = A.card ^ 3 - A.card ^ 2 + 2 * A.card := by
  rw [card_signedSums hA, cubic_identity]

/-- Equivalently, `|2A - A| = (m³ - m² + 2m) / 2`, with natural arithmetic. -/
theorem card_signedSums_eq_cubic_div_two {A : Finset ℕ} (hA : StrictB3 A) :
    (signedSums A).card = (A.card ^ 3 - A.card ^ 2 + 2 * A.card) / 2 := by
  rw [← two_mul_card_signedSums hA, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- **Cubic finite bound**, in natural-number arithmetic, including `N = 0`.
It is exactly twice `finite_bound`, with truncation accounted for. -/
theorem cubic_bound {A : Finset ℕ} {N : ℕ} (hA : StrictB3 A)
    (hAN : A ⊆ Finset.Icc 1 N) :
    A.card ^ 3 - A.card ^ 2 + 2 * A.card ≤ 6 * N - 4 := by
  rw [cubic_identity]
  calc
    2 * (A.card + A.card * Nat.choose A.card 2) ≤ 2 * (3 * N - 2) :=
      Nat.mul_le_mul_left 2 (finite_bound hA hAN)
    _ = 6 * N - 4 := by omega

end BoseChowla.SignedTriples
