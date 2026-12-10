import Submission.B3

/-!
# Exact reduced mixed-sum counting for strong B₃ sets

For a strong B₃ set `A`, every integer in `2A - A` has exactly one reduced
representation: either `a + b - c`, with an unordered pair (allowing `a = b`)
whose entries are both different from `c`, or an element of `A` itself.
The reduced domain therefore has cardinality `m * m.choose 2 + m`, where
`m = A.card`. Inside `{1, …, N}` its image lies in `[2 - N, 2 * N - 1]`.

This proves `m ^ 3 + 2 * m + 4 ≤ 6 * N + m ^ 2` for `N ≥ 1`.
It is an elementary upper bound, not the sharp leading-constant-one
asymptotic conjecture. This file is independent of `Submission.Spec`,
`Submission.Bounds`, and the Bose–Chowla construction.
-/

open Finset

namespace B3

/-- A denominator and an unordered numerator pair, with no cancellation.
The two numerator entries may coincide with each other. -/
abbrev ReducedMixedPair (A : Finset ℕ) :=
  Σ c : A, Sym {a : A // a ≠ c} 2

/-- Reduced noncancelling pairs, together with the values produced by cancellation. -/
abbrev ReducedMixedDomain (A : Finset ℕ) := ReducedMixedPair A ⊕ A

namespace ReducedMixedPair

/-- Forget the subtype data of the numerator, retaining multiplicities. -/
def numerator {A : Finset ℕ} (x : ReducedMixedPair A) : Multiset ℕ :=
  (x.2 : Multiset {a : A // a ≠ x.1}).map (fun a ↦ a.1.1)

@[simp] theorem numerator_card {A : Finset ℕ} (x : ReducedMixedPair A) :
    x.numerator.card = 2 := by
  simp [numerator]

theorem numerator_mem {A : Finset ℕ} (x : ReducedMixedPair A)
    {a : ℕ} (ha : a ∈ x.numerator) : a ∈ A := by
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
  exact b.1.property

theorem denominator_not_mem {A : Finset ℕ} (x : ReducedMixedPair A) :
    (x.1 : ℕ) ∉ x.numerator := by
  intro hx
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hx
  exact a.property (Subtype.ext ha)

/-- Subtraction is in `ℤ`, never truncated subtraction in `ℕ`. -/
def value {A : Finset ℕ} (x : ReducedMixedPair A) : ℤ :=
  (x.numerator.sum : ℤ) - (x.1 : ℕ)

/-- B₃ uniqueness distinguishes both the denominator and the unordered numerator. -/
theorem value_injective {A : Finset ℕ} (h : IsB3 A) :
    Function.Injective (value (A := A)) := by
  rintro ⟨c, p⟩ ⟨d, q⟩ heq
  have hsum : (numerator ⟨c, p⟩).sum + (d : ℕ) =
      (numerator ⟨d, q⟩).sum + (c : ℕ) := by
    dsimp only [value] at heq
    omega
  obtain ⟨hcd, hpq⟩ := (h.mixed_sum_eq_iff
    (numerator_card ⟨c, p⟩) (numerator_card ⟨d, q⟩)
    (fun _ hx ↦ numerator_mem ⟨c, p⟩ hx)
    (fun _ hx ↦ numerator_mem ⟨d, q⟩ hx)
    c.property d.property (denominator_not_mem ⟨c, p⟩)).mp hsum
  have hcd' : c = d := Subtype.ext hcd
  subst d
  apply congrArg (Sigma.mk c)
  apply Sym.ext
  exact Multiset.map_injective
    (Subtype.val_injective.comp Subtype.val_injective) hpq

/-- A noncancelling value cannot belong to `A`, by the B₂ consequence of B₃. -/
theorem value_ne {A : Finset ℕ} (h : IsB3 A)
    (x : ReducedMixedPair A) (a : A) : x.value ≠ (a : ℕ) := by
  intro heq
  have hsum : x.numerator.sum = (x.1 : ℕ) + (a : ℕ) := by
    dsimp only [value] at heq
    omega
  have hm : x.numerator = (x.1 : ℕ) ::ₘ (a : ℕ) ::ₘ 0 :=
    h.isB2 ⟨a, a.property⟩ _ _ x.numerator_card (by simp)
      (fun _ hx ↦ x.numerator_mem hx)
      (by simp [x.1.property, a.property])
      (by simpa using hsum)
  exact x.denominator_not_mem (by rw [hm]; simp)

end ReducedMixedPair

/-- The integer value of a reduced representation. -/
def reducedMixedValue {A : Finset ℕ} : ReducedMixedDomain A → ℤ
  | Sum.inl x => x.value
  | Sum.inr a => (a : ℕ)

/-- All reduced representations, including the cancellation values, are distinct. -/
theorem IsB3.reducedMixedValue_injective {A : Finset ℕ} (h : IsB3 A) :
    Function.Injective (reducedMixedValue (A := A)) := by
  rintro (x | x) (y | y) hxy
  · exact congrArg Sum.inl (ReducedMixedPair.value_injective h hxy)
  · exact (ReducedMixedPair.value_ne h x y hxy).elim
  · exact (ReducedMixedPair.value_ne h y x hxy.symm).elim
  · apply congrArg Sum.inr
    apply Subtype.ext
    change ((x : ℕ) : ℤ) = ((y : ℕ) : ℤ) at hxy
    exact_mod_cast hxy

/-- Stars and bars over `A` with one element removed; repetitions are counted. -/
theorem card_reducedMixedDomain (A : Finset ℕ) :
    Fintype.card (ReducedMixedDomain A) = A.card * A.card.choose 2 + A.card := by
  classical
  have hc (c : A) : Fintype.card (Sym {a : A // a ≠ c} 2) = A.card.choose 2 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_coe]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨c, c.property⟩
    congr 1
    omega
  simp only [ReducedMixedDomain, ReducedMixedPair, Fintype.card_sum,
    Fintype.card_sigma, hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul]

/-- The ordinary mixed sumset `2A - A`, formed in the integers.
No distinctness conditions are imposed on its three inputs. -/
def mixedSums (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ (A ×ˢ A)).image (fun t ↦ (t.1 : ℤ) + t.2.1 - t.2.2)

@[simp] theorem mem_mixedSums {A : Finset ℕ} {z : ℤ} :
    z ∈ mixedSums A ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, (a : ℤ) + b - c = z := by
  simp only [mixedSums, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, hz⟩
    exact ⟨a, ha, b, hb, c, hc, hz⟩
  · rintro ⟨a, ha, b, hb, c, hc, hz⟩
    exact ⟨(a, b, c), ⟨ha, hb, hc⟩, hz⟩

/-- Reduction is exhaustive: cancellation produces an element of `A`, and
otherwise the unordered numerator lies in the denominator's complement. -/
theorem mixedSums_eq_image_reducedMixedValue (A : Finset ℕ) :
    mixedSums A = Finset.univ.image (reducedMixedValue (A := A)) := by
  classical
  ext z
  rw [mem_mixedSums, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    by_cases hac : a = c
    · subst a
      refine ⟨Sum.inr ⟨b, hb⟩, mem_univ _, ?_⟩
      simp [reducedMixedValue]
    by_cases hbc : b = c
    · subst b
      refine ⟨Sum.inr ⟨a, ha⟩, mem_univ _, ?_⟩
      simp [reducedMixedValue]
    let d : A := ⟨c, hc⟩
    let a' : {a : A // a ≠ d} :=
      ⟨⟨a, ha⟩, fun h ↦ hac (congrArg Subtype.val h)⟩
    let b' : {a : A // a ≠ d} :=
      ⟨⟨b, hb⟩, fun h ↦ hbc (congrArg Subtype.val h)⟩
    let p : Sym {a : A // a ≠ d} 2 := ⟨a' ::ₘ b' ::ₘ 0, by simp⟩
    refine ⟨Sum.inl ⟨d, p⟩, mem_univ _, ?_⟩
    simp [reducedMixedValue, ReducedMixedPair.value, ReducedMixedPair.numerator,
      p, a', b', d]
  · rintro ⟨x | a, _, rfl⟩
    · obtain ⟨a, b, hp⟩ := Multiset.card_eq_two.mp x.numerator_card
      refine ⟨a, x.numerator_mem ?_, b, x.numerator_mem ?_,
        x.1, x.1.property, ?_⟩
      · rw [hp]; simp
      · rw [hp]; simp
      · dsimp only [reducedMixedValue, ReducedMixedPair.value]
        rw [hp]
        simp
    · exact ⟨a, a.property, a, a.property, a, a.property, by simp [reducedMixedValue]⟩

/-- Exact cardinality of `2A - A` for a strong B₃ set, including empty sets. -/
theorem IsB3.mixedSums_card {A : Finset ℕ} (h : IsB3 A) :
    (mixedSums A).card = A.card * A.card.choose 2 + A.card := by
  classical
  rw [mixedSums_eq_image_reducedMixedValue,
    Finset.card_image_of_injective _ h.reducedMixedValue_injective,
    Finset.card_univ, card_reducedMixedDomain]

/-- Every mixed sum lies in the full interval with endpoints `2 - N` and `2N - 1`. -/
theorem mixedSums_subset_Icc {A : Finset ℕ} {N : ℕ} (hAN : A ⊆ Icc 1 N) :
    mixedSums A ⊆ Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1) := by
  intro z hz
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_mixedSums.mp hz
  have ha' := mem_Icc.mp (hAN ha)
  have hb' := mem_Icc.mp (hAN hb)
  have hc' := mem_Icc.mp (hAN hc)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- The integer interval has `3N - 2` points (natural subtraction also handles `N = 0`). -/
theorem mixedSums_card_le {A : Finset ℕ} {N : ℕ} (hAN : A ⊆ Icc 1 N) :
    (mixedSums A).card ≤ 3 * N - 2 := by
  calc
    _ ≤ (Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1)).card :=
      Finset.card_le_card (mixedSums_subset_Icc hAN)
    _ = 3 * N - 2 := by rw [Int.card_Icc]; omega

/-- The exact reduced-mixed-sum counting bound. -/
theorem IsB3.card_mul_choose_two_add_card_le {A : Finset ℕ} {N : ℕ}
    (h : IsB3 A) (hAN : A ⊆ Icc 1 N) :
    A.card * A.card.choose 2 + A.card ≤ 3 * N - 2 := by
  rw [← h.mixedSums_card]
  exact mixedSums_card_le hAN

/-- A subtraction-free polynomial identity for the exact count, valid also at `m = 0`. -/
theorem two_mul_mixed_count (m : ℕ) :
    2 * (m * m.choose 2 + m) + m ^ 2 = m ^ 3 + 2 * m := by
  have hid : (2 : ℚ) * ((m : ℚ) * (m.choose 2 : ℚ) + m) + (m : ℚ) ^ 2 =
      (m : ℚ) ^ 3 + 2 * m := by
    rw [Nat.cast_choose_two]
    ring
  exact_mod_cast hid

/-- For positive interval length, the exact count and the cubic bound are equivalent. -/
theorem mixed_count_le_iff_cubic {m N : ℕ} (hN : 1 ≤ N) :
    m * m.choose 2 + m ≤ 3 * N - 2 ↔ m ^ 3 + 2 * m + 4 ≤ 6 * N + m ^ 2 := by
  have hsub : 3 * N - 2 + 2 = 3 * N := Nat.sub_add_cancel (by omega)
  have hid := two_mul_mixed_count m
  constructor <;> intro h <;> nlinarith

/-- The exact reduced-mixed-sum bound in polynomial form. -/
theorem IsB3.card_cube_add_le {A : Finset ℕ} {N : ℕ}
    (h : IsB3 A) (hAN : A ⊆ Icc 1 N) (hN : 1 ≤ N) :
    A.card ^ 3 + 2 * A.card + 4 ≤ 6 * N + A.card ^ 2 :=
  (mixed_count_le_iff_cubic hN).mp (h.card_mul_choose_two_add_card_le hAN)

/-- The exact counting bound for the attained finite maximum. -/
theorem maxSize_mul_choose_two_add_le (N : ℕ) :
    maxSize N 3 * (maxSize N 3).choose 2 + maxSize N 3 ≤ 3 * N - 2 := by
  obtain ⟨A, hAN, hA, hcard⟩ := maxSize_attained N 3
  rw [hcard]
  exact IsB3.card_mul_choose_two_add_card_le hA hAN

/-- The polynomial bound for the finite maximum on a positive interval. -/
theorem maxSize_cube_add_le {N : ℕ} (hN : 1 ≤ N) :
    maxSize N 3 ^ 3 + 2 * maxSize N 3 + 4 ≤ 6 * N + maxSize N 3 ^ 2 := by
  obtain ⟨A, hAN, hA, hcard⟩ := maxSize_attained N 3
  rw [hcard]
  exact IsB3.card_cube_add_le hA hAN hN

/-- A convenient uniform consequence, improving the elementary `18N` bound.
The empty ambient interval is included; no asymptotic sharpness is asserted. -/
theorem IsB3.card_cube_le_twelve_mul {A : Finset ℕ} {N : ℕ}
    (h : IsB3 A) (hAN : A ⊆ Icc 1 N) : A.card ^ 3 ≤ 12 * N := by
  by_cases hN : 1 ≤ N
  · have hb := h.card_cube_add_le hAN hN
    by_cases hm : 2 ≤ A.card
    · have hs := Nat.mul_le_mul_left (A.card ^ 2) hm
      nlinarith
    · have hm' : A.card ≤ 1 := by omega
      have hsmall : A.card ^ 3 ≤ 1 := by
        simpa using Nat.pow_le_pow_left hm' 3
      omega
  · have hAempty : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have := mem_Icc.mp (hAN ha)
      omega
    simp [hAempty]

/-- A uniform `12N` bound for the maximum, also valid at `N = 0`. -/
theorem maxSize_cube_le_twelve_mul (N : ℕ) : maxSize N 3 ^ 3 ≤ 12 * N := by
  obtain ⟨A, hAN, hA, hcard⟩ := maxSize_attained N 3
  rw [hcard]
  exact IsB3.card_cube_le_twelve_mul hA hAN

end B3
