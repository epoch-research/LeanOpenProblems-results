import FormalConjecturesUtil

/-! # Passing between integer ideals and ordinary congruences -/

namespace Erdos7

open Set
open scoped Pointwise

/-- An indexed family with positive distinct odd integer moduli. -/
structure Family where
  ι : Type
  [finiteIndex : Fintype ι]
  m : ι → ℕ
  a : ι → ℤ
  large : ∀ i, 1 < m i
  odd : ∀ i, Odd (m i)
  inj : Function.Injective m

/-- Every integer satisfies at least one congruence. -/
def Family.Covers (F : Family) : Prop := ∀ x : ℤ, ∃ i, (F.m i : ℤ) ∣ x - F.a i

private theorem mem_coset (n : ℕ) (x a : ℤ) :
    x ∈ ({a} : Set ℤ) + (Ideal.span {(n : ℤ)} : Ideal ℤ) ↔ (n : ℤ) ∣ x - a := by
  rw [Set.mem_add]
  constructor
  · rintro ⟨_, rfl, b, hb, rfl⟩
    rw [add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mp hb
  · intro h
    exact ⟨a, rfl, x-a, Ideal.mem_span_singleton.mpr h, add_sub_cancel _ _⟩

private theorem odd_ideal (n : ℕ) :
    (¬ Ideal.span {(n : ℤ)} ≤ Ideal.span {2}) ↔ Odd n := by
  rw [Ideal.span_singleton_le_span_singleton, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact not_congr Int.natCast_dvd_natCast

private theorem norm_span (I : Ideal ℤ) :
    Ideal.span {((Submodule.IsPrincipal.generator I).natAbs : ℤ)} = I := by
  refine Eq.trans ?_ (Ideal.span_singleton_generator I)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs, Int.natAbs_natCast]

/-- The ideal formulation is equivalent to the natural-number modulus formulation. -/
theorem family_iff :
    (∃ (C : StrictCoveringSystem ℤ), ∀ i,
      ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤) ↔
      ∃ F : Family, F.Covers := by
  constructor
  · rintro ⟨C, hC⟩
    let m (i : C.ι) := (Submodule.IsPrincipal.generator (C.moduli i)).natAbs
    have hm (i : C.ι) : Ideal.span {(m i : ℤ)} = C.moduli i := norm_span _
    let _ := C.fintypeIndex
    refine ⟨⟨C.ι, m, C.residue, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      have h0 := C.ne_bot i
      have h1 := C.ne_top i
      rw [← hm] at h0 h1
      have hn : m i ≠ 0 := by intro h; apply h0; simp [h]
      have ho : m i ≠ 1 := by intro h; apply h1; simp [h]
      omega
    · intro i
      rw [← odd_ideal, hm]
      exact (hC i).1
    · intro i j h
      apply C.injective_moduli
      rw [← hm, ← hm, h]
    · intro x
      have hx : x ∈ ⋃ i, ({C.residue i} : Set ℤ) + (C.moduli i : Set ℤ) := by
        rw [C.unionCovers]
        trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [← hm i] at hi
      exact ⟨i, (mem_coset (m i) x _).mp hi⟩
  · rintro ⟨F, hF⟩
    have ht (i : F.ι) : Ideal.span {(F.m i : ℤ)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_dvd_one]
      intro h
      have h' : F.m i ∣ 1 := Int.natCast_dvd_natCast.mp h
      exact (not_le_of_gt (F.large i)) (Nat.le_of_dvd Nat.one_pos h')
    let _ := F.finiteIndex
    refine ⟨⟨⟨F.ι, F.a, fun i ↦ Ideal.span {(F.m i : ℤ)}, ?_, ?_, ht⟩,
      ?_⟩, fun i ↦ ⟨(odd_ideal _).mpr (F.odd i), ht i⟩⟩
    · apply Set.eq_univ_of_forall
      intro x
      obtain ⟨i, h⟩ := hF x
      exact Set.mem_iUnion.mpr ⟨i, (mem_coset _ _ _).mpr h⟩
    · intro i
      rw [Ne, Ideal.span_singleton_eq_bot, Int.natCast_eq_zero]
      exact (Nat.zero_lt_of_lt (F.large i)).ne'
    · intro i j h
      apply F.inj
      simpa only [Int.natAbs_natCast] using
        (Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp h))

end Erdos7
