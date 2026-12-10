import FormalConjecturesUtil

/-!
# Fourth roots modulo powers of three

For every `h ≥ 1` and `A ≡ 1 (mod 3)`, there is a unique fourth root of `A`
in `[0, 3 ^ h)` that is congruent to one modulo three. Both integer and
natural-number versions are provided.

The elementary lifting step replaces `x` by `y = x + A - x ^ 4`. The identity
`y ^ 4 - A = (A - x ^ 4) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 - 1)`
adds a factor of three to the error. Uniqueness follows from the usual
factorization of the difference of fourth powers.

This is a modular-arithmetic helper only. It does not assert the general
polynomial-growth conclusion of Erdős Problem 322 and does not import
`Submission.Spec`.
-/

namespace Erdos322

/-- One elementary lift, before choosing a bounded representative. -/
private theorem quartic_lift_step (A x : ℤ) (h : ℕ)
    (hA : A ≡ 1 [ZMOD 3]) (hx : x ≡ 1 [ZMOD 3])
    (hxA : x ^ 4 ≡ A [ZMOD (3 : ℤ) ^ h]) :
    ∃ y : ℤ, y ≡ 1 [ZMOD 3] ∧ y ^ 4 ≡ A [ZMOD (3 : ℤ) ^ (h + 1)] := by
  let y := x + A - x ^ 4
  have hy : y ≡ 1 [ZMOD 3] := by
    simpa [y] using (hx.add hA).sub (hx.pow 4)
  have hfactor : y ^ 4 - A = (A - x ^ 4) *
      (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 - 1) := by
    have hyx : y - x = A - x ^ 4 := by dsimp [y]; ring
    calc
      y ^ 4 - A = (y - x) *
          (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) - (A - x ^ 4) := by ring
      _ = _ := by rw [hyx]; ring
  have hs : y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 - 1 ≡ 0 [ZMOD 3] :=
    (((((hy.pow 3).add ((hy.pow 2).mul hx)).add (hy.mul (hx.pow 2))).add
      (hx.pow 3)).sub (Int.ModEq.refl 1)).trans (by decide)
  refine ⟨y, hy, Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
  rw [hfactor, pow_succ]
  exact mul_dvd_mul hxA.dvd (Int.modEq_zero_iff_dvd.mp hs)

/-- Iterating the lift gives an integer root at every power of three. -/
private theorem quartic_root_unbounded (A : ℤ) (hA : A ≡ 1 [ZMOD 3]) (h : ℕ) :
    ∃ x : ℤ, x ≡ 1 [ZMOD 3] ∧ x ^ 4 ≡ A [ZMOD (3 : ℤ) ^ h] := by
  induction h with
  | zero => exact ⟨1, Int.ModEq.rfl, by simp [Int.ModEq]⟩
  | succ h ih =>
    obtain ⟨x, hx, hxA⟩ := ih
    exact quartic_lift_step A x h hA hx hxA

/-- Bounded integer fourth roots modulo powers of three. -/
theorem exists_quartic_root_int (h : ℕ) (hh : 1 ≤ h) (A : ℤ)
    (hA : A ≡ 1 [ZMOD 3]) :
    ∃ x : ℤ, 0 ≤ x ∧ x < (3 : ℤ) ^ h ∧
      x ≡ 1 [ZMOD 3] ∧ x ^ 4 ≡ A [ZMOD (3 : ℤ) ^ h] := by
  obtain ⟨x, hx, hxA⟩ := quartic_root_unbounded A hA h
  have hp : (0 : ℤ) < 3 ^ h := by positivity
  have hm := Int.mod_modEq x ((3 : ℤ) ^ h)
  refine ⟨x % (3 : ℤ) ^ h, Int.emod_nonneg _ (ne_of_gt hp),
    Int.emod_lt_of_pos _ hp, ?_, (hm.pow 4).trans hxA⟩
  exact (hm.of_dvd (dvd_pow_self (3 : ℤ) (by omega))).trans hx

/-- Bounded natural fourth roots, also allowing an integer right-hand side. -/
theorem exists_quartic_root_nat_int (h : ℕ) (hh : 1 ≤ h) (A : ℤ)
    (hA : A ≡ 1 [ZMOD 3]) :
    ∃ x : ℕ, x < 3 ^ h ∧ x ≡ 1 [MOD 3] ∧
      (x : ℤ) ^ 4 ≡ A [ZMOD (3 : ℤ) ^ h] := by
  obtain ⟨x, hx0, hxb, hx3, hxA⟩ := exists_quartic_root_int h hh A hA
  refine ⟨x.toNat, ?_, ?_, ?_⟩
  · exact (Int.toNat_lt hx0).mpr (by exact_mod_cast hxb)
  · apply Int.natCast_modEq_iff.mp
    simpa only [Int.toNat_of_nonneg hx0, Nat.cast_one, Nat.cast_ofNat] using hx3
  · simpa only [Int.toNat_of_nonneg hx0] using hxA

/-- Every natural number congruent to one modulo three has a fourth root
congruent to one modulo three, in the standard range modulo `3 ^ h`. -/
theorem exists_quartic_root_nat (h : ℕ) (hh : 1 ≤ h) (A : ℕ)
    (hA : A ≡ 1 [MOD 3]) :
    ∃ x : ℕ, x < 3 ^ h ∧ x ≡ 1 [MOD 3] ∧ x ^ 4 ≡ A [MOD 3 ^ h] := by
  have hA' : (A : ℤ) ≡ 1 [ZMOD 3] := Int.natCast_modEq_iff.mpr hA
  obtain ⟨x, hxb, hx3, hxA⟩ := exists_quartic_root_nat_int h hh A hA'
  refine ⟨x, hxb, hx3, Int.natCast_modEq_iff.mp ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hxA

/-- Fourth powers are injective on integer residue classes congruent to one
modulo three. -/
theorem quartic_root_modEq_unique_int (h : ℕ) {x y : ℤ}
    (hx : x ≡ 1 [ZMOD 3]) (hy : y ≡ 1 [ZMOD 3])
    (hxy : x ^ 4 ≡ y ^ 4 [ZMOD (3 : ℤ) ^ h]) :
    x ≡ y [ZMOD (3 : ℤ) ^ h] := by
  let s := y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3
  have hs : s ≡ 1 [ZMOD 3] :=
    ((((hy.pow 3).add ((hy.pow 2).mul hx)).add (hy.mul (hx.pow 2))).add
      (hx.pow 3)).trans (by decide)
  have hc : IsCoprime (3 : ℤ) s := by
    obtain ⟨t, ht⟩ := hs.dvd
    exact ⟨t, 1, by linarith⟩
  apply Int.modEq_iff_dvd.mpr
  apply (hc.pow_left (m := h)).dvd_of_dvd_mul_right
  rw [show (y - x) * s = y ^ 4 - x ^ 4 by dsimp [s]; ring]
  exact hxy.dvd

/-- The bounded integer fourth root congruent to one modulo three is unique. -/
theorem existsUnique_quartic_root_int (h : ℕ) (hh : 1 ≤ h) (A : ℤ)
    (hA : A ≡ 1 [ZMOD 3]) :
    ∃! x : ℤ, 0 ≤ x ∧ x < (3 : ℤ) ^ h ∧
      x ≡ 1 [ZMOD 3] ∧ x ^ 4 ≡ A [ZMOD (3 : ℤ) ^ h] := by
  obtain ⟨x, hx0, hxb, hx3, hxA⟩ := exists_quartic_root_int h hh A hA
  refine ⟨x, ⟨hx0, hxb, hx3, hxA⟩, ?_⟩
  rintro y ⟨hy0, hyb, hy3, hyA⟩
  have hxy := quartic_root_modEq_unique_int h hy3 hx3 (hyA.trans hxA.symm)
  simpa only [Int.ModEq, Int.emod_eq_of_lt hy0 hyb,
    Int.emod_eq_of_lt hx0 hxb] using hxy

/-- There is exactly one natural fourth root in the chosen residue class and range. -/
theorem existsUnique_quartic_root_nat (h : ℕ) (hh : 1 ≤ h) (A : ℕ)
    (hA : A ≡ 1 [MOD 3]) :
    ∃! x : ℕ, x < 3 ^ h ∧ x ≡ 1 [MOD 3] ∧ x ^ 4 ≡ A [MOD 3 ^ h] := by
  obtain ⟨x, hxb, hx3, hxA⟩ := exists_quartic_root_nat h hh A hA
  refine ⟨x, ⟨hxb, hx3, hxA⟩, ?_⟩
  rintro y ⟨hyb, hy3, hyA⟩
  have hxy : (y : ℤ) ≡ (x : ℤ) [ZMOD (3 : ℤ) ^ h] :=
    quartic_root_modEq_unique_int h
      (Int.natCast_modEq_iff.mpr hy3) (Int.natCast_modEq_iff.mpr hx3)
      (by exact_mod_cast hyA.trans hxA.symm)
  have hxy' : y ≡ x [MOD 3 ^ h] := Int.natCast_modEq_iff.mp (by exact_mod_cast hxy)
  exact hxy'.eq_of_lt_of_lt hyb hxb

end Erdos322
