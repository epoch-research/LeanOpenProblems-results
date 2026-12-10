/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! Required normalized-order lemmas, adapted from TauCeti `RingTheory/Valuation/Discrete/Order`. -/

namespace Audit104.Height

open scoped WithZero

open MonoidWithZeroHom

namespace Valuation

variable {F : Type*} [Field F]

/-- The additive order attached to a `ℤᵐ⁰`-valued valuation, with the convention that a
uniformizer has order one.  It has the junk value `ord_v 0 = 0`. -/
noncomputable def ord (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ℤ :=
  -WithZero.log (v f)

theorem ord_def (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f = -WithZero.log (v f) :=
  (rfl)

/-- Translation between the multiplicative valuation and its additive order. -/
theorem valuation_eq_exp_neg_ord (v : _root_.Valuation F ℤᵐ⁰) {f : F} (hf : f ≠ 0) :
    v f = WithZero.exp (-ord v f) := by
  rw [ord_def, neg_neg, WithZero.exp_log (v.ne_zero_iff.mpr hf)]

theorem ord_eq_iff_valuation_eq_exp_neg (v : _root_.Valuation F ℤᵐ⁰) {f : F}
    (hf : f ≠ 0) {n : ℤ} : ord v f = n ↔ v f = WithZero.exp (-n) := by
  rw [valuation_eq_exp_neg_ord v hf, WithZero.exp_inj, neg_inj]

@[simp]
theorem ord_zero (v : _root_.Valuation F ℤᵐ⁰) : ord v 0 = 0 := by
  simp [ord_def]

@[simp]
theorem ord_one (v : _root_.Valuation F ℤᵐ⁰) : ord v 1 = 0 := by
  simp [ord_def]

theorem ord_mul (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord v (f * g) = ord v f + ord v g := by
  rw [ord_def, ord_def, ord_def, map_mul,
    WithZero.log_mul (v.ne_zero_iff.mpr hf) (v.ne_zero_iff.mpr hg)]
  ring

@[simp]
theorem ord_inv (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f⁻¹ = -ord v f := by
  simp [ord_def, map_inv₀, WithZero.log_inv]

@[simp]
theorem ord_zpow (v : _root_.Valuation F ℤᵐ⁰) (f : F) (n : ℤ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_zpow₀, WithZero.log_zpow, mul_neg]

theorem ord_div (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord v (f / g) = ord v f - ord v g := by
  rw [div_eq_mul_inv, ord_mul v hf (inv_ne_zero hg), ord_inv, sub_eq_add_neg]

@[simp]
theorem ord_neg (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v (-f) = ord v f := by
  simp [ord_def, _root_.Valuation.map_neg]

/-- The order of a quotient by an integral power. -/
theorem ord_div_zpow (v : _root_.Valuation F ℤᵐ⁰) {f t : F} (hf : f ≠ 0) (ht : t ≠ 0)
    (n : ℤ) : ord v (f / t ^ n) = ord v f - n * ord v t := by
  rw [ord_div v hf (zpow_ne_zero _ ht), ord_zpow]

theorem ord_surjective (v : _root_.Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    Function.Surjective (ord v) := fun n => by
  obtain ⟨f, hf⟩ := hv (WithZero.exp (-n))
  have hf0 : f ≠ 0 := v.ne_zero_iff.mp (by simp [hf])
  exact ⟨f, (ord_eq_iff_valuation_eq_exp_neg v hf0).mpr hf⟩

theorem mem_valuationSubring_iff_ord_nonneg (v : _root_.Valuation F ℤᵐ⁰) {f : F} :
    f ∈ v.valuationSubring ↔ 0 ≤ ord v f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [_root_.Valuation.mem_valuationSubring_iff,
      valuation_eq_exp_neg_ord v hf, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

private theorem exp_max (a b : ℤ) :
    max (WithZero.exp a) (WithZero.exp b) = WithZero.exp (max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (WithZero.exp_le_exp.mpr h)]
  · rw [max_eq_left h, max_eq_left (WithZero.exp_le_exp.mpr h)]

/-- The ultrametric inequality in additive form.  The hypothesis excludes the junk value at
zero. -/
theorem min_ord_le_ord_add (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (h : f + g ≠ 0) :
    min (ord v f) (ord v g) ≤ ord v (f + g) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hadd := v.map_add f g
  rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord v hg,
    valuation_eq_exp_neg_ord v h, exp_max, WithZero.exp_le_exp] at hadd
  omega

/-- The strict triangle inequality for an additive order. -/
theorem ord_add_eq_min_of_ord_ne (v : _root_.Valuation F ℤᵐ⁰) {f g : F}
    (hf : f ≠ 0) (hg : g ≠ 0) (h : ord v f ≠ ord v g) :
    ord v (f + g) = min (ord v f) (ord v g) := by
  have hne : v f ≠ v g := by
    rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord v hg]
    simpa using h
  have hsum := v.map_add_of_distinct_val hne
  have hfg : f + g ≠ 0 := by
    refine v.ne_zero_iff.mp ?_
    rw [hsum]
    exact ne_of_gt (lt_max_of_lt_left (zero_lt_iff.mpr (v.ne_zero_iff.mpr hf)))
  rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord v hg,
    valuation_eq_exp_neg_ord v hfg, exp_max, WithZero.exp_inj] at hsum
  omega

/-- **Equivalent valuations agree on which elements have nonnegative order.** Equivalence
identifies the valuation subrings, and membership of the subring is exactly nonnegativity of the
additive order.

Only equivalence is needed; neither valuation has to be surjective. -/
theorem IsEquiv.ord_nonneg_iff {v w : _root_.Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : 0 ≤ ord v f ↔ 0 ≤ ord w f := by
  rw [← mem_valuationSubring_iff_ord_nonneg v, ← mem_valuationSubring_iff_ord_nonneg w,
    _root_.Valuation.mem_valuationSubring_iff, _root_.Valuation.mem_valuationSubring_iff]
  exact h.le_one_iff_le_one

/-- **Equivalent valuations agree on which elements have order zero.** This is the additive-order
analogue of `Valuation.IsEquiv.eq_one_iff_eq_one`: away from `0`, order zero says the valuation is
`1`, so the two valuations have the same units. The junk value `ord v 0 = 0` is absorbed on both
sides.

Only equivalence is needed; neither valuation has to be surjective. -/
theorem IsEquiv.ord_eq_zero_iff {v w : _root_.Valuation F ℤᵐ⁰} (h : v.IsEquiv w)
    (f : F) : ord v f = 0 ↔ ord w f = 0 := by
  -- Nonnegativity at `f` and at `f⁻¹` together pin the order to zero, and `ord_inv` turns the
  -- second into nonpositivity at `f`.
  have hf := IsEquiv.ord_nonneg_iff h f
  have hinv := IsEquiv.ord_nonneg_iff h f⁻¹
  rw [ord_inv, ord_inv] at hinv
  omega

/-- Two equivalent normalized `ℤᵐ⁰`-valuations are equal. -/
theorem eq_of_isEquiv_of_surjective {v w : _root_.Valuation F ℤᵐ⁰}
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) : v = w := by
  have hmem := IsEquiv.ord_nonneg_iff h
  have hzero := IsEquiv.ord_eq_zero_iff h
  -- Choose order-one elements for both normalized valuations and compare their orders.
  obtain ⟨t, ht⟩ := ord_surjective v hv 1
  obtain ⟨s, hs⟩ := ord_surjective w hw 1
  have ht0 : t ≠ 0 := fun h' => by simp [h'] at ht
  have hs0 : s ≠ 0 := fun h' => by simp [h'] at hs
  have htW : 1 ≤ ord w t := by
    have h₁ := (hmem t).mp (by omega)
    have h₂ := (hzero t).not.mp (by omega)
    omega
  have hsV : 1 ≤ ord v s := by
    have h₁ := (hmem s).mpr (by omega)
    have h₂ := (hzero s).not.mpr (by omega)
    omega
  -- Dividing `s` by the appropriate power of `t` has order zero for both valuations;
  -- this forces the chosen `v`-uniformizer `t` to have `w`-order one.
  have hone : ord w t = 1 := by
    have hst : ord v (s / t ^ ord v s) = 0 := by
      rw [ord_div_zpow v hs0 ht0, ht]
      ring
    have hW := (hzero _).mp hst
    rw [ord_div_zpow w hs0 ht0, hs] at hW
    nlinarith [htW, hsV]
  -- Removing the `v`-order of an arbitrary nonzero element now shows that both orders,
  -- and hence both valuations, agree pointwise.
  refine _root_.Valuation.ext fun f => ?_
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have key : ord w f = ord v f := by
    have h₀ : ord v (f / t ^ ord v f) = 0 := by
      rw [ord_div_zpow v hf ht0, ht]
      ring
    have hW := (hzero _).mp h₀
    rw [ord_div_zpow w hf ht0, hone] at hW
    omega
  rw [valuation_eq_exp_neg_ord v hf, valuation_eq_exp_neg_ord w hf, key]

end Valuation

end Audit104.Height
