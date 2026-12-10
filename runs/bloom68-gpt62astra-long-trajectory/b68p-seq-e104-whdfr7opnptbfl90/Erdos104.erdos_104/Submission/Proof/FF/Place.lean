/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Submission.Proof.FF.Order
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! Places are *all* normalized valuations trivial on the constants; `ord 0 = 0` is a
junk value. Local lemmas adapted from TauCeti `FieldTheory/FunctionField/Place/Basic`. -/

open scoped WithZero

open MonoidWithZeroHom Valuation

namespace Audit104.Height

universe u v

variable (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]

/-- A **place** of the field extension `F/k` is a normalized discrete valuation of `F` that is
trivial on the constants: a `ℤᵐ⁰`-valued valuation which is surjective — so that its value
group is exactly `ℤ` — and which takes the value `1` on every nonzero element of `k`.

Normalization removes the need to quotient by valuation equivalence: two places are equal as
soon as their valuations are equivalent (`Valuation.eq_of_isEquiv_of_surjective`). -/
structure Place where
  /-- The normalized valuation of the place. Following Mathlib's multiplicative convention,
  the elements of the valuation ring are those with `valuation f ≤ 1`, and a prime element `t`
  satisfies `valuation t = WithZero.exp (-1)`. -/
  valuation : Valuation F ℤᵐ⁰
  /-- The valuation is surjective, i.e. normalized: its value group is all of `ℤᵐ⁰`. -/
  valuation_surjective : Function.Surjective valuation
  /-- The valuation is trivial on the constants. -/
  isTrivialOn : valuation.IsTrivialOn k

namespace Place

variable {k F}

instance (P : Place k F) : P.valuation.IsTrivialOn k := P.isTrivialOn

variable (P : Place k F)

@[ext]
theorem ext {P Q : Place k F} (h : P.valuation = Q.valuation) : P = Q := by
  cases P
  cases Q
  congr

/-- The valuation ring `𝒪_P = {f : F | v_P f ≤ 1}` of a place (Stichtenoth,
Definition 1.1.4). -/
def integers : ValuationSubring F := P.valuation.valuationSubring

@[simp]
theorem mem_integers_iff {f : F} : f ∈ P.integers ↔ P.valuation f ≤ 1 := (Iff.rfl)

/-- The additive order function `ord_P : F → ℤ` of a place, normalized so that a prime element
has order `1`. It has the junk value `ord_P 0 = 0`. -/
noncomputable def ord (f : F) : ℤ := Valuation.ord P.valuation f

theorem ord_def (f : F) : P.ord f = -WithZero.log (P.valuation f) :=
  Valuation.ord_def P.valuation f

/-- The translation between the multiplicative and additive views of a place. -/
theorem valuation_eq_exp_neg_ord {f : F} (hf : f ≠ 0) :
    P.valuation f = WithZero.exp (-P.ord f) :=
  Valuation.valuation_eq_exp_neg_ord P.valuation hf

theorem ord_eq_iff_valuation_eq_exp_neg {f : F} (hf : f ≠ 0) {n : ℤ} :
    P.ord f = n ↔ P.valuation f = WithZero.exp (-n) :=
  Valuation.ord_eq_iff_valuation_eq_exp_neg P.valuation hf

@[simp]
theorem ord_zero : P.ord 0 = 0 := Valuation.ord_zero P.valuation

@[simp]
theorem ord_one : P.ord 1 = 0 := Valuation.ord_one P.valuation

theorem ord_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f * g) = P.ord f + P.ord g :=
  Valuation.ord_mul P.valuation hf hg

@[simp]
theorem ord_inv (f : F) : P.ord f⁻¹ = -P.ord f := Valuation.ord_inv P.valuation f

theorem ord_div {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord (f / g) = P.ord f - P.ord g := Valuation.ord_div P.valuation hf hg

@[simp]
theorem ord_neg (f : F) : P.ord (-f) = P.ord f := Valuation.ord_neg P.valuation f

theorem ord_surjective : Function.Surjective P.ord :=
  Valuation.ord_surjective P.valuation P.valuation_surjective

theorem mem_integers_iff_ord_nonneg {f : F} : f ∈ P.integers ↔ 0 ≤ P.ord f :=
  Valuation.mem_valuationSubring_iff_ord_nonneg P.valuation

/-- The ultrametric inequality, in additive form. The hypothesis `f + g ≠ 0` guards the junk
value `ord_P 0 = 0`. -/
theorem min_ord_le_ord_add {f g : F} (h : f + g ≠ 0) :
    min (P.ord f) (P.ord g) ≤ P.ord (f + g) :=
  Valuation.min_ord_le_ord_add P.valuation h

/-- The **strict triangle inequality** (Stichtenoth, Lemma 1.1.11): if two nonzero elements
have distinct orders, the order of their sum is the smaller of the two. -/
theorem ord_add_eq_min_of_ord_ne {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : P.ord f ≠ P.ord g) : P.ord (f + g) = min (P.ord f) (P.ord g) :=
  Valuation.ord_add_eq_min_of_ord_ne P.valuation hf hg h

@[simp]
theorem ord_algebraMap (c : k) : P.ord (algebraMap k F c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [ord_def, P.isTrivialOn.eq_one c hc]

theorem algebraMap_mem_integers (c : k) : algebraMap k F c ∈ P.integers :=
  P.mem_integers_iff.mpr (IsTrivialOn.valuation_algebraMap_le_one P.valuation c)

/-- Every nonzero element algebraic over the constants has valuation one. This is the
contrapositive of Mathlib's `Valuation.transcendental_of_ne_one`. -/
theorem valuation_eq_one_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) (hf0 : f ≠ 0) :
    P.valuation f = 1 := by
  by_contra h
  exact P.valuation.transcendental_of_ne_one k f hf0 h hf

/-- Elements algebraic over the constants have order zero at every place. -/
theorem ord_eq_zero_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) : P.ord f = 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · simp [ord_def, P.valuation_eq_one_of_isAlgebraic hf hf0]

/-- The elements of positive order are exactly those of valuation less than one: the maximal
ideal of `𝒪_P`, read at the level of `F`. -/
theorem valuation_lt_one_iff_ord_pos {f : F} (hf : f ≠ 0) :
    P.valuation f < 1 ↔ 0 < P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-- The valuation ring of a place is integrally closed in `F`: an element of `F` integral over a
`k`-algebra whose image lies in `𝒪_P` lies in `𝒪_P`. -/
theorem mem_integers_of_isIntegral {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) {y : F} (hy : IsIntegral R y) :
    y ∈ P.integers := by
  have hR' : ∀ r : R, algebraMap R F r ∈ P.valuation.valuationSubring :=
    fun r ↦ P.mem_integers_iff.mp (hR r)
  let : Algebra R P.valuation.valuationSubring := ((algebraMap R F).codRestrict _ hR').toAlgebra
  have : IsScalarTower R P.valuation.valuationSubring F := .of_algebraMap_eq fun _ ↦ rfl
  exact P.mem_integers_iff.mpr
    ((Valuation.valuationSubring.integers P.valuation).isIntegral_iff_v_le_one.mp hy.tower_top)

end Place
end Audit104.Height
