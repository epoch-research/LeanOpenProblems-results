import FormalConjecturesUtil

/-!
# Simple zeros of split-endpoint discriminants

The order of a nonzero power series detects an obstruction to squareness in its
fraction field. We apply this at the two branch values of `S ↦ S * (S - 4)`.
The fraction-field statements apply both to `LaurentSeries L` and to
`FractionRing (PowerSeries L)` by typeclass inference. For nonzero `f`, `g`,
equality of their squareclasses is expressed by `IsSquare (ι f / ι g)`, where
`ι` is the canonical embedding.

* `constantCoeff_snd_eq_of_isSquare_splitDisc` is the split-endpoint obstruction.
* `disc_order_eq_one_iff` and `not_isSquare_disc_of_simple_branch` cover crossings
  of either `0` or `4` with nonzero linear term.
* `branch_of_isSquare_disc_div` forces the other separation to specialize to `0` or `4`.
-/

namespace Erdos104.TaylorDiscriminant

open PowerSeries

/-- Passing to a fraction ring does not create square roots of elements of an
integrally closed ring. -/
theorem isSquare_algebraMap_iff {R K : Type*} [CommRing R] [IsIntegrallyClosed R]
    [CommRing K] [Algebra R K] [IsFractionRing R K] {a : R} :
    IsSquare (algebraMap R K a) ↔ IsSquare a := by
  refine ⟨fun h => ?_, IsSquare.map (algebraMap R K)⟩
  obtain ⟨x, hx⟩ := h.exists_sq
  have hi : IsIntegral R (x ^ 2) := hx ▸ isIntegral_algebraMap
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide) hi
  exact (isSquare_iff_exists_sq a).mpr ⟨b, IsFractionRing.injective R K (by rwa [map_pow])⟩

variable {L K : Type*} [Field L] [Field K]
  [Algebra (PowerSeries L) K] [IsFractionRing (PowerSeries L) K]

section Order

variable {f g : PowerSeries L}

/-- A fractional square has even order. At the zero series `order.toNat` is zero. -/
theorem even_order_toNat_of_isSquare (h : IsSquare (algebraMap (PowerSeries L) K f)) :
    Even f.order.toNat := by
  obtain ⟨r, rfl⟩ := (isSquare_algebraMap_iff.mp h).exists_sq
  refine ⟨r.order.toNat, ?_⟩
  rw [order_pow, nsmul_eq_mul, ENat.toNat_mul]
  simp [two_mul]

/-- A power series with a simple zero cannot be a square in its fraction field. -/
theorem not_isSquare_of_order_one (hf : f.order = 1) :
    ¬ IsSquare (algebraMap (PowerSeries L) K f) := by
  intro h
  simpa [hf] using even_order_toNat_of_isSquare h

/-- Nonzero power series in the same fractional squareclass have orders of the same parity. -/
theorem even_order_toNat_iff_of_isSquare_div (hf : f ≠ 0) (hg : g ≠ 0)
    (h : IsSquare (algebraMap (PowerSeries L) K f / algebraMap (PowerSeries L) K g)) :
    Even f.order.toNat ↔ Even g.order.toNat := by
  let ι := algebraMap (PowerSeries L) K
  change IsSquare (ι f / ι g) at h
  have hg' : ι g ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hg
  have hfg : IsSquare (ι (f * g)) := by
    rw [map_mul]
    simpa only [← mul_assoc, div_mul_cancel₀ _ hg'] using h.mul (IsSquare.mul_self (ι g))
  have he := even_order_toNat_of_isSquare hfg
  rwa [order_mul, ENat.toNat_add (order_eq_top.not.mpr hf) (order_eq_top.not.mpr hg),
    Nat.even_add] at he

/-- An order-one series cannot share a fractional squareclass with a series
having nonzero constant coefficient. No nonvanishing hypothesis on `g` is needed. -/
theorem constantCoeff_eq_zero_of_isSquare_div (hf : f.order = 1)
    (h : IsSquare (algebraMap (PowerSeries L) K f / algebraMap (PowerSeries L) K g)) :
    constantCoeff g = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact map_zero _
  have hf' : f ≠ 0 := fun h0 => by simp [h0] at hf
  apply order_ne_zero_iff_constCoeff_eq_zero.mp
  intro h0
  simpa [hf, h0] using even_order_toNat_iff_of_isSquare_div hf' hg h

end Order

/-- Product of the two coordinate differences in split coordinates. -/
noncomputable def separation (X Y : PowerSeries L × PowerSeries L) : PowerSeries L :=
  (X.1 - Y.1) * (X.2 - Y.2)

/-- Discriminant as a function of the separation series. -/
noncomputable def disc (S : PowerSeries L) : PowerSeries L := S * (S - 4)

/-- Discriminant of two split endpoints. -/
noncomputable abbrev splitDisc (X Y : PowerSeries L × PowerSeries L) : PowerSeries L :=
  disc (separation X Y)

/-- Vanishing of the discriminant at the origin is exactly the branch-value alternative. -/
theorem constantCoeff_disc_eq_zero_iff {S : PowerSeries L} :
    constantCoeff (disc S) = 0 ↔ constantCoeff S = 0 ∨ constantCoeff S = 4 := by
  simp [disc, map_ofNat, sub_eq_zero]

/-- Linear term of the discriminant, before specializing to either branch value. -/
theorem coeff_one_disc (S : PowerSeries L) :
    coeff 1 (disc S) = (2 * constantCoeff S - 4) * coeff 1 S := by
  have h4 : coeff 1 (4 : PowerSeries L) = 0 := by
    simpa only [map_ofNat] using (coeff_succ_C (a := (4 : L)) (n := 0))
  simp only [disc, coeff_one_mul, map_sub, map_ofNat, h4, sub_zero]
  ring

/-- A discriminant in the squareclass of an order-one discriminant vanishes at
zero; in particular its separation at zero is either `0` or `4`. -/
theorem branch_of_isSquare_disc_div {S T : PowerSeries L} (hS : (disc S).order = 1)
    (h : IsSquare (algebraMap (PowerSeries L) K (disc S) / algebraMap (PowerSeries L) K (disc T))) :
    constantCoeff (disc T) = 0 ∧ (constantCoeff T = 0 ∨ constantCoeff T = 4) := by
  have hT := constantCoeff_eq_zero_of_isSquare_div hS h
  exact ⟨hT, constantCoeff_disc_eq_zero_iff.mp hT⟩

variable [CharZero L]

/-- The discriminant has order one precisely for a simple crossing of `0` or `4` by `S`. -/
theorem disc_order_eq_one_iff {S : PowerSeries L} :
    (disc S).order = 1 ↔ (constantCoeff S = 0 ∨ constantCoeff S = 4) ∧ coeff 1 S ≠ 0 := by
  have simple (f : PowerSeries L) : f.order = 1 ↔ constantCoeff f = 0 ∧ coeff 1 f ≠ 0 := by
    simpa [Nat.lt_one_iff, and_comm] using (order_eq_nat (φ := f) (n := 1))
  rw [simple, constantCoeff_disc_eq_zero_iff, coeff_one_disc]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, right_ne_zero_of_mul h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, mul_ne_zero ?_ h1⟩
    rcases h0 with h | h <;> rw [h] <;> norm_num

/-- At either branch value (including `S(0) = 4`), nonzero linear term rules out
fractional squareness of the discriminant. -/
theorem not_isSquare_disc_of_simple_branch {S : PowerSeries L}
    (h0 : constantCoeff S = 0 ∨ constantCoeff S = 4) (h1 : coeff 1 S ≠ 0) :
    ¬ IsSquare (algebraMap (PowerSeries L) K (disc S)) :=
  not_isSquare_of_order_one (disc_order_eq_one_iff.mpr ⟨h0, h1⟩)

variable {X Y : PowerSeries L × PowerSeries L}

/-- A simple zero of the first coordinate difference, with unequal second
coordinates at the origin, makes the split discriminant have order one. -/
theorem splitDisc_order_eq_one (h0 : constantCoeff X.1 = constantCoeff Y.1)
    (h1 : coeff 1 (X.1 - Y.1) ≠ 0) (h2 : constantCoeff X.2 ≠ constantCoeff Y.2) :
    (splitDisc X Y).order = 1 := by
  have hA : constantCoeff (X.1 - Y.1) = 0 := by simp [h0]
  have hB : constantCoeff (X.2 - Y.2) ≠ 0 := by rwa [map_sub, sub_ne_zero]
  apply disc_order_eq_one_iff.mpr
  refine ⟨Or.inl ?_, ?_⟩
  · simp only [separation, map_mul, hA, zero_mul]
  · simpa only [separation, coeff_one_mul, hA, mul_zero, add_zero] using mul_ne_zero h1 hB

/-- Simple-zero obstruction: if the split discriminant is a fractional square
and the first coordinates agree to order exactly one, the second coordinates
must also agree at the origin. -/
theorem constantCoeff_snd_eq_of_isSquare_splitDisc
    (hsq : IsSquare (algebraMap (PowerSeries L) K (splitDisc X Y)))
    (h0 : constantCoeff X.1 = constantCoeff Y.1) (h1 : coeff 1 (X.1 - Y.1) ≠ 0) :
    constantCoeff X.2 = constantCoeff Y.2 := by
  by_contra h2
  exact not_isSquare_of_order_one (splitDisc_order_eq_one h0 h1 h2) hsq

end Erdos104.TaylorDiscriminant
