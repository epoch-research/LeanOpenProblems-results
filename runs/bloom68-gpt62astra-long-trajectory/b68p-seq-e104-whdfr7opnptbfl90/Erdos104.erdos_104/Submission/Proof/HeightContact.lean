import Submission.Proof.FF.ProductFormula

/-!
# Pole degree and the two-point projective contact formula

`contact P f g` for *different* functions is the order of the determinant of
`[f:1]`, `[g:1]`, after both columns have been made primitive at `P`. Allow
zero functions and common poles. On the diagonal the natural-number API uses a
junk zero (the threshold relation includes equality separately).
-/

namespace Audit104.Height
noncomputable section
open scoped Classical WithZero

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place
variable (P : Place k F)

theorem ord_lt_zero_iff {f : F} (hf : f ≠ 0) : P.ord f < 0 ↔ 1 < P.valuation f := by
  rw [P.valuation_eq_exp_neg_ord hf, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem ord_eq_zero_iff {f : F} (hf : f ≠ 0) : P.ord f = 0 ↔ P.valuation f = 1 := by
  simpa only [neg_zero, WithZero.exp_zero] using P.ord_eq_iff_valuation_eq_exp_neg hf (n := 0)

theorem pole_pos_iff (f : F) : 0 < P.pole f ↔ P.ord f < 0 := by unfold pole; omega

theorem min_ord_le_ord_sub {f g : F} (h : f ≠ g) : min (P.ord f) (P.ord g) ≤ P.ord (f - g) := by
  simpa only [sub_eq_add_neg, ord_neg] using
    P.min_ord_le_ord_add (show f + -g ≠ 0 by simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr h)

theorem ord_sub_eq_min {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hne : P.ord f ≠ P.ord g) :
    P.ord (f - g) = min (P.ord f) (P.ord g) := by
  have h : P.ord f ≠ P.ord (-g) := by rwa [ord_neg]
  simpa only [sub_eq_add_neg, ord_neg] using P.ord_add_eq_min_of_ord_ne hf (neg_ne_zero.mpr hg) h

@[simp] theorem pole_zero : P.pole 0 = 0 := by simp [pole]
@[simp] theorem pole_neg (f : F) : P.pole (-f) = P.pole f := by simp [pole]
@[simp] theorem pole_const (a : k) : P.pole (algebraMap k F a) = 0 := by simp [pole]

theorem pole_add_le_max (f g : F) : P.pole (f + g) ≤ max (P.pole f) (P.pole g) := by
  by_cases h : f + g = 0
  · simp [h]
  · have := P.min_ord_le_ord_add h
    unfold pole
    omega

theorem pole_sub_le_max (f g : F) : P.pole (f - g) ≤ max (P.pole f) (P.pole g) := by
  simpa only [sub_eq_add_neg, pole_neg] using P.pole_add_le_max f (-g)

/-- An affine pair is represented projectively as `[f:1],[g:1]`. Clearing the
poles in *both* columns contributes the two pole terms. Used off the diagonal. -/
def contact (f g : F) : ℕ := if f = g then 0 else (P.ord (f - g) + P.pole f + P.pole g).toNat

@[simp] theorem contact_self (f : F) : P.contact f f = 0 := if_pos rfl

/-- Sharp signed form; in particular the `toNat` in `contact` loses nothing. -/
theorem cast_contact {f g : F} (h : f ≠ g) :
    (P.contact f g : ℤ) = P.ord (f - g) + P.pole f + P.pole g := by
  rw [contact, if_neg h, Int.toNat_of_nonneg]
  have := P.min_ord_le_ord_sub h
  unfold pole
  omega

theorem contact_comm (f g : F) : P.contact f g = P.contact g f := by
  rcases eq_or_ne f g with rfl | h
  · rfl
  apply Int.ofNat_inj.mp
  rw [P.cast_contact h, P.cast_contact h.symm]
  have he := P.ord_neg (g - f)
  rw [neg_sub] at he
  omega

theorem cast_contact_of_integral {f g : F} (hne : f ≠ g) (hf : 0 ≤ P.ord f) (hg : 0 ≤ P.ord g) :
    (P.contact f g : ℤ) = P.ord (f - g) := by
  rw [P.cast_contact hne]; unfold pole; omega

theorem cast_contact_of_poles {f g : F} (hne : f ≠ g) (hf : P.ord f < 0) (hg : P.ord g < 0) :
    (P.contact f g : ℤ) = P.ord (f⁻¹ - g⁻¹) := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have he : f⁻¹ - g⁻¹ = -(f - g) / (f * g) := by field_simp; ring
  rw [he, P.ord_div (neg_ne_zero.mpr (sub_ne_zero.mpr hne)) (mul_ne_zero hf0 hg0),
    P.ord_neg, P.ord_mul hf0 hg0, P.cast_contact hne]
  unfold pole
  omega

theorem contact_of_integral_pole {f g : F} (hf : 0 ≤ P.ord f) (hg : P.ord g < 0) :
    P.contact f g = 0 := by
  have hne : f ≠ g := fun h ↦ by rw [h] at hf; omega
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have he : P.ord (f - g) = P.ord g := by
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · rw [P.ord_sub_eq_min hf0 hg0 (by omega), min_eq_right (by omega)]
  have h := P.cast_contact hne
  unfold pole at h
  omega

/-- The reciprocal chord trace `D = 2 - T - 1/T` has pole order exactly `|ord T|`.
No noncancellation assumption on `D` when the turn is a unit. -/
theorem pole_trace_turn {T : F} (hT : T ≠ 0) :
    P.pole (2 - T - T⁻¹) = (P.ord T).natAbs := by
  rcases eq_or_ne T 1 with rfl | h1
  · simp [show (2 : F) - 1 - 1 = 0 by ring]
  have he : 2 - T - T⁻¹ = -((T - 1) * (T - 1)) / T := by field_simp; ring
  have hn := sub_ne_zero.mpr h1
  rw [pole, he, P.ord_div (neg_ne_zero.mpr (mul_ne_zero hn hn)) hT, P.ord_neg, P.ord_mul hn hn]
  by_cases hu : P.ord T = 0
  · have hd := P.min_ord_le_ord_sub h1
    rw [hu, P.ord_one, min_self] at hd
    omega
  · rw [P.ord_sub_eq_min hT one_ne_zero (by simpa only [P.ord_one] using hu), P.ord_one]
    omega

end Place

section Global
variable (k) [hc : IsAlgClosed k] [hz : CharZero k] [ar : Algebra (RatFunc k) F]
  [tower : IsScalarTower k (RatFunc k) F] [ff : FunctionField k F]
include hc hz ar tower ff

theorem height_add_le (f g : F) : height k (f + g) ≤ height k f + height k g := by
  unfold height
  rw [← finsum_add_distrib (finite_pole k f) (finite_pole k g)]
  refine finsum_le_finsum' (finite_pole k _) ((finite_pole k f).add (finite_pole k g)) (fun P ↦ ?_)
  change P.pole (f + g) ≤ P.pole f + P.pole g
  have := P.pole_add_le_max f g
  omega

omit hc hz ar tower ff in
@[simp] theorem height_neg (f : F) : height k (-f) = height k f := by simp only [height, Place.pole_neg]

omit hc hz ar tower ff in
@[simp] theorem height_const (a : k) : height k (algebraMap k F a) = 0 := by simp [height]

theorem height_sub_le (f g : F) : height k (f - g) ≤ height k f + height k g := by
  simpa only [sub_eq_add_neg, height_neg] using height_add_le k f (-g)

theorem finite_contact (f g : F) : (fun P : Place k F ↦ P.contact f g).HasFiniteSupport := by
  rcases eq_or_ne f g with rfl | h
  · simpa only [Place.contact_self] using
      (Function.hasFiniteSupport_zero : Function.HasFiniteSupport (0 : Place k F → ℕ))
  · simp only [Place.contact, if_neg h]
    exact (((finite_ord k (f - g)).add ((finite_pole k f).fun_comp (g := (↑· : ℕ → ℤ)) rfl)).add
      ((finite_pole k g).fun_comp (g := (↑· : ℕ → ℤ)) rfl)).fun_comp (g := Int.toNat) rfl

/-- **Two-point projective contact formula** on the complete curve. Distinctness is
necessary. The local determinant contributes zero *globally*, not locally. -/
theorem sum_contact {f g : F} (hne : f ≠ g) :
    (∑ᶠ P : Place k F, P.contact f g) = height k f + height k g := by
  apply Int.ofNat_inj.mp
  rw [cast_finsum, Nat.cast_add, height, height, cast_finsum, cast_finsum]
  simp_rw [Place.cast_contact _ hne]
  have hf := (finite_pole k f).fun_comp (g := (↑· : ℕ → ℤ)) rfl
  have hg := (finite_pole k g).fun_comp (g := (↑· : ℕ → ℤ)) rfl
  rw [finsum_add_distrib (g := fun P : Place k F ↦ (P.pole g : ℤ))
    (f := fun P : Place k F ↦ P.ord (f - g) + P.pole f) ((finite_ord k _).add hf) hg,
    finsum_add_distrib (finite_ord k _) hf, productFormula k, zero_add]

/-- Degree version of the trace-turn identity. -/
theorem height_trace_turn {T : F} (hT : T ≠ 0) : height k (2 - T - T⁻¹) = 2 * height k T := by
  unfold height
  simp_rw [Place.pole_trace_turn _ hT]
  have he (P : Place k F) : (P.ord T).natAbs = P.zeroOrder T + P.pole T := by
    unfold Place.zeroOrder Place.pole; omega
  simp_rw [he]
  rw [finsum_add_distrib (finite_zeroOrder k T) (finite_pole k T), sum_zeroOrder_eq_height, height]
  omega

end Global
end
end Audit104.Height
