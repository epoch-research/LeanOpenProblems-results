import Mathlib

/-! The explicit three-sheeted fibers of the Blaschke product
`z²(z-d)/(1-dz)` for `0 < d < 1`, and their probability weights. -/
noncomputable section
namespace HNSix.Fibers
open Complex
open scoped BigOperators ComplexConjugate

variable (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)

include hd₀ hd₁ in
private theorem chord_ne (u : Circle) : (d : ℂ) - u ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [Complex.norm_of_nonneg hd₀.le, Circle.norm_coe] at he
  exact hd₁.ne he

include hd₀ hd₁ in
private theorem chord_lt (u : Circle) : ‖(d : ℂ) - u‖ < 2 := by
  have ht := norm_sub_le (d : ℂ) (u : ℂ)
  rw [Complex.norm_of_nonneg hd₀.le, Circle.norm_coe] at ht
  linarith

/-- Orthogonal displacement from the midpoint to either end of a unit chord. -/
def perp (a : ℂ) : ℂ := I * a / (‖a‖ : ℂ) * (Real.sqrt (1 - ‖a‖ ^ 2 / 4) : ℂ)

private theorem endpoint_norm (a : ℂ) (ha : a ≠ 0) (ha' : ‖a‖ < 2)
    (s : ℝ) (hs : s ^ 2 = 1) : ‖a/2 + s * perp a‖ = 1 := by
  let r := ‖a‖
  let y := Real.sqrt (1 - r^2 / 4)
  have hr : 0 < r := norm_pos_iff.mpr ha
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hy : y ^ 2 = 1 - r ^ 2 / 4 := Real.sq_sqrt (by nlinarith [show r < 2 from ha'])
  have he : a/2 + s * perp a = a / (r : ℂ) * (⟨r/2, s*y⟩ : ℂ) := by
    rw [mk_eq_add_mul_I, ofReal_div, ofReal_mul, ofReal_ofNat]
    change a/2 + s * (I*a/(r : ℂ) * (y : ℂ)) = _
    field_simp
  rw [he, norm_mul, norm_div, Complex.norm_of_nonneg hr.le, show ‖a‖ = r from rfl,
    div_self hr.ne', one_mul, Complex.norm_def, normSq_mk]
  have hh : r / 2 * (r / 2) + s * y * (s * y) = 1 := by
    linear_combination hy + y^2 * hs
  rw [hh, Real.sqrt_one]

private def plus (u : Circle) : Circle :=
  ⟨((d : ℂ)-u)/2 + perp ((d : ℂ)-u), mem_sphere_zero_iff_norm.mpr (by
    simpa using endpoint_norm _ (chord_ne d hd₀ hd₁ u) (chord_lt d hd₀ hd₁ u) 1 (by norm_num))⟩

private def minus (u : Circle) : Circle :=
  ⟨((d : ℂ)-u)/2 - perp ((d : ℂ)-u), mem_sphere_zero_iff_norm.mpr (by
    simpa [sub_eq_add_neg] using endpoint_norm _ (chord_ne d hd₀ hd₁ u) (chord_lt d hd₀ hd₁ u) (-1) (by norm_num))⟩

/-- The arguments are `(d, hd₀, hd₁, basepoint, slot)`. Slot zero is the basepoint. -/
def roots (u : Circle) : Fin 3 → Circle := ![u, plus d hd₀ hd₁ u, minus d hd₀ hd₁ u]

@[simp] theorem roots_zero (u : Circle) : roots d hd₀ hd₁ u 0 = u := rfl

theorem roots_one (u : Circle) : (roots d hd₀ hd₁ u 1 : ℂ) =
    ((d : ℂ)-u)/2 + perp ((d : ℂ)-u) := rfl

theorem roots_two (u : Circle) : (roots d hd₀ hd₁ u 2 : ℂ) =
    ((d : ℂ)-u)/2 - perp ((d : ℂ)-u) := rfl

@[fun_prop] theorem continuous_roots (i : Fin 3) : Continuous (fun u => roots d hd₀ hd₁ u i) := by
  have hc : Continuous (fun u : Circle => (d : ℂ) - u) := continuous_const.sub continuous_subtype_val
  have hne (u : Circle) : (‖(d : ℂ) - u‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (chord_ne d hd₀ hd₁ u))
  have hp : Continuous (fun u : Circle => perp ((d : ℂ)-u)) := by
    unfold perp
    fun_prop (disch := exact hne _)
  fin_cases i
  · exact continuous_id
  · exact ((hc.div_const 2).add hp).subtype_mk _
  · exact ((hc.div_const 2).sub hp).subtype_mk _

theorem sum_roots (u : Circle) : ∑ i, (roots d hd₀ hd₁ u i : ℂ) = d := by
  rw [Fin.sum_univ_three, roots_zero, roots_one, roots_two]; ring

/- These arguments only use the sum constraint: a double point would contribute
norm two, and antipodes would leave a singleton of norm one. -/
include hd₀ hd₁ in
private theorem triple_ne {u v w : Circle} (hs : (u : ℂ) + v + w = d) : u ≠ v := by
  rintro rfl
  have he : 2*(u : ℂ) = (d : ℂ)-w := by linear_combination hs
  have ht := chord_lt d hd₀ hd₁ w
  rw [← he, norm_mul, Circle.norm_coe] at ht
  norm_num at ht

include hd₀ hd₁ in
private theorem triple_ne_neg {u v w : Circle} (hs : (u : ℂ) + v + w = d) : u ≠ -v := by
  rintro rfl
  simp only [Circle.coe_neg, neg_add_cancel, zero_add] at hs
  exact (chord_ne d hd₀ hd₁ w) (sub_eq_zero.mpr hs.symm)

theorem roots_injective (u : Circle) : Function.Injective (roots d hd₀ hd₁ u) := by
  let R := roots d hd₀ hd₁ u
  have hs : (R 0 : ℂ) + R 1 + R 2 = d := by simpa only [Fin.sum_univ_three] using sum_roots d hd₀ hd₁ u
  have h01 : R 0 ≠ R 1 := triple_ne d hd₀ hd₁ hs
  have h02 : R 0 ≠ R 2 := triple_ne d hd₀ hd₁ (by linear_combination hs : (R 0 : ℂ) + R 2 + R 1 = d)
  have h12 : R 1 ≠ R 2 := triple_ne d hd₀ hd₁ (by linear_combination hs : (R 1 : ℂ) + R 2 + R 0 = d)
  intro i j hij
  change R i = R j at hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (h01 hij) | exact False.elim (h02 hij) | exact False.elim (h12 hij) | exact False.elim (h01 hij.symm) | exact False.elim (h02 hij.symm) | exact False.elim (h12 hij.symm)

theorem roots_ne_neg (u : Circle) (i j : Fin 3) : roots d hd₀ hd₁ u i ≠ - roots d hd₀ hd₁ u j := by
  let R := roots d hd₀ hd₁ u
  have hs : (R 0 : ℂ) + R 1 + R 2 = d := by simpa only [Fin.sum_univ_three] using sum_roots d hd₀ hd₁ u
  change R i ≠ - R j
  have h01 : R 0 ≠ - R 1 := triple_ne_neg d hd₀ hd₁ hs
  have h02 : R 0 ≠ - R 2 := triple_ne_neg d hd₀ hd₁ (by linear_combination hs : (R 0 : ℂ) + R 2 + R 1 = d)
  have h12 : R 1 ≠ - R 2 := triple_ne_neg d hd₀ hd₁ (by linear_combination hs : (R 1 : ℂ) + R 2 + R 0 = d)
  have rev {a b : Circle} (he : a ≠ -b) : b ≠ -a := fun eq => he (by rw [eq, neg_neg])
  fin_cases i <;> fin_cases j <;> first | exact (Circle.neg_ne_self _).symm | exact h01 | exact h02 | exact h12 | exact rev h01 | exact rev h02 | exact rev h12

/-- Defined as a product on the circle; `B_coe` identifies its rational formula. -/
def B (u : Circle) : Circle := ∏ i, roots d hd₀ hd₁ u i

@[fun_prop] theorem continuous_B : Continuous (B d hd₀ hd₁) :=
  continuous_finsetProd _ fun i _ => continuous_roots d hd₀ hd₁ i

private theorem B_prod (u : Circle) : (B d hd₀ hd₁ u : ℂ) =
    (roots d hd₀ hd₁ u 0 : ℂ) * roots d hd₀ hd₁ u 1 * roots d hd₀ hd₁ u 2 := by
  simp only [B, Fin.prod_univ_three, Circle.coe_mul]

private theorem conj_circle (z : Circle) : conj (z : ℂ) = (z : ℂ)⁻¹ :=
  z.coe_inv_eq_conj.symm.trans (Circle.coe_inv z)

/-- Conjugate the sum and multiply by the three unit roots. -/
private theorem triple_pairs {u v w : Circle} (hs : (u : ℂ) + v + w = d) :
    (u : ℂ)*v + u*w + v*w = d*(u*v*(w : ℂ)) := by
  have he := congrArg (starRingEnd ℂ) hs
  simp only [map_add, conj_ofReal, conj_circle] at he
  field_simp at he
  linear_combination he

/-- Factorization holds at every complex argument, not just on the unit circle. -/
theorem cubic_factor (u : Circle) (z : ℂ) : ∏ i, (z - (roots d hd₀ hd₁ u i : ℂ)) =
    z^3 - d*z^2 + d*(B d hd₀ hd₁ u : ℂ)*z - B d hd₀ hd₁ u := by
  let R := roots d hd₀ hd₁ u
  have hs : (R 0 : ℂ) + R 1 + R 2 = d := by simpa only [Fin.sum_univ_three] using sum_roots d hd₀ hd₁ u
  have hp := triple_pairs d hs
  rw [Fin.prod_univ_three, B_prod]
  change (z - (R 0 : ℂ)) * (z - R 1) * (z - R 2) = z^3 - d*z^2 + d*((R 0 : ℂ)*R 1*R 2)*z - (R 0 : ℂ)*R 1*R 2
  linear_combination -z^2*hs + z*hp

private theorem cubic_at (u : Circle) (i : Fin 3) :
    let z : ℂ := roots d hd₀ hd₁ u i
    z^3 - d*z^2 + d*(B d hd₀ hd₁ u : ℂ)*z - B d hd₀ hd₁ u = 0 := by
  dsimp only
  rw [← cubic_factor]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

private theorem one_sub_ne {x : ℂ} (hx : ‖x‖ < 1) : 1-x ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hx
  exact hx.false

include hd₀ hd₁ in
private theorem B_den_ne (u : Circle) : 1 - (d : ℂ)*u ≠ 0 :=
  one_sub_ne (by rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hd₀.le])

theorem B_coe (u : Circle) : (B d hd₀ hd₁ u : ℂ) = (u : ℂ)^2*(u-d)/(1-d*u) := by
  apply (eq_div_iff (B_den_ne d hd₀ hd₁ u)).mpr
  have hc := cubic_at d hd₀ hd₁ u 0
  simp only [roots_zero] at hc
  linear_combination -hc

/-- Reading off the fibers does not introduce false solutions at a pole. -/
theorem B_eq_iff_cubic (v : Circle) (b : ℂ) : (B d hd₀ hd₁ v : ℂ) = b ↔
    (v : ℂ)^3 - d*v^2 + d*b*v - b = 0 := by
  rw [B_coe, div_eq_iff (B_den_ne d hd₀ hd₁ v)]
  constructor <;> intro he <;> linear_combination he

@[simp] theorem B_roots (u : Circle) (i : Fin 3) : B d hd₀ hd₁ (roots d hd₀ hd₁ u i) = B d hd₀ hd₁ u :=
  Circle.ext ((B_eq_iff_cubic d hd₀ hd₁ _ _).mpr (cubic_at d hd₀ hd₁ u i))

theorem range_roots (u : Circle) : Set.range (roots d hd₀ hd₁ u) = {z | B d hd₀ hd₁ z = B d hd₀ hd₁ u} := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩; exact B_roots d hd₀ hd₁ u i
  · intro he
    have hv := (B_eq_iff_cubic d hd₀ hd₁ v _).mp (congrArg (fun x : Circle => (x : ℂ)) he)
    rw [← cubic_factor, Finset.prod_eq_zero_iff] at hv
    obtain ⟨i, _, hi⟩ := hv
    exact ⟨i, Circle.ext (sub_eq_zero.mp hi).symm⟩

theorem range_roots_swap (u : Circle) (i : Fin 3) :
    Set.range (roots d hd₀ hd₁ (roots d hd₀ hd₁ u i)) = Set.range (roots d hd₀ hd₁ u) := by
  rw [range_roots, range_roots, B_roots]

/-- The reciprocal of the angular derivative. -/
def h (u : Circle) : ℝ := 1 / (2 + (1-d^2)/‖(u : ℂ)-d‖^2)

include hd₀ hd₁ in
private theorem gap_pos : 0 < 1 - d^2 := by
  nlinarith [mul_pos (sub_pos.mpr hd₁) (by linarith : 0 < 1+d)]

include hd₀ hd₁ in
private theorem dist_pos (u : Circle) : 0 < ‖(u : ℂ)-d‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp (chord_ne d hd₀ hd₁ u)).symm)

include hd₀ hd₁ in
private theorem deriv_gt (u : Circle) : 2 < 2 + (1-d^2)/‖(u : ℂ)-d‖^2 :=
  lt_add_of_pos_right _ (div_pos (gap_pos d hd₀ hd₁) (pow_pos (dist_pos d hd₀ hd₁ u) 2))

include hd₀ hd₁ in
theorem h_pos (u : Circle) : 0 < h d u := one_div_pos.mpr ((by norm_num : (0:ℝ)<2).trans (deriv_gt d hd₀ hd₁ u))

include hd₀ hd₁ in
theorem h_lt_half (u : Circle) : h d u < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (deriv_gt d hd₀ hd₁ u)

include hd₀ hd₁ in
@[fun_prop] theorem continuous_h : Continuous (h d) := by
  have hc : Continuous (fun u : Circle => (u : ℂ) - (d : ℂ)) := continuous_subtype_val.sub continuous_const
  have hq := (continuous_const (y := 1-d^2)).div (hc.norm.pow 2) (fun u => pow_ne_zero _ (dist_pos d hd₀ hd₁ u).ne')
  exact continuous_const.div (continuous_const.add hq) (fun u => ((by norm_num : (0:ℝ)<2).trans (deriv_gt d hd₀ hd₁ u)).ne')

include hd₀ hd₁ in
/-- Symmetric in the other two slots. This version applies to any three unit
points summing to `d`, without first choosing a basepoint or enumeration. -/
theorem h_complex (u v w : Circle) (hs : (u : ℂ) + v + w = d) :
    (h d u : ℂ) = (u : ℂ)*(u-d)/((u-v)*(u-w)) := by
  let m := ‖(u : ℂ)-d‖^2
  have hm : 0 < m := pow_pos (dist_pos d hd₀ hd₁ u) _
  have hden : 0 < 2*m + (1-d^2) := add_pos (by positivity) (gap_pos d hd₀ hd₁)
  have hre : h d u = m/(2*m + (1-d^2)) := by
    change 1 / (2 + (1-d^2)/m) = _
    field_simp
  rw [hre]
  push_cast
  have hD : (2 : ℂ)*m + (1-(d : ℂ)^2) ≠ 0 := by exact_mod_cast hden.ne'
  have huv := (triple_ne d hd₀ hd₁ hs).imp Circle.ext
  have huw := (triple_ne d hd₀ hd₁ (by linear_combination hs : (u : ℂ)+w+v=d)).imp Circle.ext
  apply (div_eq_div_iff hD (mul_ne_zero (sub_ne_zero.mpr huv) (sub_ne_zero.mpr huw))).mpr
  have hmC : (m : ℂ) = ((u : ℂ)-d)*(1-d*u)/u := by
    apply (eq_div_iff u.coe_ne_zero).mpr
    simp only [m, ofReal_pow, ← Complex.mul_conj', map_sub, conj_ofReal, conj_circle]
    field_simp
  have hvw : (v : ℂ)*w*(1-d*u) = (u : ℂ)*(u-d) := by
    linear_combination triple_pairs d hs - (u : ℂ)*hs
  have hder : ((u : ℂ)-v)*(u-w)*(1-d*u) = (2*(u : ℂ)^2-d*u)*(1-d*u) + u*(u-d) := by
    linear_combination hvw - (u : ℂ)*(1-d*u)*hs
  rw [hmC]
  field_simp
  linear_combination ((u : ℂ)-d)*hder

include hd₀ hd₁ in
private theorem num_coeffs (u v w : Circle) (hs : (u : ℂ) + v + w = d) :
    (h d u : ℂ) + h d v + h d w = 1 ∧
    (h d u : ℂ)*(v+(w : ℂ)) + (h d v : ℂ)*(u+(w : ℂ)) + (h d w : ℂ)*(u+(v : ℂ)) = d ∧
    (h d u : ℂ)*v*w + (h d v : ℂ)*u*w + (h d w : ℂ)*u*v = 0 := by
  have s₁ : (v : ℂ)+u+w = d := by linear_combination hs
  have s₂ : (w : ℂ)+u+v = d := by linear_combination hs
  have h₀₁ : (u : ℂ) ≠ v := (triple_ne d hd₀ hd₁ hs).imp Circle.ext
  have h₂₀ : (w : ℂ) ≠ u := (triple_ne d hd₀ hd₁ s₂).imp Circle.ext
  have h₁₂ : (v : ℂ) ≠ w := (triple_ne d hd₀ hd₁ (by linear_combination hs : (v : ℂ)+w+u=d)).imp Circle.ext
  rw [h_complex d hd₀ hd₁ _ _ _ hs, h_complex d hd₀ hd₁ _ _ _ s₁, h_complex d hd₀ hd₁ _ _ _ s₂]
  refine ⟨?_, ?_, ?_⟩ <;>
    field_simp [sub_ne_zero.mpr h₀₁, sub_ne_zero.mpr h₂₀, sub_ne_zero.mpr h₁₂,
      sub_ne_zero.mpr h₀₁.symm, sub_ne_zero.mpr h₂₀.symm, sub_ne_zero.mpr h₁₂.symm] <;> ring

theorem sum_h (u : Circle) : ∑ i, h d (roots d hd₀ hd₁ u i) = 1 := by
  let R := roots d hd₀ hd₁ u
  have hs : (R 0 : ℂ)+R 1+R 2 = d := by simpa only [Fin.sum_univ_three] using sum_roots d hd₀ hd₁ u
  rw [Fin.sum_univ_three]
  exact_mod_cast (num_coeffs d hd₀ hd₁ _ _ _ hs).1

/-- Cleared generating identity after base change. The same algebra applies to
complex arguments in the disk and to the formal indeterminate. -/
private theorem transfer_cross {A : Type*} [CommRing A] (φ : ℂ →+* A) (t : A)
    (u : Circle) (g : Fin 3 → A) (hg : ∀ i, g i * (1 - φ (roots d hd₀ hd₁ u i : ℂ)*t) = 1) :
    (∑ i, φ (h d (roots d hd₀ hd₁ u i) : ℂ)*g i) *
      (1 - φ d*t - φ (B d hd₀ hd₁ u : ℂ)*t^2*(t-φ d)) = 1 - φ d*t := by
  let R := roots d hd₀ hd₁ u
  let Z (i : Fin 3) := φ (R i : ℂ)
  let H (i : Fin 3) := φ (h d (R i) : ℂ)
  let b := φ (B d hd₀ hd₁ u : ℂ)
  let q (i : Fin 3) := 1-Z i*t
  have hs : (R 0 : ℂ)+R 1+R 2 = d := by simpa only [Fin.sum_univ_three] using sum_roots d hd₀ hd₁ u
  obtain ⟨hc₀,hc₁,hc₂⟩ := num_coeffs d hd₀ hd₁ _ _ _ hs
  have h₀ : H 0+H 1+H 2 = 1 := by simpa only [map_add, map_one] using congrArg φ hc₀
  have h₁ : H 0*(Z 1+Z 2) + H 1*(Z 0+Z 2) + H 2*(Z 0+Z 1) = φ d := by
    simpa only [map_add,map_mul] using congrArg φ hc₁
  have h₂ : H 0*Z 1*Z 2 + H 1*Z 0*Z 2 + H 2*Z 0*Z 1 = 0 := by
    simpa only [map_add,map_mul,map_zero] using congrArg φ hc₂
  have hnum : H 0*q 1*q 2 + H 1*q 0*q 2 + H 2*q 0*q 1 = 1 - φ d*t := by
    dsimp only [q]; linear_combination h₀ - t*h₁ + t^2*h₂
  have hz : Z 0+Z 1+Z 2 = φ d := by simpa only [map_add] using congrArg φ hs
  have hb : Z 0*Z 1*Z 2 = b := by simpa only [map_mul] using congrArg φ (B_prod d hd₀ hd₁ u).symm
  have hp : Z 0*Z 1+Z 0*Z 2+Z 1*Z 2 = φ d*b := by
    simpa only [Z, map_add, map_mul, ← hb] using congrArg φ (triple_pairs d hs)
  have hfac : q 0*q 1*q 2 = 1 - φ d*t - b*t^2*(t-φ d) := by
    dsimp only [q]; linear_combination -t*hz + t^2*hp - t^3*hb
  rw [Fin.sum_univ_three]
  change (H 0*g 0 + H 1*g 1 + H 2*g 2)*(1 - φ d*t - b*t^2*(t-φ d)) = _
  rw [← hfac, ← hnum]
  change ∀ i, g i * q i = 1 at hg
  linear_combination (H 0*q 1*q 2)*(hg 0) + (H 1*q 0*q 2)*(hg 1) + (H 2*q 0*q 1)*(hg 2)

/-- The resolvent of the finite fiber kernel, with all denominators valid on the open disk. -/
theorem rational_moment (u : Circle) (t : ℂ) (ht : ‖t‖ < 1) :
    (∑ i, (h d (roots d hd₀ hd₁ u i) : ℂ)/(1 - t*(roots d hd₀ hd₁ u i : ℂ))) =
      1 / (1 - (B d hd₀ hd₁ u : ℂ)*t^2*(t-d)/(1-d*t)) := by
  let R := roots d hd₀ hd₁ u
  let D := 1-(d : ℂ)*t
  let E := (B d hd₀ hd₁ u : ℂ)*t^2*(t-d)
  have hd : D ≠ 0 := one_sub_ne (by
    rw [norm_mul, Complex.norm_of_nonneg hd₀.le]
    nlinarith [mul_pos hd₀ (sub_pos.mpr ht)])
  have hz (i) : 1-(R i : ℂ)*t ≠ 0 := one_sub_ne (by rwa [norm_mul, Circle.norm_coe, one_mul])
  let F := ∑ i, (h d (R i) : ℂ)/(1 - t*(R i : ℂ))
  have hf : F*(D-E) = D := by
    simpa only [F,R,D,E,div_eq_mul_inv, mul_comm t (roots d hd₀ hd₁ u _ : ℂ), RingHom.id_apply] using
      transfer_cross d hd₀ hd₁ (RingHom.id ℂ) t u _ (fun i => inv_mul_cancel₀ (hz i))
  have hde : D-E ≠ 0 := by rintro he; exact hd (by simpa only [he,mul_zero] using hf.symm)
  have hdiv : 1-E/D = (D-E)/D := by field_simp
  change F = 1/(1-E/D)
  rw [hdiv, div_div_eq_mul_div, one_mul]
  exact (eq_div_iff hde).mpr hf

/-! ### Formal power series moments (no analytic convergence needed) -/
open PowerSeries
open scoped PowerSeries

/-- `1/(1-aX)`, presented by its coefficients. -/
def geomSeries (a : ℂ) : ℂ⟦X⟧ := mk (a ^ ·)

@[simp] theorem coeff_geomSeries (a : ℂ) (n : ℕ) : coeff n (geomSeries a) = a^n := coeff_mk _ _

private theorem geomSeries_mul (a : ℂ) : geomSeries a * (1-C a*X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  ext (_ | n)
  · simp [coeff_zero_eq_constantCoeff, geomSeries]
  · simp [coeff_mul_C, pow_succ]

private theorem geomSeries_eq_inv (a : ℂ) : geomSeries a = (1-C a*X)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (geomSeries_mul a)

/-- The tail left after dividing the Blaschke series by `X^2`. -/
def seriesTail : ℂ⟦X⟧ := (X-C (d : ℂ)) * (1-C (d : ℂ)*X)⁻¹

/-- The formal Taylor series of the Blaschke product. -/
def BSeries : ℂ⟦X⟧ := X^2 * seriesTail d

@[simp] theorem constantCoeff_seriesTail : constantCoeff (seriesTail d) = -(d : ℂ) := by
  simp [seriesTail, ← geomSeries_eq_inv, geomSeries]

@[simp] theorem coeff_one_seriesTail : coeff 1 (seriesTail d) = 1 - (d : ℂ)^2 := by
  rw [seriesTail, ← geomSeries_eq_inv, sub_mul, map_sub, coeff_C_mul]
  rw [coeff_succ_X_mul 0, coeff_geomSeries, coeff_geomSeries]; ring

@[simp] theorem constantCoeff_BSeries : constantCoeff (BSeries d) = 0 := by simp [BSeries]

theorem BSeries_hasSubst : HasSubst (BSeries d) := .of_constantCoeff_zero' (constantCoeff_BSeries d)

/-- Formal resolvent (inverses here are of units with constant coefficient 1). -/
theorem series_moment (u : Circle) :
    (∑ i, C (h d (roots d hd₀ hd₁ u i) : ℂ)*geomSeries (roots d hd₀ hd₁ u i : ℂ)) =
      (1-C (B d hd₀ hd₁ u : ℂ)*BSeries d)⁻¹ := by
  let R := roots d hd₀ hd₁ u
  let F := ∑ i, C (h d (R i) : ℂ)*geomSeries (R i : ℂ)
  let D := 1 - C (d : ℂ)*X
  let b : ℂ := B d hd₀ hd₁ u
  have hc : F*(D-C b*X^2*(X-C (d : ℂ))) = D :=
    transfer_cross d hd₀ hd₁ C X u _ (fun i => geomSeries_mul (R i))
  have hD : constantCoeff D = 1 := by simp [D]
  have hD' : D ≠ 0 := by intro he; simp [he] at hD
  have hfac : (1-C b*BSeries d)*D = D-C b*X^2*(X-C (d : ℂ)) := by
    change (1-C b*(X^2*((X-C (d : ℂ))*D⁻¹)))*D = _
    linear_combination -(C b*X^2*(X-C (d : ℂ)))*(PowerSeries.inv_mul_cancel D (by simp [hD]))
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
  apply (mul_left_inj' hD').mp
  change (F*(1-C b*BSeries d))*D = 1*D
  rw [mul_assoc, hfac, hc, one_mul]

/-- Substitution by `BSeries d` never requires inputs beyond `n/2` for coefficient `n`. -/
theorem coeff_subst_BSeries (f : ℂ⟦X⟧) (n : ℕ) : coeff n (subst (BSeries d) f) =
    ∑ k ∈ Finset.range (n/2+1), coeff n ((BSeries d)^k) * coeff k f := by
  classical
  rw [coeff_subst' (BSeries_hasSubst d)]
  simp only [smul_eq_mul, mul_comm (coeff _ f)]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply Finset.mem_range.mpr
  by_contra! hk'
  have hz : coeff n ((BSeries d)^k) = 0 := by
    rw [BSeries, mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg (by omega)]
  exact hk (by simp [hz])

private theorem geomSeries_subst (a : ℂ) : subst (BSeries d) (geomSeries a) = (1-C a*BSeries d)⁻¹ := by
  let σ : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧ := substAlgHom (BSeries_hasSubst d)
  have hC : σ (C a) = C a := σ.commutes a
  have hX : σ X = BSeries d := substAlgHom_X _
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
  rw [← coe_substAlgHom (BSeries_hasSubst d)]
  change σ (geomSeries a) * (1-C a*BSeries d) = 1
  simpa only [map_mul, map_sub, map_one, hC, hX] using congrArg σ (geomSeries_mul a)

/-- All coefficients of the root-weight kernel. -/
theorem coeff_moment (u : Circle) (n : ℕ) :
    (∑ i, (h d (roots d hd₀ hd₁ u i) : ℂ)*(roots d hd₀ hd₁ u i : ℂ)^n) =
      ∑ k ∈ Finset.range (n/2+1), coeff n ((BSeries d)^k) * (B d hd₀ hd₁ u : ℂ)^k := by
  have hs := series_moment d hd₀ hd₁ u
  rw [← geomSeries_subst] at hs
  simpa only [map_sum,coeff_C_mul,coeff_geomSeries,coeff_subst_BSeries] using congrArg (coeff n) hs

/-- The whole enumeration as a continuous function into the finite product. -/
theorem continuous_roots_map : Continuous (roots d hd₀ hd₁) := continuous_pi (continuous_roots d hd₀ hd₁)

/-- Sums over fibers are independent of the choice of basepoint. -/
theorem sum_fiber_eq {A : Type*} [AddCommMonoid A] (g : Circle → A) {u v : Circle}
    (he : B d hd₀ hd₁ u = B d hd₀ hd₁ v) :
    ∑ i, g (roots d hd₀ hd₁ u i) = ∑ i, g (roots d hd₀ hd₁ v i) := by
  classical
  let R := roots d hd₀ hd₁
  have himg : Finset.univ.image (R u) = Finset.univ.image (R v) := by
    apply Finset.coe_inj.mp
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, R, range_roots, he]
  rw [← Finset.sum_image (roots_injective d hd₀ hd₁ u).injOn,
    ← Finset.sum_image (roots_injective d hd₀ hd₁ v).injOn]
  exact congrArg (fun s : Finset Circle => ∑ z ∈ s, g z) himg

/-- Complex-valued averaging over the three roots. No measurability assumptions
are needed for this finite pointwise operator. -/
def T (f : Circle → ℂ) (u : Circle) : ℂ := ∑ i, (h d (roots d hd₀ hd₁ u i) : ℂ) * f (roots d hd₀ hd₁ u i)

theorem T_roots (f : Circle → ℂ) (u : Circle) (i : Fin 3) :
    T d hd₀ hd₁ f (roots d hd₀ hd₁ u i) = T d hd₀ hd₁ f u :=
  sum_fiber_eq d hd₀ hd₁ (fun z => (h d z : ℂ)*f z) (B_roots d hd₀ hd₁ u i)

theorem T_pow (n : ℕ) (u : Circle) : T d hd₀ hd₁ (fun z => (z : ℂ)^n) u =
    ∑ k ∈ Finset.range (n/2+1), coeff n ((BSeries d)^k) * (B d hd₀ hd₁ u : ℂ)^k :=
  coeff_moment d hd₀ hd₁ u n

/-! ### Bundled deck transformations -/
private theorem root_options (u x : Circle) (hx : B d hd₀ hd₁ x = B d hd₀ hd₁ u) :
    x = u ∨ x = roots d hd₀ hd₁ u 1 ∨ x = roots d hd₀ hd₁ u 2 := by
  have he : x ∈ Set.range (roots d hd₀ hd₁ u) := by rw [range_roots]; exact hx
  obtain ⟨i, hi⟩ := he
  fin_cases i
  · exact Or.inl hi.symm
  · exact Or.inr (Or.inl hi.symm)
  · exact Or.inr (Or.inr hi.symm)

/-- Slot 1 acts by a three-cycle on each fiber. In particular slot 2 really is
the inverse branch, not merely a selector with the same range as a set. -/
theorem deck_relations :
    let p := fun u => roots d hd₀ hd₁ u 1
    let q := fun u => roots d hd₀ hd₁ u 2
    (∀ x, p (p x) = q x) ∧ (∀ x, p (q x) = x) ∧ (∀ x, q (p x) = x) := by
  let p := fun u => roots d hd₀ hd₁ u 1
  let q := fun u => roots d hd₀ hd₁ u 2
  have hp := continuous_roots d hd₀ hd₁ 1
  have hq := continuous_roots d hd₀ hd₁ 2
  have hp₀ x : p x ≠ x := (roots_injective d hd₀ hd₁ x).ne (by decide : (1:Fin 3) ≠ 0)
  have hq₀ x : q x ≠ x := (roots_injective d hd₀ hd₁ x).ne (by decide : (2:Fin 3) ≠ 0)
  have hpq x : p x ≠ q x := (roots_injective d hd₀ hd₁ x).ne (by decide : (1:Fin 3) ≠ 2)
  have opts x : p (q x) = x ∨ p (q x) = p x ∨ p (q x) = q x :=
    root_options d hd₀ hd₁ _ _ (by simp only [p,q,B_roots])
  have either_pp x : p (p x) = x ∨ p (p x) = q x := by
    rcases root_options d hd₀ hd₁ x (p (p x)) (by simp only [p,B_roots]) with he | he | he
    · exact Or.inl he
    · exact False.elim (hp₀ (p x) he)
    · exact Or.inr he
  -- The two possibilities for p² are closed and disjoint, so one holds everywhere.
  let S := {x | p (p x) = x}
  have hsc : Sᶜ = {x | p (p x) = q x} := by
    ext x; change (¬p (p x) = x) ↔ p (p x) = q x
    exact ⟨(either_pp x).resolve_left, fun he he' => hq₀ x (he.symm.trans he')⟩
  have hcl : IsClopen S := ⟨isClosed_eq (hp.comp hp) continuous_id, by
    rw [← isClosed_compl_iff, hsc]; exact isClosed_eq (hp.comp hp) hq⟩
  have pp (x) : p (p x) = q x := by
    rcases isClopen_iff.mp hcl with hs | hs
    · apply (either_pp x).resolve_left
      intro he; exact Set.notMem_empty x (hs ▸ (he : x ∈ S))
    · -- A fixed-point-free involution cannot act on a three-element fiber.
      have inv : Function.LeftInverse p p := fun y => (show y ∈ S by rw [hs]; exact Set.mem_univ _)
      rcases opts x with he | he | he
      · exact False.elim (hpq x ((congrArg p he).symm.trans (inv _)))
      · exact False.elim (hq₀ x (inv.injective he))
      · exact False.elim (hp₀ (q x) he)
  have pq (x) : p (q x) = x := by
    rcases opts x with he | he | he
    · exact he
    · exact False.elim (hq₀ (q x) ((pp _).symm.trans ((congrArg p he).trans (pp x))))
    · exact False.elim (hp₀ (q x) he)
  exact ⟨pp, pq, fun x => (pp (p x)).symm.trans ((congrArg p (pp x)).trans (pq x))⟩

/-- First nonidentity deck homeomorphism; its inverse is slot 2. -/
def deckStep : Circle ≃ₜ Circle where
  toFun u := roots d hd₀ hd₁ u 1
  invFun u := roots d hd₀ hd₁ u 2
  left_inv := (deck_relations d hd₀ hd₁).2.2
  right_inv := (deck_relations d hd₀ hd₁).2.1
  continuous_toFun := continuous_roots d hd₀ hd₁ 1
  continuous_invFun := continuous_roots d hd₀ hd₁ 2

/-- Bundled version of the three slots; `B_roots` says that each preserves `B`. -/
def deck (i : Fin 3) : Circle ≃ₜ Circle :=
  ![Homeomorph.refl Circle, deckStep d hd₀ hd₁, (deckStep d hd₀ hd₁).symm] i

@[simp] theorem deck_apply (i : Fin 3) (u : Circle) : deck d hd₀ hd₁ i u = roots d hd₀ hd₁ u i := by
  fin_cases i <;> rfl

end HNSix.Fibers
