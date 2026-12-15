import Mathlib

/-!
# Elementary norm-graph algebra

The graph construction behind the sharp `K₃,₃` lower bound uses a quadratic
finite-field norm.  This file isolates the algebra over an arbitrary field
with an involutive automorphism.  It proves identities by ring calculations;
it does not postulate any extremal-graph theorem.
-/

namespace Erdos713SixVertexNorm

variable {L : Type*} [Field L]

/-- Norm associated to a field involution. -/
def conjNorm (σ : L ≃+* L) (x : L) : L := x * σ x

@[simp] theorem conjNorm_zero (σ : L ≃+* L) : conjNorm σ 0 = 0 := by
  simp [conjNorm]

@[simp] theorem conjNorm_mul (σ : L ≃+* L) (x y : L) :
    conjNorm σ (x * y) = conjNorm σ x * conjNorm σ y := by
  simp only [conjNorm, map_mul]
  ring

@[simp] theorem conjNorm_div (σ : L ≃+* L) (x y : L) :
    conjNorm σ (x / y) = conjNorm σ x / conjNorm σ y := by
  simp only [conjNorm, map_div₀, mul_div_mul_comm]

theorem conjNorm_ne_zero (σ : L ≃+* L) {x : L} (hx : x ≠ 0) : conjNorm σ x ≠ 0 :=
  mul_ne_zero hx ((map_ne_zero σ).mpr hx)

/-- The norm of `A + T*Y` has the expected two cross terms. -/
theorem conjNorm_affine (σ : L ≃+* L) (hσ : ∀ x, σ (σ x) = x)
    (A T Y : L) :
    conjNorm σ (A + T * Y) = conjNorm σ A + conjNorm σ T * conjNorm σ Y +
      (σ A * T * Y) + σ (σ A * T * Y) := by
  simp only [conjNorm, map_add, map_mul, hσ]
  ring

/-- Three distinct roots cannot satisfy the same monic quadratic equation. -/
theorem quadratic_three_roots (D E z₁ z₂ z₃ : L)
    (h₁ : z₁^2 - D*z₁ + E = 0) (h₂ : z₂^2 - D*z₂ + E = 0)
    (h₃ : z₃^2 - D*z₃ + E = 0) (h₁₂ : z₁ ≠ z₂) : z₃ = z₁ ∨ z₃ = z₂ := by
  have hprod : (z₁ - z₂) * (z₁ + z₂ - D) = 0 := by
    linear_combination h₁ - h₂
  have hD : D = z₁ + z₂ := by
    have hzero := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h₁₂)
    linear_combination -hzero
  have hE : E = z₁ * z₂ := by
    rw [hD] at h₁
    linear_combination h₁
  have hfact : (z₃ - z₁) * (z₃ - z₂) = 0 := by
    rw [hD, hE] at h₃
    linear_combination h₃
  rcases mul_eq_zero.mp hfact with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- A Möbius coordinate separates distinct possible neighbours. -/
theorem ratio_injective {p q x y : L} (hpq : p ≠ q)
    (hx : x + p ≠ 0) (hy : y + p ≠ 0)
    (h : (x + q) / (x + p) = (y + q) / (y + p)) : x = y := by
  have hc : (x + q) * (y + p) = (y + q) * (x + p) :=
    (div_eq_div_iff hx hy).mp h
  have hp : (q - p) * (x - y) = 0 := by
    linear_combination -hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hpq.symm))

/-- The third normalised distance is affine in the second. -/
theorem third_ratio_affine {p q r x : L} (hpq : p ≠ q) (hx : x + p ≠ 0) :
    1 - (r - p) / (q - p) + (r - p) / (q - p) * ((x + q) / (x + p)) =
      (x + r) / (x + p) := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  field_simp; ring

/-- For three distinct centers the coefficient in the norm reduction is nonzero. -/
theorem norm_reduction_coefficient_ne_zero (σ : L ≃+* L) {p q r : L}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    σ (1 - (r - p) / (q - p)) * ((r - p) / (q - p)) ≠ 0 := by
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hrp : r - p ≠ 0 := sub_ne_zero.mpr hpr.symm
  have ht : (r - p) / (q - p) ≠ 0 := div_ne_zero hrp hqp
  have ht1 : (r - p) / (q - p) ≠ 1 := by
    intro h
    have h' := (div_eq_one_iff_eq hqp).mp h
    apply hqr
    linear_combination -h'
  have hA : 1 - (r - p) / (q - p) ≠ 0 := sub_ne_zero.mpr ht1.symm
  exact mul_ne_zero ((map_ne_zero σ).mpr hA) ht

/-- Every common norm-neighbour produces a root of one fixed monic quadratic.
All coefficients depend only on the three centers, not on the neighbour. -/
theorem norm_common_neighbor_quadratic (σ : L ≃+* L) (hσ : ∀ x, σ (σ x) = x)
    {p q r a b c x z : L} (hpq : p ≠ q) (ha : a ≠ 0) (hz : z ≠ 0)
    (h1 : conjNorm σ (x + p) = a * z)
    (h2 : conjNorm σ (x + q) = b * z)
    (h3 : conjNorm σ (x + r) = c * z) :
    let T := (r - p) / (q - p)
    let A := 1 - T
    let C := σ A * T
    let D := c / a - conjNorm σ A - conjNorm σ T * (b / a)
    let E := conjNorm σ C * (b / a)
    let Z := C * ((x + q) / (x + p))
    Z^2 - D*Z + E = 0 := by
  have hx : x + p ≠ 0 := by
    intro h
    rw [h, conjNorm_zero] at h1
    exact (mul_ne_zero ha hz) h1.symm
  let T := (r - p) / (q - p)
  let A := 1 - T
  let C := σ A * T
  let Y := (x + q) / (x + p)
  let R := b / a
  let D := c / a - conjNorm σ A - conjNorm σ T * R
  let E := conjNorm σ C * R
  let Z := C * Y
  change Z^2 - D*Z + E = 0
  have hY : conjNorm σ Y = R := by
    dsimp [Y, R]
    rw [conjNorm_div, h2, h1]
    field_simp
  have hA : A + T*Y = (x + r) / (x + p) := by
    dsimp [A, T, Y]
    exact third_ratio_affine hpq hx
  have hAY : conjNorm σ (A + T*Y) = c / a := by
    rw [hA, conjNorm_div, h3, h1]
    field_simp
  have htrace : Z + σ Z = D := by
    have hh := conjNorm_affine σ hσ A T Y
    rw [hAY, hY] at hh
    dsimp [Z, C, D]
    linear_combination -hh
  have hprod : Z * σ Z = E := by
    have hh := conjNorm_mul σ C Y
    rw [hY] at hh
    change Z * σ Z = E at hh
    exact hh
  rw [← htrace, ← hprod]
  ring

/-- Three pairwise distinct centres and three distinct first coordinates cannot
satisfy all nine norm incidences.  This is the key `K₃,₃`-freeness calculation. -/
theorem norm_no_three_common_neighbors (σ : L ≃+* L) (hσ : ∀ x, σ (σ x) = x)
    {p q r a b c x₁ x₂ x₃ z₁ z₂ z₃ : L}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (ha : a ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0)
    (h11 : conjNorm σ (x₁ + p) = a * z₁)
    (h21 : conjNorm σ (x₁ + q) = b * z₁)
    (h31 : conjNorm σ (x₁ + r) = c * z₁)
    (h12 : conjNorm σ (x₂ + p) = a * z₂)
    (h22 : conjNorm σ (x₂ + q) = b * z₂)
    (h32 : conjNorm σ (x₂ + r) = c * z₂)
    (h13 : conjNorm σ (x₃ + p) = a * z₃)
    (h23 : conjNorm σ (x₃ + q) = b * z₃)
    (h33 : conjNorm σ (x₃ + r) = c * z₃)
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃) : False := by
  let T := (r - p) / (q - p)
  let A := 1 - T
  let C := σ A * T
  let D := c / a - conjNorm σ A - conjNorm σ T * (b / a)
  let E := conjNorm σ C * (b / a)
  let Z := fun x : L => C * ((x + q) / (x + p))
  have hC : C ≠ 0 := norm_reduction_coefficient_ne_zero σ hpq hpr hqr
  have hx₁ : x₁ + p ≠ 0 := by
    intro h
    rw [h, conjNorm_zero] at h11
    exact (mul_ne_zero ha hz₁) h11.symm
  have hx₂ : x₂ + p ≠ 0 := by
    intro h
    rw [h, conjNorm_zero] at h12
    exact (mul_ne_zero ha hz₂) h12.symm
  have hx₃ : x₃ + p ≠ 0 := by
    intro h
    rw [h, conjNorm_zero] at h13
    exact (mul_ne_zero ha hz₃) h13.symm
  have hZ_inj {x y : L} (hx : x + p ≠ 0) (hy : y + p ≠ 0)
      (h : Z x = Z y) : x = y := by
    apply ratio_injective hpq hx hy
    exact (mul_left_cancel₀ hC h)
  have hZ₁₂ : Z x₁ ≠ Z x₂ := fun h => hx₁₂ (hZ_inj hx₁ hx₂ h)
  have hZ₁₃ : Z x₁ ≠ Z x₃ := fun h => hx₁₃ (hZ_inj hx₁ hx₃ h)
  have hZ₂₃ : Z x₂ ≠ Z x₃ := fun h => hx₂₃ (hZ_inj hx₂ hx₃ h)
  have hquad₁ : (Z x₁)^2 - D * Z x₁ + E = 0 :=
    norm_common_neighbor_quadratic σ hσ hpq ha hz₁ h11 h21 h31
  have hquad₂ : (Z x₂)^2 - D * Z x₂ + E = 0 :=
    norm_common_neighbor_quadratic σ hσ hpq ha hz₂ h12 h22 h32
  have hquad₃ : (Z x₃)^2 - D * Z x₃ + E = 0 :=
    norm_common_neighbor_quadratic σ hσ hpq ha hz₃ h13 h23 h33
  rcases quadratic_three_roots D E (Z x₁) (Z x₂) (Z x₃)
      hquad₁ hquad₂ hquad₃ hZ₁₂ with h | h
  · exact hZ₁₃ h.symm
  · exact hZ₂₃ h.symm

end Erdos713SixVertexNorm
