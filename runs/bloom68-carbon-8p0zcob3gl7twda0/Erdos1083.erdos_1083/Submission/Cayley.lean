import FormalConjecturesUtil

/-!
# Cayley Transform for Skew-Symmetric Real Matrices and Rigid Motions

This module develops the real Cayley transform for skew-symmetric `d × d` matrices in `Erdos1083`:
1. `dotProduct_one_sub_mulVec_self`, `skewAdjoint_one_sub_ker_bot`:
   for `Ωᵀ = -Ω`, `⟨(1 - Ω) v, v⟩ = ⟨v, v⟩`, hence `(1 - Ω).mulVec v = 0 → v = 0`.
2. `skewAdjoint_isUnit_one_sub`, `skewAdjoint_det_one_sub_ne_zero`:
   invertibility (`IsUnit (1 - Ω)`) and nonvanishing determinant (`(1 - Ω).det ≠ 0`) via
   `Matrix.mulVec_injective_iff_isUnit`.
3. `cayleyRot`, `cayleyRot_orthogonal`, `dotProduct_cayleyRot_mulVec`:
   orthogonality `(cayleyRot Ω)ᵀ * cayleyRot Ω = 1` and dot-product preservation of
   `cayleyRot Ω = (1 - Ω)⁻¹ * (1 + Ω)`.
4. `cayleyTrans`, `cayleyIsom_eq_iff`:
   linear Cayley flat equivalence
   `(cayleyRot Ω).mulVec a + cayleyTrans Ω w = p ↔ (2 : ℝ) • w - Ω.mulVec (a + p) = a - p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix

namespace Erdos1083

/-- Quadratic form of a skew-symmetric real matrix vanishes identically: `⟨Ω v, v⟩ = 0`. -/
theorem dotProduct_mulVec_self_of_transpose_eq_neg {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (v : Fin d → ℝ) :
    dotProduct (Ω.mulVec v) v = 0 := by
  have h : dotProduct (Ω.mulVec v) v = -dotProduct (Ω.mulVec v) v := by
    calc
      dotProduct (Ω.mulVec v) v = dotProduct v (Ω.vecMul v) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
      _ = dotProduct v (Ωᵀ.mulVec v) := by
        rw [Matrix.mulVec_transpose]
      _ = dotProduct v ((-Ω).mulVec v) := by
        rw [hΩ]
      _ = -dotProduct (Ω.mulVec v) v := by
        rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm]
  linarith

/-- For a skew-symmetric matrix `Ω`, `⟨(1 - Ω) v, v⟩ = ⟨v, v⟩`. -/
theorem dotProduct_one_sub_mulVec_self {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (v : Fin d → ℝ) :
    dotProduct ((1 - Ω).mulVec v) v = dotProduct v v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct,
    dotProduct_mulVec_self_of_transpose_eq_neg hΩ v, sub_zero]

/-- Kernel of `1 - Ω` is trivial when `Ωᵀ = -Ω`:
`⟨(1 - Ω) v, v⟩ = ⟨v, v⟩`, and hence `(1 - Ω).mulVec v = 0 → v = 0`. -/
theorem skewAdjoint_one_sub_ker_bot {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (v : Fin d → ℝ) :
    (1 - Ω).mulVec v = 0 → v = 0 := by
  intro hv
  have hvv : dotProduct v v = 0 := by
    rw [← dotProduct_one_sub_mulVec_self hΩ v, hv, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp hvv

/-- Multiplication by `1 - Ω` is injective on `Fin d → ℝ` when `Ωᵀ = -Ω`. -/
theorem skewAdjoint_mulVec_one_sub_injective {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    Function.Injective (1 - Ω).mulVec := by
  intro u v huv
  have hsub : (1 - Ω).mulVec (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (skewAdjoint_one_sub_ker_bot hΩ (u - v) hsub)

/-- For skew-symmetric `Ω`, `1 - Ω` is invertible (`IsUnit (1 - Ω)`). -/
theorem skewAdjoint_isUnit_one_sub {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    IsUnit (1 - Ω) :=
  Matrix.mulVec_injective_iff_isUnit.mp (skewAdjoint_mulVec_one_sub_injective hΩ)

/-- For skew-symmetric `Ω`, `det (1 - Ω) ≠ 0`. -/
theorem skewAdjoint_det_one_sub_ne_zero {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    (1 - Ω).det ≠ 0 :=
  ((1 - Ω).isUnit_iff_isUnit_det.mp (skewAdjoint_isUnit_one_sub hΩ)).ne_zero

/-- For skew-symmetric `Ω`, `1 + Ω` is also invertible (`IsUnit (1 + Ω)`). -/
theorem skewAdjoint_isUnit_one_add {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    IsUnit (1 + Ω) := by
  have hneg : (-Ω)ᵀ = -(-Ω) := by rw [Matrix.transpose_neg, hΩ]
  simpa [sub_neg_eq_add] using skewAdjoint_isUnit_one_sub hneg

/-- Cayley rotation matrix `(1 - Ω)⁻¹ * (1 + Ω)` associated to a `d × d` real matrix `Ω`. -/
noncomputable def cayleyRot {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - Ω)⁻¹ * (1 + Ω)

/-- Factors `1 - Ω` and `1 + Ω` commute. -/
theorem one_sub_mul_one_add_comm {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) :
    (1 - Ω) * (1 + Ω) = (1 + Ω) * (1 - Ω) := by
  noncomm_ring

/-- `cayleyRot Ω` equals `(1 + Ω) * (1 - Ω)⁻¹` when `Ωᵀ = -Ω`. -/
theorem cayleyRot_eq_mul_inv {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    cayleyRot Ω = (1 + Ω) * (1 - Ω)⁻¹ := by
  have hdet : IsUnit (1 - Ω).det :=
    (1 - Ω).isUnit_iff_isUnit_det.mp (skewAdjoint_isUnit_one_sub hΩ)
  calc
    cayleyRot Ω = (1 - Ω)⁻¹ * (1 + Ω) * ((1 - Ω) * (1 - Ω)⁻¹) := by
      rw [cayleyRot, (1 - Ω).mul_nonsing_inv hdet, Matrix.mul_one]
    _ = (1 - Ω)⁻¹ * ((1 + Ω) * (1 - Ω)) * (1 - Ω)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = (1 - Ω)⁻¹ * ((1 - Ω) * (1 + Ω)) * (1 - Ω)⁻¹ := by
      rw [one_sub_mul_one_add_comm]
    _ = ((1 - Ω)⁻¹ * (1 - Ω)) * ((1 + Ω) * (1 - Ω)⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = (1 + Ω) * (1 - Ω)⁻¹ := by
      rw [(1 - Ω).nonsing_inv_mul hdet, Matrix.one_mul]

/-- The Cayley rotation matrix of a skew-symmetric matrix is orthogonal:
`(cayleyRot Ω)ᵀ * cayleyRot Ω = 1`. -/
theorem cayleyRot_orthogonal {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    (cayleyRot Ω)ᵀ * cayleyRot Ω = 1 := by
  have hdet_sub : IsUnit (1 - Ω).det :=
    (1 - Ω).isUnit_iff_isUnit_det.mp (skewAdjoint_isUnit_one_sub hΩ)
  have hdet_add : IsUnit (1 + Ω).det :=
    (1 + Ω).isUnit_iff_isUnit_det.mp (skewAdjoint_isUnit_one_add hΩ)
  have hT_sub : (1 - Ω)ᵀ = 1 + Ω := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hΩ, sub_neg_eq_add]
  have hT_add : (1 + Ω)ᵀ = 1 - Ω := by
    rw [Matrix.transpose_add, Matrix.transpose_one, hΩ, ← sub_eq_add_neg]
  have hT : (cayleyRot Ω)ᵀ = (1 + Ω)⁻¹ * (1 - Ω) := by
    rw [cayleyRot_eq_mul_inv hΩ, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hT_sub, hT_add]
  calc
    (cayleyRot Ω)ᵀ * cayleyRot Ω
        = ((1 + Ω)⁻¹ * (1 - Ω)) * ((1 - Ω)⁻¹ * (1 + Ω)) := by
          rw [hT, cayleyRot]
    _ = (1 + Ω)⁻¹ * ((1 - Ω) * (1 - Ω)⁻¹) * (1 + Ω) := by
          simp only [Matrix.mul_assoc]
    _ = (1 + Ω)⁻¹ * (1 + Ω) := by
          rw [(1 - Ω).mul_nonsing_inv hdet_sub, Matrix.mul_one]
    _ = 1 := (1 + Ω).nonsing_inv_mul hdet_add

/-- Right orthogonality identity `cayleyRot Ω * (cayleyRot Ω)ᵀ = 1` for skew-symmetric `Ω`. -/
theorem cayleyRot_mul_transpose_self {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    cayleyRot Ω * (cayleyRot Ω)ᵀ = 1 :=
  mul_eq_one_comm.mp (cayleyRot_orthogonal hΩ)

/-- `cayleyRot Ω` preserves `dotProduct` on `Fin d → ℝ` when `Ωᵀ = -Ω`. -/
theorem dotProduct_cayleyRot_mulVec {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (u v : Fin d → ℝ) :
    dotProduct ((cayleyRot Ω).mulVec u) ((cayleyRot Ω).mulVec v) = dotProduct u v := by
  calc
    dotProduct ((cayleyRot Ω).mulVec u) ((cayleyRot Ω).mulVec v)
        = dotProduct ((cayleyRot Ω).vecMul ((cayleyRot Ω).mulVec u)) v := by
          rw [Matrix.dotProduct_mulVec]
    _ = dotProduct ((cayleyRot Ω)ᵀ.mulVec ((cayleyRot Ω).mulVec u)) v := by
          rw [Matrix.mulVec_transpose]
    _ = dotProduct (((cayleyRot Ω)ᵀ * cayleyRot Ω).mulVec u) v := by
          rw [Matrix.mulVec_mulVec]
    _ = dotProduct u v := by
          rw [cayleyRot_orthogonal hΩ, Matrix.one_mulVec]

/-- Cayley translation vector `-((1 - Ω)⁻¹.mulVec ((2 : ℝ) • w))`. -/
noncomputable def cayleyTrans {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    Fin d → ℝ :=
  -((1 - Ω)⁻¹.mulVec ((2 : ℝ) • w))

/-- Exact linear Cayley flat equivalence for `Ωᵀ = -Ω`:
`(cayleyRot Ω).mulVec a + cayleyTrans Ω w = p ↔ (2 : ℝ) • w - Ω.mulVec (a + p) = a - p`. -/
theorem cayleyIsom_eq_iff {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (w a p : Fin d → ℝ) :
    (cayleyRot Ω).mulVec a + cayleyTrans Ω w = p ↔
      (2 : ℝ) • w - Ω.mulVec (a + p) = a - p := by
  have hdet : IsUnit (1 - Ω).det :=
    (1 - Ω).isUnit_iff_isUnit_det.mp (skewAdjoint_isUnit_one_sub hΩ)
  have hinj : Function.Injective (1 - Ω).mulVec :=
    skewAdjoint_mulVec_one_sub_injective hΩ
  rw [← hinj.eq_iff]
  have hL :
      (1 - Ω).mulVec ((cayleyRot Ω).mulVec a + cayleyTrans Ω w) =
        a + Ω.mulVec a - (2 : ℝ) • w := by
    calc
      (1 - Ω).mulVec ((cayleyRot Ω).mulVec a + cayleyTrans Ω w)
          = (1 - Ω).mulVec (((1 - Ω)⁻¹ * (1 + Ω)).mulVec a) +
              (1 - Ω).mulVec (-((1 - Ω)⁻¹.mulVec ((2 : ℝ) • w))) := by
            rw [cayleyRot, cayleyTrans, Matrix.mulVec_add]
      _ = ((1 - Ω) * ((1 - Ω)⁻¹ * (1 + Ω))).mulVec a -
            ((1 - Ω) * (1 - Ω)⁻¹).mulVec ((2 : ℝ) • w) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← sub_eq_add_neg]
      _ = (1 + Ω).mulVec a - (2 : ℝ) • w := by
            rw [← Matrix.mul_assoc, (1 - Ω).mul_nonsing_inv hdet, Matrix.one_mul, Matrix.one_mulVec]
      _ = a + Ω.mulVec a - (2 : ℝ) • w := by
            rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have hR : (1 - Ω).mulVec p = p - Ω.mulVec p := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hL, hR, Matrix.mulVec_add]
  constructor <;> intro h <;> ext i
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

end Erdos1083
