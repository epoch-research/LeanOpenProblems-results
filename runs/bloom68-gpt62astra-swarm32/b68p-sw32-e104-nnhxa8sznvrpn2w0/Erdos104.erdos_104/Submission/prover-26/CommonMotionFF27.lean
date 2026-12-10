import Submission.CommonMotion27
import Submission.Foundation19.FieldTheory.FunctionField.Divisor.ProductFormula
import Submission.Foundation19.FieldTheory.FunctionField.Differential.Kaehler

/-! # Function-field height and velocity of a common-curve motion -/

noncomputable section
namespace Erdos104.CommonMotion27.Motion
open IntermediateField TauCeti
universe u v
variable {F : Type u} [Field F] [CharZero F] (m : Motion.{u,v} F)

theorem hF : IsFunctionField m.k m.K := ⟨m.t,m.transc,m.finite⟩

/-- Fixed `k`-derivation for the entire diagram. -/
def delta : Derivation m.k m.K m.K := derivativeOfSeparating m.transc

@[simp] theorem delta_t : m.delta m.t = 1 := derivativeOfSeparating_self m.transc

theorem delta_ne_zero {x : m.K} (hx : Transcendental m.k x) : m.delta x ≠ 0 := by
  intro hz
  let := m.hF.finiteDimensional_adjoin hx
  let : Algebra.IsSeparable m.k⟮x⟯ m.K := inferInstance
  have H := congrArg m.delta.liftKaehlerDifferential (derivativeOfSeparating_smul_D hx m.t)
  rw [map_smul] at H
  simp only [Derivation.liftKaehlerDifferential_comp_D, hz, smul_zero, m.delta_t, zero_ne_one] at H

theorem delta_D {p q : F × F} (h : Transcendental ℚ ((p.1-q.1)^2 + (p.2-q.2)^2)) :
    m.delta ((m.z p-m.z q)*(m.w p-m.w q)) ≠ 0 := m.delta_ne_zero (m.D_transc h)

theorem delta_D_expanded {p q : F × F} (h : Transcendental ℚ ((p.1-q.1)^2 + (p.2-q.2)^2)) :
    (m.delta (m.z p)-m.delta (m.z q))*(m.w p-m.w q) +
      (m.z p-m.z q)*(m.delta (m.w p)-m.delta (m.w q)) ≠ 0 := by
  simpa only [Derivation.leibniz, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
    map_sub, mul_comm (m.w p - m.w q), add_comm] using m.delta_D h

open Classical in
/-- Define height even when `x=0`, without a junk unit. -/
def H (x : m.K) : ℤ := if hx : x = 0 then 0 else Divisor.degree (Divisor.poles m.hF (Units.mk0 x hx))

@[simp] theorem H_zero : m.H 0 = 0 := by simp [H]

@[simp] theorem H_unit (x : m.Kˣ) : m.H x = Divisor.degree (Divisor.poles m.hF x) := by
  simp [H, Units.ne_zero x]

theorem H_alg {x : m.K} (hx : IsAlgebraic m.k x) : m.H x = 0 := by
  unfold H
  split
  · rfl
  rename_i h
  suffices Divisor.poles m.hF (Units.mk0 x h) = 0 by rw [this, Divisor.degree_zero]
  apply AlgebraicGeometry.WeilDivisor.ext
  intro P
  simp [P.ord_eq_zero_of_isAlgebraic hx]

theorem H_trans {x : m.K} (hx : Transcendental m.k x) : m.H x = Module.finrank m.k⟮x⟯ m.K := by
  have hin : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  rw [H, dif_neg hin]
  exact Divisor.degree_poles m.hF (Units.mk0 x hin) hx

theorem H_conj (x : m.K) : m.H (m.s x) = m.H x := by
  by_cases hx : Transcendental m.k x
  · rw [m.H_trans hx, m.H_trans ((m.transcendental_conj_iff x).mpr hx), m.finrank_conj x]
  · rw [m.H_alg (not_not.mp hx), m.H_alg (not_not.mp <| mt (m.transcendental_conj_iff x).mp hx)]

theorem H_z_eq_w (p : F × F) : m.H (m.z p) = m.H (m.w p) := by rw [← m.conj_z p, m.H_conj]

/-- Adapter for any zero-extended pole-degree height (e.g. PinABC.height and FF19's
`curveHeight`). The inputs are required only at zero and on units. -/
theorem split_height_of_units (height : m.K → ℤ) (h0 : height 0 = 0)
    (hp : ∀ x : m.Kˣ, height ↑x = Divisor.degree (Divisor.poles m.hF x)) (p : F × F) :
    height (m.z p) = height (m.w p) := by
  have he (x : m.K) : height x = m.H x := by
    by_cases hx : x=0
    · simpa [hx] using h0
    · exact (hp (Units.mk0 x hx)).trans (m.H_unit (Units.mk0 x hx)).symm
  rw [he,he,m.H_z_eq_w]

end Erdos104.CommonMotion27.Motion
