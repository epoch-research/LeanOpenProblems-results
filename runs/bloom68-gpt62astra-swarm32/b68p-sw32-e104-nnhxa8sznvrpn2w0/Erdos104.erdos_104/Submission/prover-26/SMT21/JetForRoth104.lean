import Submission.JetVal104
import Submission.Foundation19.FieldTheory.FunctionField.Place.Basic

/-! # Order of a regular jet comparator at an ordinary place

When `f - a` has order `r > 1` and differentiation lowers that order by one,
the change in the derivative coordinate dominates the change in the value
coordinate. A unit vertical derivative of the comparator detects that change
exactly. Here `P.ord 0 = 0`, so a unit requires both nonvanishing and order zero.
-/

open TauCeti Polynomial
open scoped Polynomial.Bivariate WithZero

namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- At a multiple contact with an integral regular anchor jet, `Q(f,Df)`
is nonzero and has order exactly `ord(f-a) - 1`. Only the derivative-drop
identity for `f-a` itself is needed. -/
theorem regular_jet_ne_zero_and_ord (P : Place K F) (D : Derivation K F F)
    {Q : F[X][Y]} {a f : F} (hQ : ∀ i j : ℕ, (Q.coeff i).coeff j ∈ P.integers)
    (ha : a ∈ P.integers) (hDa : D a ∈ P.integers)
    (hr : 1 < P.ord (f - a)) (hdrop : P.ord (D (f - a)) = P.ord (f - a) - 1)
    (hroot : Q.evalEval a (D a) = 0) (hY : Q.derivative.evalEval a (D a) ≠ 0)
    (hYord : P.ord (Q.derivative.evalEval a (D a)) = 0) :
    Q.evalEval f (D f) ≠ 0 ∧ P.ord (Q.evalEval f (D f)) = P.ord (f - a) - 1 := by
  rw [map_sub] at hdrop
  have hx : f - a ≠ 0 := fun h => by simp [h] at hr
  have hpos : 0 < P.ord (D f - D a) := by omega
  have hy : D f - D a ≠ 0 := fun h => by simp [h] at hpos
  have hd : P.valuation (f - a) < P.valuation (D f - D a) := by
    rw [P.valuation_eq_exp_neg_ord hx, P.valuation_eq_exp_neg_ord hy, WithZero.exp_lt_exp]
    omega
  have hs := (P.valuation_lt_one_iff_ord_pos hy).2 hpos
  -- Integrality at the perturbed jet follows from closeness to the integral anchor.
  have hf : P.valuation f ≤ 1 := by
    simpa only [sub_add_cancel] using P.valuation.map_add_le (hd.trans hs).le (P.mem_integers_iff.1 ha)
  have hDf : P.valuation (D f) ≤ 1 := by
    simpa only [sub_add_cancel] using P.valuation.map_add_le hs.le (P.mem_integers_iff.1 hDa)
  have hu : P.valuation (Q.derivative.evalEval a (D a)) = 1 := by
    rw [P.valuation_eq_exp_neg_ord hY, hYord, neg_zero, WithZero.exp_zero]
  have he := JetVal.regular_jet P.valuation (p := Q) (fun i j => P.mem_integers_iff.1 (hQ i j))
    (P.mem_integers_iff.1 ha) (P.mem_integers_iff.1 hDa) hf hDf hu hd hs
  rw [hroot, sub_zero] at he
  exact ⟨P.valuation.ne_zero_iff.mp (he.trans_ne (P.valuation.ne_zero_iff.mpr hy)),
    (congrArg (fun v : ℤᵐ⁰ => -v.log) he).trans hdrop⟩

end Erdos104.Wronskian
