import Submission.E101.Field.CriticalJacobian
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Signed comparison periods

`wire : Fin n → W` is the cyclic list of visits (repetitions allowed), and
`third e` witnesses the comparison from visit `e` to the next. Swapping
endpoints with the same witness gives the inverse gain. No absolute values,
choice of logarithm, simple-cycle assumption, or global finiteness of wires.
-/

namespace E101.Critical

/-- A finite closed comparison walk, including its closing edge. -/
structure ComparisonCycle (W : Type*) (n : ℕ) where
  wire : Fin n → W
  third : Fin n → W

namespace ComparisonCycle

variable {W k K ι ρ : Type*} {n : ℕ} [Field K]
variable (c : ComparisonCycle W n)

/-- Target wire of the oriented comparison at `e`. -/
def target (e : Fin n) : W := c.wire (finRotate n e)

/-- Both differences are units: in particular reversed comparisons are legal. -/
def Regular (v : W → K) : Prop := ∀ e,
  v (c.wire e) ≠ v (c.third e) ∧ v (c.target e) ≠ v (c.third e)

/-- The actual signed affine comparison `(vᵢ-vₖ)/(vⱼ-vₖ)`. -/
def gain (v : W → K) (e : Fin n) : K :=
  (v (c.wire e) - v (c.third e)) / (v (c.target e) - v (c.third e))

/-- Signed product around the closed output walk. -/
def period (v : W → K) : K := ∏ e, c.gain v e

/-- Edge logarithmic derivative in angular motion `a` (not an analytic log). -/
def edgeLog (v a : W → K) (e : Fin n) : K :=
  (a (c.wire e) - a (c.third e)) / (v (c.wire e) - v (c.third e)) -
    (a (c.target e) - a (c.third e)) / (v (c.target e) - v (c.third e))

/-- One scalar per wire for this motion, not independent scalars per flag. -/
def HasWirePotential (v a : W → K) : Prop :=
  ∃ s : W → K, ∀ e, c.edgeLog v a e = s (c.target e) - s (c.wire e)

theorem gain_ne_zero {v : W → K} (hr : c.Regular v) (e : Fin n) : c.gain v e ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (hr e).1) (sub_ne_zero.mpr (hr e).2)

theorem period_ne_zero {v : W → K} (hr : c.Regular v) : c.period v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun e _ => c.gain_ne_zero hr e

theorem sum_edgeLog_eq_zero {v a : W → K} (hs : c.HasWirePotential v a) :
    ∑ e, c.edgeLog v a e = 0 := by
  obtain ⟨s, hs⟩ := hs
  simp_rw [hs, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (finRotate n) (s ∘ c.wire))

variable [Field k] [Algebra k K]

theorem derivation_gain_div_gain (D : Derivation k K K) {v : W → K} (hr : c.Regular v)
    (e : Fin n) : D (c.gain v e) / c.gain v e = c.edgeLog v (D ∘ v) e := by
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  simpa [Differential.logDeriv, gain, edgeLog, Function.comp_def] using!
    Differential.logDeriv_div _ _ (sub_ne_zero.mpr (hr e).1) (sub_ne_zero.mpr (hr e).2)

/-- The logarithmic derivative of the *actual period* is the sum of the edge
readings; no formal expression for a product derivative is assumed. -/
theorem derivation_period_div_period (D : Derivation k K K) {v : W → K} (hr : c.Regular v) :
    D (c.period v) / c.period v = ∑ e, c.edgeLog v (D ∘ v) e := by
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  calc
    _ = ∑ e, D (c.gain v e) / c.gain v e :=
      Differential.logDeriv_prod _ _ _ fun e _ => c.gain_ne_zero hr e
    _ = _ := Finset.sum_congr rfl fun e _ => c.derivation_gain_div_gain D hr e

/-- Every detecting derivation would give a nonzero period derivative,
whereas a wire potential makes the edge sum telescope. -/
theorem isAlgebraic_period_of_derivation_potential [CharZero k] {v : W → K} (hr : c.Regular v)
    (hs : ∀ D : Derivation k K K, c.HasWirePotential v (D ∘ v)) : IsAlgebraic k (c.period v) := by
  apply (isAlgebraic_iff_forall_derivation_eq_zero _).mpr
  intro D
  exact (div_eq_zero_iff.mp ((c.derivation_period_div_period D hr).trans
    (c.sum_edgeLog_eq_zero (hs D)))).resolve_right (c.period_ne_zero hr)

/-- A closed output walk may use just some of the speed slots on a parent
polynomial board. Test its potential on **parent-compatible** motions. -/
theorem isAlgebraic_period_of_compatible_potential [CharZero k] (F : ρ → MvPolynomial ι k)
    (x : ι → K) (hF : ∀ r, MvPolynomial.aeval x (F r) = 0) (slot : W → ι)
    (hr : c.Regular (x ∘ slot))
    (hs : ∀ w, Compatible F x w → c.HasWirePotential (x ∘ slot) (w ∘ slot)) :
    IsAlgebraic k (c.period (x ∘ slot)) :=
  c.isAlgebraic_period_of_derivation_potential hr fun D => hs _ (derivation_compatible D F x hF)

end ComparisonCycle

end E101.Critical
