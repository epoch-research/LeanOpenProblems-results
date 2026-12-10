import Submission.Proof.BridgeFull2
import Submission.Proof.RealNat11

/-! Adapter from the natural-basepoint bound to the fiscal bound, without any mode hypotheses. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Shelf2
open scoped ArithmeticFunction.Moebius

/-- The two character bounds differ only in the positive-modulus binder and the cast of `μ`. -/
theorem charWindows_of_naturalCharacters
    (h : RealNat11.NaturalCharacters (fun n ↦ (μ n : ℝ))) : UnitAP17.CharWindows := by
  intro C A
  filter_upwards [h C A] with x hx q hq hbound χ y hxy hy
  let : NeZero q := ⟨hq.ne'⟩
  simpa only [Complex.ofReal_intCast] using hx q hbound χ y hxy hy

/-- `NaturalCharacters` for the actual Möbius coefficients implies `Full`. -/
theorem full_of_naturalCharacters
    (h : RealNat11.NaturalCharacters (fun n ↦ (μ n : ℝ))) : Full :=
  full_of_charWindows (charWindows_of_naturalCharacters h)

end Erdos970.Shelf2
