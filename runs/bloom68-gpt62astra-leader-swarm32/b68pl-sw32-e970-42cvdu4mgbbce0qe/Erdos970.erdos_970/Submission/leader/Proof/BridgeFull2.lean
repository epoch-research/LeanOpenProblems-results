import Submission.Proof.SpecFiscal2
import Submission.Proof.UnitAP17Z

/-! Character-window cancellation supplies the unit-indexed Möbius bound `Shelf2.Full`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Shelf2

/-- The `Ioc` in `Restrict30.ap` uses the same unit residue as `unit_windows`,
including at the endpoint `2 * x + 1`. -/
theorem full_of_charWindows (h : UnitAP17.CharWindows) : Full := by
  intro C A
  filter_upwards [UnitAP17.unit_windows h C A] with x hx q hq hbound
  exact hx q hbound hq

end Erdos970.Shelf2
