import Submission.Proof.NonDirect4
import Submission.Proof.HostSum31

/-! Nominal non-direct receipt for the signed retained sum. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Cell4

theorem verified : HostSum31.NonDirect := by
  intro al ah rad _hal hah hhi _hrad J
  filter_upwards [nondirect] with Y hand
  intro τ D pay s x hx hn
  exact hand pay hx hn (s.inputs pay hah.le hhi hx) s.data s.L le_rfl Set.Subset.rfl
    (s.right_fields.2.2 ▸ Set.Subset.rfl)

theorem bill_of_direct (hd : HostSum31.Direct) : Lite23.Bill :=
  HostSum31.bill_of_branches verified hd

end Erdos970.Cell4
