import Submission.Proof.BT23
import Submission.Proof.Critical25

/-! Adapt the signed-interval BT bound to the argument order of `Actual25.Critical`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


theorem Actual25.bt_verified : Actual25.Critical := by
  obtain ⟨c,hc,h⟩ := Erdos970.BT23.critical
  exact ⟨c,hc,fun z R H a h4 hRH hRz hL=>h z H R a h4 hRz hRH hL⟩

#print axioms Actual25.bt_verified
