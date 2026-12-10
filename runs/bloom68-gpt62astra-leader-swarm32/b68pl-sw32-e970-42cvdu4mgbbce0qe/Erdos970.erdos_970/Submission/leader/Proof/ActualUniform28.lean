import Submission.Proof.RhoUniform28
import Submission.Proof.RichSW30

/-! # An unconditional uniform AP estimate for the signed restricted Möbius family -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Ledger28

/-- Unconditional ledger input for the signed, restricted Möbius weight. -/
theorem actual_uniform :
    UniformAP (fun (S : Set ℕ) (m : ℤ) ↦
      ResMob2.muS S m.toNat * ((m.toNat : ℝ) / m.toNat.totient)) 0.25 :=
  rho_uniformAP RichSW30.full RichLink30.actualShelves

end Erdos970.Ledger28
