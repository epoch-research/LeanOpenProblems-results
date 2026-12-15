import Submission.Apex.ShrubAssembly
import Submission.Apex.CriticalEstimate
import Submission.Apex.CleanMass
import Submission.Apex.LocalEstimate
import Submission.Apex.UpperTransfer

/-! The sharp extremal upper bound for the two-apex transform. -/

namespace Apex

set_option autoImplicit false

/-- Adding the two short apices after subdivision transfers the extremal
upper bound at increment `x` to the bound at increment `1/(k+2-x)`. -/
theorem balanceSharpTransfer : BalanceSharpTransfer := by
  intro V _ F χ k x hconnected _ hx₀ hx₁ hupper
  refine balanceUpper_enlarged_of_estimates F χ k x hx₀ hx₁ hupper ?_ ?_
  · intro K hK
    apply cleanMass_of_criticalEstimate (Nat.succ_pos k) hK
    apply criticalEstimate_of_badEmbedding hK
    intro j a hj hjk ha
    exact badEmbedding_of_shrubAssembly (shrubAssembly F χ k j hjk) hj hjk ha
  · intro B _
    exact localEstimate F χ k B hconnected

end Apex
