import Submission.E101.Additive.PivotFactors

/-! Kernel replay of the 157-pivot factorization. Row-sized checks bound
peak reduction memory; the numerical values of `λ` are never enumerated. -/
namespace E101.Terminal.Pivot.Check
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem validAxis : Valid axis axisCert := by
  constructor
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel

end E101.Terminal.Pivot.Check
