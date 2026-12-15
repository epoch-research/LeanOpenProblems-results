import Submission.Ostmann97.Seg97Combined
import Submission.Ostmann97.Named97

/-! The untrusted LRAT input is definitionally equal to the assembled,
independently checked subformula chunks of the Lean-defined 97 grid. -/
open Sat
namespace Ostmann97
set_option maxRecDepth 300000
set_option maxHeartbeats 0

theorem parsedCNF_eq : OstmannFinite97Core.unsat.cnf = Ostmann97Seg.combined := by
  rfl

theorem finiteCNF_unsat : Sat.Fmla.proof finiteCNF [] := by
  intro v hv
  apply OstmannFinite97Core.unsat v
  rw [parsedCNF_eq]
  exact Ostmann97Seg.combined_valid v hv

#print axioms parsedCNF_eq
#print axioms finiteCNF_unsat
end Ostmann97
