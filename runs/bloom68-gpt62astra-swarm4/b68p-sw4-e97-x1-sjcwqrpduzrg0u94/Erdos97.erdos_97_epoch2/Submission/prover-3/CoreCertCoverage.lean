import Submission.CoreCertColumns

/-! # Verification of the sparse Jacobian columns -/

namespace E97Core.Cert
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

def ids (a : Row) := (column a).map Prod.fst

/-- Check that the column includes each possibly nonzero slot of edge `e`. -/
def covers (e : Row) : Bool := decide (
  e ∈ ids (ix (ei e)) ∧ (ei e = 0 ∨ e ∈ ids (iy (ei e))) ∧
  e ∈ ids (ix (ej e)) ∧ (ej e = 0 ∨ e ∈ ids (iy (ej e))))

/-- Check the values themselves, and uniqueness of row indices in each sparse column. -/
def validCol (a : Row) : Bool :=
  decide ((ids a).Nodup) && (column a).all (fun s => decide (s.2 = jI s.1 a))

theorem coverChecks (b : Fin 22) : block covers b = true := by
  fin_cases b <;> decide +kernel

theorem valueChecks (b : Fin 22) : block validCol b = true := by
  fin_cases b <;> decide +kernel

end E97Core.Cert
