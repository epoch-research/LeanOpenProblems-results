import Submission.C4Circle

/-! Calculus of unit-frame jets and the rational circle chart. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate
namespace E97

theorem calculus : JetRules where
  lim := C4.jet_lim
  mul := C4.jet_mul
  inv := C4.jet_inv
  residue := C4.jet_residue

theorem circle_calculus : CircRules where
  jets := C4.circ_jets
  shell := C4.circ_shell
  cont := C4.circ_cont

end E97
