import Submission.Tight7
import Submission.Mixed29.Upper
import Submission.Tight7Energy

/-! The uniform tight-dyad estimate for the mixed-hyperplane argument. -/
namespace Erdos101.Mixed29

set_option linter.defProp false in
/-- Expose the hypotheses of an honest drawing and weaken the strict counting bound.
The two values of `CompGeo.slot true` are exactly the comparison slots `2` and `3`. -/
def tightUpper_of_tightSparse (h : Tight7.TightSparse.{0,0}) : Mixed29.TightUpper := by
  intro d hd
  obtain ⟨τ, hτ, N, hN⟩ := h d hd
  refine ⟨τ, hτ, N, ?_⟩
  intro E V _ S p a l hn hp hl hinc hinj ρ B hB ht
  apply le_of_lt (hN S p a l hn ⟨hp, hl, hinc, hinj⟩ ρ B hB ?_)
  intro e he j
  cases j with
  | false => exact (ht e he).1
  | true  => exact (ht e he).2

/-- The tight alternative of `Mixed29.sparse` is unconditional. -/
theorem tightUpper : TightUpper := tightUpper_of_tightSparse Tight7.sparse_of_energy

universe k g is

/-- Specialize the valued sparsity theorem to the proved tight estimate.
Only the independent balanced-triple endpoint remains to be supplied. -/
abbrev sparse_of_energy := sparse.{k,g,is} tightUpper

end Erdos101.Mixed29

#print axioms Erdos101.Mixed29.tightUpper_of_tightSparse
#print axioms Erdos101.Mixed29.tightUpper
#print axioms Erdos101.Mixed29.sparse_of_energy
