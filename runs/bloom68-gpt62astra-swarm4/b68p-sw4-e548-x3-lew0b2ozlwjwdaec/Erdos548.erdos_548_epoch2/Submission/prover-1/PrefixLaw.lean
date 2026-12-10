import Submission.PrefixUnary

namespace Erdos548.Prefix

/-- Uniform-level prefix law on any finite type, including the empty type. -/
noncomputable def law (V : Type*) [Fintype V] [DecidableEq V] : Law V where
  P := avg
  mono := avg_mono
  ptrue := avg_true
  pfalse := avg_false
  product := avg_product
  erase := avg_erase
  ins := avg_ins

end Erdos548.Prefix
