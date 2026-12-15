import Submission.Erdos406SparsePrefixTree
/-! A finite range of the sparse-seven valuation-cone certificate. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree

def LowB14 : Bool := (List.range 4).all fun i =>
  (tree 6 (lowTest 1 (i+14)) 42).isEmpty

theorem LowB14_checked : LowB14 = true := by decide +kernel
#print axioms LowB14_checked
end Erdos406SparseSevenCert
