import Submission.Erdos406SparsePrefixTree
/-! A finite range of the sparse-seven valuation-cone certificate. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree

def LowB10 : Bool := (List.range 4).all fun i =>
  (tree 6 (lowTest 1 (i+10)) 42).isEmpty

theorem LowB10_checked : LowB10 = true := by decide +kernel
#print axioms LowB10_checked
end Erdos406SparseSevenCert
