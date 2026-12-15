import Submission.Erdos406SparsePrefixTree
/-! A finite range of the sparse-seven valuation-cone certificate. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree

def LowC14 : Bool := (List.range 4).all fun i =>
  (tree 5 (lowTest 4 (i+14)) 30).isEmpty

theorem LowC14_checked : LowC14 = true := by decide +kernel
#print axioms LowC14_checked
end Erdos406SparseSevenCert
