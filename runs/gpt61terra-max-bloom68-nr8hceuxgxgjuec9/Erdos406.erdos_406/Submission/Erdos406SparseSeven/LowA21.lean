import Submission.Erdos406SparsePrefixTree
/-! A finite range of the sparse-seven valuation-cone certificate. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree

def LowA21 : Bool := (List.range 4).all fun i =>
  (tree 7 (lowTest 0 (i+21)) 48).isEmpty

theorem LowA21_checked : LowA21 = true := by decide +kernel
#print axioms LowA21_checked
end Erdos406SparseSevenCert
