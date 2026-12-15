import Submission.Erdos406SparsePrefixTree
import Submission.Erdos406SparseFive.High
/-! Kernel-checked stable 3-adic trees for the seven-budget calculation. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree Erdos406Normalized

theorem q42 : Q 41 % 3^42 = 80343278229508668043 := by
  rw [Q_mod_powMod]
  decide +kernel

theorem highA : (tree 7 (highTest 80343278229508668043) 42).isEmpty = true := by
  decide +kernel

theorem highB : (tree 6 (highTest (4*28881270545965)) 29).isEmpty = true := by
  decide +kernel

theorem highC : (tree 5 (highTest (256*235352482)) 19).isEmpty = true := by
  decide +kernel

#print axioms q42
#print axioms highA
#print axioms highB
#print axioms highC
end Erdos406SparseSevenCert
