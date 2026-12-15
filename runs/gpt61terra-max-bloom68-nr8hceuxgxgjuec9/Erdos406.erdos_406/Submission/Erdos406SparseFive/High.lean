import Submission.Erdos406SparsePrefixTree

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFiveCert
open Erdos406SparsePrefixTree Erdos406Normalized

theorem q29 : Q 28 % 3^29 = 28881270545965 := by
  rw [Q_mod_powMod]
  decide +kernel

theorem q19 : Q 18 % 3^19 = 235352482 := by
  rw [Q_mod_powMod]
  decide +kernel

theorem q7 : Q 6 % 3^7 = 664 := by
  rw [Q_mod_powMod]
  decide +kernel

theorem high0 : (tree 5 (highTest 28881270545965) 29).isEmpty = true := by
  decide +kernel

theorem high1 : (tree 4 (highTest (4*235352482)) 19).isEmpty = true := by
  decide +kernel

theorem high4 : (tree 3 (highTest (256*664)) 7).isEmpty = true := by
  decide +kernel

#print axioms high0
#print axioms high1
#print axioms high4
end Erdos406SparseFiveCert
