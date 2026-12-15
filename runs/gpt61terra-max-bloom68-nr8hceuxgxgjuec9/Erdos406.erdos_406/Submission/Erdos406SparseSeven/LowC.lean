import Submission.Erdos406SparseSeven.LowC02
import Submission.Erdos406SparseSeven.LowC06
import Submission.Erdos406SparseSeven.LowC10
import Submission.Erdos406SparseSeven.LowC14

/-! Assemble the checked valuation ranges of cone C. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree

theorem lowC_checked (v : ℕ) (hlo : 2 ≤ v) (hhi : v ≤ 17) :
    (tree 5 (lowTest 4 v) 30).isEmpty = true := by
  by_cases h0 : v ≤ 5
  · have hall : (List.range 4).all (fun i => (tree 5 (lowTest 4 (i+2)) 30).isEmpty) = true := LowC02_checked
    have hh := List.all_eq_true.mp hall (v-2) (List.mem_range.mpr (by omega))
    have he : v-2+2 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h1 : v ≤ 9
  · have hall : (List.range 4).all (fun i => (tree 5 (lowTest 4 (i+6)) 30).isEmpty) = true := LowC06_checked
    have hh := List.all_eq_true.mp hall (v-6) (List.mem_range.mpr (by omega))
    have he : v-6+6 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h2 : v ≤ 13
  · have hall : (List.range 4).all (fun i => (tree 5 (lowTest 4 (i+10)) 30).isEmpty) = true := LowC10_checked
    have hh := List.all_eq_true.mp hall (v-10) (List.mem_range.mpr (by omega))
    have he : v-10+10 = v := by omega
    rw [he] at hh
    exact hh
  have hall : (List.range 4).all (fun i => (tree 5 (lowTest 4 (i+14)) 30).isEmpty) = true := LowC14_checked
  have hh := List.all_eq_true.mp hall (v-14) (List.mem_range.mpr (by omega))
  have he : v-14+14 = v := by omega
  rw [he] at hh
  exact hh
#print axioms lowC_checked
end Erdos406SparseSevenCert
