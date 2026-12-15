import Submission.Erdos406SparseSeven.LowB02
import Submission.Erdos406SparseSeven.LowB06
import Submission.Erdos406SparseSeven.LowB10
import Submission.Erdos406SparseSeven.LowB14
import Submission.Erdos406SparseSeven.LowB18
import Submission.Erdos406SparseSeven.LowB22
import Submission.Erdos406SparseSeven.LowB26

/-! Assemble the checked valuation ranges of cone B. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree

theorem lowB_checked (v : ℕ) (hlo : 2 ≤ v) (hhi : v ≤ 27) :
    (tree 6 (lowTest 1 v) 42).isEmpty = true := by
  by_cases h0 : v ≤ 5
  · have hall : (List.range 4).all (fun i => (tree 6 (lowTest 1 (i+2)) 42).isEmpty) = true := LowB02_checked
    have hh := List.all_eq_true.mp hall (v-2) (List.mem_range.mpr (by omega))
    have he : v-2+2 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h1 : v ≤ 9
  · have hall : (List.range 4).all (fun i => (tree 6 (lowTest 1 (i+6)) 42).isEmpty) = true := LowB06_checked
    have hh := List.all_eq_true.mp hall (v-6) (List.mem_range.mpr (by omega))
    have he : v-6+6 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h2 : v ≤ 13
  · have hall : (List.range 4).all (fun i => (tree 6 (lowTest 1 (i+10)) 42).isEmpty) = true := LowB10_checked
    have hh := List.all_eq_true.mp hall (v-10) (List.mem_range.mpr (by omega))
    have he : v-10+10 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h3 : v ≤ 17
  · have hall : (List.range 4).all (fun i => (tree 6 (lowTest 1 (i+14)) 42).isEmpty) = true := LowB14_checked
    have hh := List.all_eq_true.mp hall (v-14) (List.mem_range.mpr (by omega))
    have he : v-14+14 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h4 : v ≤ 21
  · have hall : (List.range 4).all (fun i => (tree 6 (lowTest 1 (i+18)) 42).isEmpty) = true := LowB18_checked
    have hh := List.all_eq_true.mp hall (v-18) (List.mem_range.mpr (by omega))
    have he : v-18+18 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h5 : v ≤ 25
  · have hall : (List.range 4).all (fun i => (tree 6 (lowTest 1 (i+22)) 42).isEmpty) = true := LowB22_checked
    have hh := List.all_eq_true.mp hall (v-22) (List.mem_range.mpr (by omega))
    have he : v-22+22 = v := by omega
    rw [he] at hh
    exact hh
  have hall : (List.range 2).all (fun i => (tree 6 (lowTest 1 (i+26)) 42).isEmpty) = true := LowB26_checked
  have hh := List.all_eq_true.mp hall (v-26) (List.mem_range.mpr (by omega))
  have he : v-26+26 = v := by omega
  rw [he] at hh
  exact hh
#print axioms lowB_checked
end Erdos406SparseSevenCert
