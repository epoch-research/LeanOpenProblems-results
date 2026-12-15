import Submission.Erdos406SparseSeven.LowA01
import Submission.Erdos406SparseSeven.LowA05
import Submission.Erdos406SparseSeven.LowA09
import Submission.Erdos406SparseSeven.LowA13
import Submission.Erdos406SparseSeven.LowA17
import Submission.Erdos406SparseSeven.LowA21
import Submission.Erdos406SparseSeven.LowA25
import Submission.Erdos406SparseSeven.LowA29
import Submission.Erdos406SparseSeven.LowA33
import Submission.Erdos406SparseSeven.LowA37

/-! Assemble the checked valuation ranges of cone A. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Erdos406SparseSevenCert
open Erdos406SparsePrefixTree

theorem lowA_checked (v : ℕ) (hlo : 1 ≤ v) (hhi : v ≤ 40) :
    (tree 7 (lowTest 0 v) 48).isEmpty = true := by
  by_cases h0 : v ≤ 4
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+1)) 48).isEmpty) = true := LowA01_checked
    have hh := List.all_eq_true.mp hall (v-1) (List.mem_range.mpr (by omega))
    have he : v-1+1 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h1 : v ≤ 8
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+5)) 48).isEmpty) = true := LowA05_checked
    have hh := List.all_eq_true.mp hall (v-5) (List.mem_range.mpr (by omega))
    have he : v-5+5 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h2 : v ≤ 12
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+9)) 48).isEmpty) = true := LowA09_checked
    have hh := List.all_eq_true.mp hall (v-9) (List.mem_range.mpr (by omega))
    have he : v-9+9 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h3 : v ≤ 16
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+13)) 48).isEmpty) = true := LowA13_checked
    have hh := List.all_eq_true.mp hall (v-13) (List.mem_range.mpr (by omega))
    have he : v-13+13 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h4 : v ≤ 20
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+17)) 48).isEmpty) = true := LowA17_checked
    have hh := List.all_eq_true.mp hall (v-17) (List.mem_range.mpr (by omega))
    have he : v-17+17 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h5 : v ≤ 24
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+21)) 48).isEmpty) = true := LowA21_checked
    have hh := List.all_eq_true.mp hall (v-21) (List.mem_range.mpr (by omega))
    have he : v-21+21 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h6 : v ≤ 28
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+25)) 48).isEmpty) = true := LowA25_checked
    have hh := List.all_eq_true.mp hall (v-25) (List.mem_range.mpr (by omega))
    have he : v-25+25 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h7 : v ≤ 32
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+29)) 48).isEmpty) = true := LowA29_checked
    have hh := List.all_eq_true.mp hall (v-29) (List.mem_range.mpr (by omega))
    have he : v-29+29 = v := by omega
    rw [he] at hh
    exact hh
  by_cases h8 : v ≤ 36
  · have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+33)) 48).isEmpty) = true := LowA33_checked
    have hh := List.all_eq_true.mp hall (v-33) (List.mem_range.mpr (by omega))
    have he : v-33+33 = v := by omega
    rw [he] at hh
    exact hh
  have hall : (List.range 4).all (fun i => (tree 7 (lowTest 0 (i+37)) 48).isEmpty) = true := LowA37_checked
  have hh := List.all_eq_true.mp hall (v-37) (List.mem_range.mpr (by omega))
  have he : v-37+37 = v := by omega
  rw [he] at hh
  exact hh
#print axioms lowA_checked
end Erdos406SparseSevenCert
