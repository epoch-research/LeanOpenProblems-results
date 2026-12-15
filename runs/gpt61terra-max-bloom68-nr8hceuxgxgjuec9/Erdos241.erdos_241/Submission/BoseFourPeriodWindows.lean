import Submission.BoseWindowCertificate

/-!
# Four periods of the elementary Chebyshev weight

The following simultaneous inequalities include all the weight-one and
weight-zero windows up to 120. They are finite pointwise statements, with no
prime distribution hypothesis.
-/

open Filter Finset Real Topology Asymptotics
open ArithmeticFunction hiding log
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev PsiRefinements BoseCoupledBounds BoseSharperChebyshev
open BoseWindowCertificate

namespace BoseFourPeriodWindows

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

lemma E_cell_1_6 (y : ℝ) (hlo : 1 ≤ y) (hhi : y < 6) : E ν y = 1 := by
  have hl : 1 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 6 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 1 ∨ ⌊y⌋₊ = 2 ∨ ⌊y⌋₊ = 3 ∨ ⌊y⌋₊ = 4 ∨ ⌊y⌋₊ = 5 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_6_7 (y : ℝ) (hlo : 6 ≤ y) (hhi : y < 7) : E ν y = 0 := by
  have hl : 6 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 7 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 6 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_7_10 (y : ℝ) (hlo : 7 ≤ y) (hhi : y < 10) : E ν y = 1 := by
  have hl : 7 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 10 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 7 ∨ ⌊y⌋₊ = 8 ∨ ⌊y⌋₊ = 9 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_10_11 (y : ℝ) (hlo : 10 ≤ y) (hhi : y < 11) : E ν y = 0 := by
  have hl : 10 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 11 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 10 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_11_12 (y : ℝ) (hlo : 11 ≤ y) (hhi : y < 12) : E ν y = 1 := by
  have hl : 11 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 12 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 11 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_12_13 (y : ℝ) (hlo : 12 ≤ y) (hhi : y < 13) : E ν y = 0 := by
  have hl : 12 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 13 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 12 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_13_15 (y : ℝ) (hlo : 13 ≤ y) (hhi : y < 15) : E ν y = 1 := by
  have hl : 13 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 15 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 13 ∨ ⌊y⌋₊ = 14 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_15_17 (y : ℝ) (hlo : 15 ≤ y) (hhi : y < 17) : E ν y = 0 := by
  have hl : 15 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 17 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 15 ∨ ⌊y⌋₊ = 16 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_17_18 (y : ℝ) (hlo : 17 ≤ y) (hhi : y < 18) : E ν y = 1 := by
  have hl : 17 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 18 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 17 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_18_19 (y : ℝ) (hlo : 18 ≤ y) (hhi : y < 19) : E ν y = 0 := by
  have hl : 18 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 19 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 18 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_19_20 (y : ℝ) (hlo : 19 ≤ y) (hhi : y < 20) : E ν y = 1 := by
  have hl : 19 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 20 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 19 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_20_23 (y : ℝ) (hlo : 20 ≤ y) (hhi : y < 23) : E ν y = 0 := by
  have hl : 20 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 23 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 20 ∨ ⌊y⌋₊ = 21 ∨ ⌊y⌋₊ = 22 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_23_24 (y : ℝ) (hlo : 23 ≤ y) (hhi : y < 24) : E ν y = 1 := by
  have hl : 23 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 24 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 23 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_24_29 (y : ℝ) (hlo : 24 ≤ y) (hhi : y < 29) : E ν y = 0 := by
  have hl : 24 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 29 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 24 ∨ ⌊y⌋₊ = 25 ∨ ⌊y⌋₊ = 26 ∨ ⌊y⌋₊ = 27 ∨ ⌊y⌋₊ = 28 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_29_30 (y : ℝ) (hlo : 29 ≤ y) (hhi : y < 30) : E ν y = 1 := by
  have hl : 29 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 30 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 29 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_30_31 (y : ℝ) (hlo : 30 ≤ y) (hhi : y < 31) : E ν y = 0 := by
  have hl : 30 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 31 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 30 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_31_36 (y : ℝ) (hlo : 31 ≤ y) (hhi : y < 36) : E ν y = 1 := by
  have hl : 31 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 36 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 31 ∨ ⌊y⌋₊ = 32 ∨ ⌊y⌋₊ = 33 ∨ ⌊y⌋₊ = 34 ∨ ⌊y⌋₊ = 35 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_36_37 (y : ℝ) (hlo : 36 ≤ y) (hhi : y < 37) : E ν y = 0 := by
  have hl : 36 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 37 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 36 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_37_40 (y : ℝ) (hlo : 37 ≤ y) (hhi : y < 40) : E ν y = 1 := by
  have hl : 37 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 40 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 37 ∨ ⌊y⌋₊ = 38 ∨ ⌊y⌋₊ = 39 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_40_41 (y : ℝ) (hlo : 40 ≤ y) (hhi : y < 41) : E ν y = 0 := by
  have hl : 40 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 41 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 40 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_41_42 (y : ℝ) (hlo : 41 ≤ y) (hhi : y < 42) : E ν y = 1 := by
  have hl : 41 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 42 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 41 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_42_43 (y : ℝ) (hlo : 42 ≤ y) (hhi : y < 43) : E ν y = 0 := by
  have hl : 42 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 43 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 42 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_43_45 (y : ℝ) (hlo : 43 ≤ y) (hhi : y < 45) : E ν y = 1 := by
  have hl : 43 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 45 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 43 ∨ ⌊y⌋₊ = 44 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_45_47 (y : ℝ) (hlo : 45 ≤ y) (hhi : y < 47) : E ν y = 0 := by
  have hl : 45 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 47 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 45 ∨ ⌊y⌋₊ = 46 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_47_48 (y : ℝ) (hlo : 47 ≤ y) (hhi : y < 48) : E ν y = 1 := by
  have hl : 47 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 48 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 47 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_48_49 (y : ℝ) (hlo : 48 ≤ y) (hhi : y < 49) : E ν y = 0 := by
  have hl : 48 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 49 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 48 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_49_50 (y : ℝ) (hlo : 49 ≤ y) (hhi : y < 50) : E ν y = 1 := by
  have hl : 49 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 50 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 49 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_50_53 (y : ℝ) (hlo : 50 ≤ y) (hhi : y < 53) : E ν y = 0 := by
  have hl : 50 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 53 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 50 ∨ ⌊y⌋₊ = 51 ∨ ⌊y⌋₊ = 52 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_53_54 (y : ℝ) (hlo : 53 ≤ y) (hhi : y < 54) : E ν y = 1 := by
  have hl : 53 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 54 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 53 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_54_59 (y : ℝ) (hlo : 54 ≤ y) (hhi : y < 59) : E ν y = 0 := by
  have hl : 54 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 59 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 54 ∨ ⌊y⌋₊ = 55 ∨ ⌊y⌋₊ = 56 ∨ ⌊y⌋₊ = 57 ∨ ⌊y⌋₊ = 58 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_59_60 (y : ℝ) (hlo : 59 ≤ y) (hhi : y < 60) : E ν y = 1 := by
  have hl : 59 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 60 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 59 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_60_61 (y : ℝ) (hlo : 60 ≤ y) (hhi : y < 61) : E ν y = 0 := by
  have hl : 60 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 61 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 60 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_61_66 (y : ℝ) (hlo : 61 ≤ y) (hhi : y < 66) : E ν y = 1 := by
  have hl : 61 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 66 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 61 ∨ ⌊y⌋₊ = 62 ∨ ⌊y⌋₊ = 63 ∨ ⌊y⌋₊ = 64 ∨ ⌊y⌋₊ = 65 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_66_67 (y : ℝ) (hlo : 66 ≤ y) (hhi : y < 67) : E ν y = 0 := by
  have hl : 66 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 67 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 66 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_67_70 (y : ℝ) (hlo : 67 ≤ y) (hhi : y < 70) : E ν y = 1 := by
  have hl : 67 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 70 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 67 ∨ ⌊y⌋₊ = 68 ∨ ⌊y⌋₊ = 69 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_70_71 (y : ℝ) (hlo : 70 ≤ y) (hhi : y < 71) : E ν y = 0 := by
  have hl : 70 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 71 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 70 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_71_72 (y : ℝ) (hlo : 71 ≤ y) (hhi : y < 72) : E ν y = 1 := by
  have hl : 71 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 72 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 71 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_72_73 (y : ℝ) (hlo : 72 ≤ y) (hhi : y < 73) : E ν y = 0 := by
  have hl : 72 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 73 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 72 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_73_75 (y : ℝ) (hlo : 73 ≤ y) (hhi : y < 75) : E ν y = 1 := by
  have hl : 73 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 75 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 73 ∨ ⌊y⌋₊ = 74 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_75_77 (y : ℝ) (hlo : 75 ≤ y) (hhi : y < 77) : E ν y = 0 := by
  have hl : 75 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 77 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 75 ∨ ⌊y⌋₊ = 76 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_77_78 (y : ℝ) (hlo : 77 ≤ y) (hhi : y < 78) : E ν y = 1 := by
  have hl : 77 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 78 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 77 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_78_79 (y : ℝ) (hlo : 78 ≤ y) (hhi : y < 79) : E ν y = 0 := by
  have hl : 78 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 79 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 78 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_79_80 (y : ℝ) (hlo : 79 ≤ y) (hhi : y < 80) : E ν y = 1 := by
  have hl : 79 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 80 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 79 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_80_83 (y : ℝ) (hlo : 80 ≤ y) (hhi : y < 83) : E ν y = 0 := by
  have hl : 80 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 83 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 80 ∨ ⌊y⌋₊ = 81 ∨ ⌊y⌋₊ = 82 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_83_84 (y : ℝ) (hlo : 83 ≤ y) (hhi : y < 84) : E ν y = 1 := by
  have hl : 83 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 84 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 83 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_84_89 (y : ℝ) (hlo : 84 ≤ y) (hhi : y < 89) : E ν y = 0 := by
  have hl : 84 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 89 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 84 ∨ ⌊y⌋₊ = 85 ∨ ⌊y⌋₊ = 86 ∨ ⌊y⌋₊ = 87 ∨ ⌊y⌋₊ = 88 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_89_90 (y : ℝ) (hlo : 89 ≤ y) (hhi : y < 90) : E ν y = 1 := by
  have hl : 89 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 90 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 89 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_90_91 (y : ℝ) (hlo : 90 ≤ y) (hhi : y < 91) : E ν y = 0 := by
  have hl : 90 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 91 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 90 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_91_96 (y : ℝ) (hlo : 91 ≤ y) (hhi : y < 96) : E ν y = 1 := by
  have hl : 91 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 96 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 91 ∨ ⌊y⌋₊ = 92 ∨ ⌊y⌋₊ = 93 ∨ ⌊y⌋₊ = 94 ∨ ⌊y⌋₊ = 95 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_96_97 (y : ℝ) (hlo : 96 ≤ y) (hhi : y < 97) : E ν y = 0 := by
  have hl : 96 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 97 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 96 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_97_100 (y : ℝ) (hlo : 97 ≤ y) (hhi : y < 100) : E ν y = 1 := by
  have hl : 97 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 100 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 97 ∨ ⌊y⌋₊ = 98 ∨ ⌊y⌋₊ = 99 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_100_101 (y : ℝ) (hlo : 100 ≤ y) (hhi : y < 101) : E ν y = 0 := by
  have hl : 100 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 101 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 100 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_101_102 (y : ℝ) (hlo : 101 ≤ y) (hhi : y < 102) : E ν y = 1 := by
  have hl : 101 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 102 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 101 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_102_103 (y : ℝ) (hlo : 102 ≤ y) (hhi : y < 103) : E ν y = 0 := by
  have hl : 102 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 103 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 102 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_103_105 (y : ℝ) (hlo : 103 ≤ y) (hhi : y < 105) : E ν y = 1 := by
  have hl : 103 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 105 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 103 ∨ ⌊y⌋₊ = 104 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_105_107 (y : ℝ) (hlo : 105 ≤ y) (hhi : y < 107) : E ν y = 0 := by
  have hl : 105 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 107 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 105 ∨ ⌊y⌋₊ = 106 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_107_108 (y : ℝ) (hlo : 107 ≤ y) (hhi : y < 108) : E ν y = 1 := by
  have hl : 107 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 108 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 107 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_108_109 (y : ℝ) (hlo : 108 ≤ y) (hhi : y < 109) : E ν y = 0 := by
  have hl : 108 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 109 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 108 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_109_110 (y : ℝ) (hlo : 109 ≤ y) (hhi : y < 110) : E ν y = 1 := by
  have hl : 109 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 110 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 109 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_110_113 (y : ℝ) (hlo : 110 ≤ y) (hhi : y < 113) : E ν y = 0 := by
  have hl : 110 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 113 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 110 ∨ ⌊y⌋₊ = 111 ∨ ⌊y⌋₊ = 112 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_113_114 (y : ℝ) (hlo : 113 ≤ y) (hhi : y < 114) : E ν y = 1 := by
  have hl : 113 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 114 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 113 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_cell_114_119 (y : ℝ) (hlo : 114 ≤ y) (hhi : y < 119) : E ν y = 0 := by
  have hl : 114 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 119 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 114 ∨ ⌊y⌋₊ = 115 ∨ ⌊y⌋₊ = 116 ∨ ⌊y⌋₊ = 117 ∨ ⌊y⌋₊ = 118 := by omega
  rcases h with h | h | h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_cell_119_120 (y : ℝ) (hlo : 119 ≤ y) (hhi : y < 120) : E ν y = 1 := by
  have hl : 119 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 120 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 119 := by omega
  norm_num [E_nu_of_floor, h]

/-- Disjoint weight-one windows, valid at every positive scale. -/
theorem psi_four_period_one_windows (x : ℝ) (hx : 0 < x) :
    ((((((((((((((((((((((((((((((((ψ x - ψ (x / 6)) + (ψ (x / 7) - ψ (x / 10))) + (ψ (x / 11) - ψ (x / 12))) + (ψ (x / 13) - ψ (x / 15))) + (ψ (x / 17) - ψ (x / 18))) + (ψ (x / 19) - ψ (x / 20))) + (ψ (x / 23) - ψ (x / 24))) + (ψ (x / 29) - ψ (x / 30))) + (ψ (x / 31) - ψ (x / 36))) + (ψ (x / 37) - ψ (x / 40))) + (ψ (x / 41) - ψ (x / 42))) + (ψ (x / 43) - ψ (x / 45))) + (ψ (x / 47) - ψ (x / 48))) + (ψ (x / 49) - ψ (x / 50))) + (ψ (x / 53) - ψ (x / 54))) + (ψ (x / 59) - ψ (x / 60))) + (ψ (x / 61) - ψ (x / 66))) + (ψ (x / 67) - ψ (x / 70))) + (ψ (x / 71) - ψ (x / 72))) + (ψ (x / 73) - ψ (x / 75))) + (ψ (x / 77) - ψ (x / 78))) + (ψ (x / 79) - ψ (x / 80))) + (ψ (x / 83) - ψ (x / 84))) + (ψ (x / 89) - ψ (x / 90))) + (ψ (x / 91) - ψ (x / 96))) + (ψ (x / 97) - ψ (x / 100))) + (ψ (x / 101) - ψ (x / 102))) + (ψ (x / 103) - ψ (x / 105))) + (ψ (x / 107) - ψ (x / 108))) + (ψ (x / 109) - ψ (x / 110))) + (ψ (x / 113) - ψ (x / 114))) + (ψ (x / 119) - ψ (x / 120))) ≤ U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let W0 : Finset ℕ := Ioc ⌊x / 6⌋₊ ⌊x⌋₊
  let W1 : Finset ℕ := Ioc ⌊x / 10⌋₊ ⌊x / 7⌋₊
  let W2 : Finset ℕ := Ioc ⌊x / 12⌋₊ ⌊x / 11⌋₊
  let W3 : Finset ℕ := Ioc ⌊x / 15⌋₊ ⌊x / 13⌋₊
  let W4 : Finset ℕ := Ioc ⌊x / 18⌋₊ ⌊x / 17⌋₊
  let W5 : Finset ℕ := Ioc ⌊x / 20⌋₊ ⌊x / 19⌋₊
  let W6 : Finset ℕ := Ioc ⌊x / 24⌋₊ ⌊x / 23⌋₊
  let W7 : Finset ℕ := Ioc ⌊x / 30⌋₊ ⌊x / 29⌋₊
  let W8 : Finset ℕ := Ioc ⌊x / 36⌋₊ ⌊x / 31⌋₊
  let W9 : Finset ℕ := Ioc ⌊x / 40⌋₊ ⌊x / 37⌋₊
  let W10 : Finset ℕ := Ioc ⌊x / 42⌋₊ ⌊x / 41⌋₊
  let W11 : Finset ℕ := Ioc ⌊x / 45⌋₊ ⌊x / 43⌋₊
  let W12 : Finset ℕ := Ioc ⌊x / 48⌋₊ ⌊x / 47⌋₊
  let W13 : Finset ℕ := Ioc ⌊x / 50⌋₊ ⌊x / 49⌋₊
  let W14 : Finset ℕ := Ioc ⌊x / 54⌋₊ ⌊x / 53⌋₊
  let W15 : Finset ℕ := Ioc ⌊x / 60⌋₊ ⌊x / 59⌋₊
  let W16 : Finset ℕ := Ioc ⌊x / 66⌋₊ ⌊x / 61⌋₊
  let W17 : Finset ℕ := Ioc ⌊x / 70⌋₊ ⌊x / 67⌋₊
  let W18 : Finset ℕ := Ioc ⌊x / 72⌋₊ ⌊x / 71⌋₊
  let W19 : Finset ℕ := Ioc ⌊x / 75⌋₊ ⌊x / 73⌋₊
  let W20 : Finset ℕ := Ioc ⌊x / 78⌋₊ ⌊x / 77⌋₊
  let W21 : Finset ℕ := Ioc ⌊x / 80⌋₊ ⌊x / 79⌋₊
  let W22 : Finset ℕ := Ioc ⌊x / 84⌋₊ ⌊x / 83⌋₊
  let W23 : Finset ℕ := Ioc ⌊x / 90⌋₊ ⌊x / 89⌋₊
  let W24 : Finset ℕ := Ioc ⌊x / 96⌋₊ ⌊x / 91⌋₊
  let W25 : Finset ℕ := Ioc ⌊x / 100⌋₊ ⌊x / 97⌋₊
  let W26 : Finset ℕ := Ioc ⌊x / 102⌋₊ ⌊x / 101⌋₊
  let W27 : Finset ℕ := Ioc ⌊x / 105⌋₊ ⌊x / 103⌋₊
  let W28 : Finset ℕ := Ioc ⌊x / 108⌋₊ ⌊x / 107⌋₊
  let W29 : Finset ℕ := Ioc ⌊x / 110⌋₊ ⌊x / 109⌋₊
  let W30 : Finset ℕ := Ioc ⌊x / 114⌋₊ ⌊x / 113⌋₊
  let W31 : Finset ℕ := Ioc ⌊x / 120⌋₊ ⌊x / 119⌋₊
  have hf1_6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hf6_7 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
  have hf7_10 : ⌊x / 10⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
  have hf10_11 : ⌊x / 11⌋₊ ≤ ⌊x / 10⌋₊ := Nat.floor_mono (by linarith)
  have hf11_12 : ⌊x / 12⌋₊ ≤ ⌊x / 11⌋₊ := Nat.floor_mono (by linarith)
  have hf12_13 : ⌊x / 13⌋₊ ≤ ⌊x / 12⌋₊ := Nat.floor_mono (by linarith)
  have hf13_15 : ⌊x / 15⌋₊ ≤ ⌊x / 13⌋₊ := Nat.floor_mono (by linarith)
  have hf15_17 : ⌊x / 17⌋₊ ≤ ⌊x / 15⌋₊ := Nat.floor_mono (by linarith)
  have hf17_18 : ⌊x / 18⌋₊ ≤ ⌊x / 17⌋₊ := Nat.floor_mono (by linarith)
  have hf18_19 : ⌊x / 19⌋₊ ≤ ⌊x / 18⌋₊ := Nat.floor_mono (by linarith)
  have hf19_20 : ⌊x / 20⌋₊ ≤ ⌊x / 19⌋₊ := Nat.floor_mono (by linarith)
  have hf20_23 : ⌊x / 23⌋₊ ≤ ⌊x / 20⌋₊ := Nat.floor_mono (by linarith)
  have hf23_24 : ⌊x / 24⌋₊ ≤ ⌊x / 23⌋₊ := Nat.floor_mono (by linarith)
  have hf24_29 : ⌊x / 29⌋₊ ≤ ⌊x / 24⌋₊ := Nat.floor_mono (by linarith)
  have hf29_30 : ⌊x / 30⌋₊ ≤ ⌊x / 29⌋₊ := Nat.floor_mono (by linarith)
  have hf30_31 : ⌊x / 31⌋₊ ≤ ⌊x / 30⌋₊ := Nat.floor_mono (by linarith)
  have hf31_36 : ⌊x / 36⌋₊ ≤ ⌊x / 31⌋₊ := Nat.floor_mono (by linarith)
  have hf36_37 : ⌊x / 37⌋₊ ≤ ⌊x / 36⌋₊ := Nat.floor_mono (by linarith)
  have hf37_40 : ⌊x / 40⌋₊ ≤ ⌊x / 37⌋₊ := Nat.floor_mono (by linarith)
  have hf40_41 : ⌊x / 41⌋₊ ≤ ⌊x / 40⌋₊ := Nat.floor_mono (by linarith)
  have hf41_42 : ⌊x / 42⌋₊ ≤ ⌊x / 41⌋₊ := Nat.floor_mono (by linarith)
  have hf42_43 : ⌊x / 43⌋₊ ≤ ⌊x / 42⌋₊ := Nat.floor_mono (by linarith)
  have hf43_45 : ⌊x / 45⌋₊ ≤ ⌊x / 43⌋₊ := Nat.floor_mono (by linarith)
  have hf45_47 : ⌊x / 47⌋₊ ≤ ⌊x / 45⌋₊ := Nat.floor_mono (by linarith)
  have hf47_48 : ⌊x / 48⌋₊ ≤ ⌊x / 47⌋₊ := Nat.floor_mono (by linarith)
  have hf48_49 : ⌊x / 49⌋₊ ≤ ⌊x / 48⌋₊ := Nat.floor_mono (by linarith)
  have hf49_50 : ⌊x / 50⌋₊ ≤ ⌊x / 49⌋₊ := Nat.floor_mono (by linarith)
  have hf50_53 : ⌊x / 53⌋₊ ≤ ⌊x / 50⌋₊ := Nat.floor_mono (by linarith)
  have hf53_54 : ⌊x / 54⌋₊ ≤ ⌊x / 53⌋₊ := Nat.floor_mono (by linarith)
  have hf54_59 : ⌊x / 59⌋₊ ≤ ⌊x / 54⌋₊ := Nat.floor_mono (by linarith)
  have hf59_60 : ⌊x / 60⌋₊ ≤ ⌊x / 59⌋₊ := Nat.floor_mono (by linarith)
  have hf60_61 : ⌊x / 61⌋₊ ≤ ⌊x / 60⌋₊ := Nat.floor_mono (by linarith)
  have hf61_66 : ⌊x / 66⌋₊ ≤ ⌊x / 61⌋₊ := Nat.floor_mono (by linarith)
  have hf66_67 : ⌊x / 67⌋₊ ≤ ⌊x / 66⌋₊ := Nat.floor_mono (by linarith)
  have hf67_70 : ⌊x / 70⌋₊ ≤ ⌊x / 67⌋₊ := Nat.floor_mono (by linarith)
  have hf70_71 : ⌊x / 71⌋₊ ≤ ⌊x / 70⌋₊ := Nat.floor_mono (by linarith)
  have hf71_72 : ⌊x / 72⌋₊ ≤ ⌊x / 71⌋₊ := Nat.floor_mono (by linarith)
  have hf72_73 : ⌊x / 73⌋₊ ≤ ⌊x / 72⌋₊ := Nat.floor_mono (by linarith)
  have hf73_75 : ⌊x / 75⌋₊ ≤ ⌊x / 73⌋₊ := Nat.floor_mono (by linarith)
  have hf75_77 : ⌊x / 77⌋₊ ≤ ⌊x / 75⌋₊ := Nat.floor_mono (by linarith)
  have hf77_78 : ⌊x / 78⌋₊ ≤ ⌊x / 77⌋₊ := Nat.floor_mono (by linarith)
  have hf78_79 : ⌊x / 79⌋₊ ≤ ⌊x / 78⌋₊ := Nat.floor_mono (by linarith)
  have hf79_80 : ⌊x / 80⌋₊ ≤ ⌊x / 79⌋₊ := Nat.floor_mono (by linarith)
  have hf80_83 : ⌊x / 83⌋₊ ≤ ⌊x / 80⌋₊ := Nat.floor_mono (by linarith)
  have hf83_84 : ⌊x / 84⌋₊ ≤ ⌊x / 83⌋₊ := Nat.floor_mono (by linarith)
  have hf84_89 : ⌊x / 89⌋₊ ≤ ⌊x / 84⌋₊ := Nat.floor_mono (by linarith)
  have hf89_90 : ⌊x / 90⌋₊ ≤ ⌊x / 89⌋₊ := Nat.floor_mono (by linarith)
  have hf90_91 : ⌊x / 91⌋₊ ≤ ⌊x / 90⌋₊ := Nat.floor_mono (by linarith)
  have hf91_96 : ⌊x / 96⌋₊ ≤ ⌊x / 91⌋₊ := Nat.floor_mono (by linarith)
  have hf96_97 : ⌊x / 97⌋₊ ≤ ⌊x / 96⌋₊ := Nat.floor_mono (by linarith)
  have hf97_100 : ⌊x / 100⌋₊ ≤ ⌊x / 97⌋₊ := Nat.floor_mono (by linarith)
  have hf100_101 : ⌊x / 101⌋₊ ≤ ⌊x / 100⌋₊ := Nat.floor_mono (by linarith)
  have hf101_102 : ⌊x / 102⌋₊ ≤ ⌊x / 101⌋₊ := Nat.floor_mono (by linarith)
  have hf102_103 : ⌊x / 103⌋₊ ≤ ⌊x / 102⌋₊ := Nat.floor_mono (by linarith)
  have hf103_105 : ⌊x / 105⌋₊ ≤ ⌊x / 103⌋₊ := Nat.floor_mono (by linarith)
  have hf105_107 : ⌊x / 107⌋₊ ≤ ⌊x / 105⌋₊ := Nat.floor_mono (by linarith)
  have hf107_108 : ⌊x / 108⌋₊ ≤ ⌊x / 107⌋₊ := Nat.floor_mono (by linarith)
  have hf108_109 : ⌊x / 109⌋₊ ≤ ⌊x / 108⌋₊ := Nat.floor_mono (by linarith)
  have hf109_110 : ⌊x / 110⌋₊ ≤ ⌊x / 109⌋₊ := Nat.floor_mono (by linarith)
  have hf110_113 : ⌊x / 113⌋₊ ≤ ⌊x / 110⌋₊ := Nat.floor_mono (by linarith)
  have hf113_114 : ⌊x / 114⌋₊ ≤ ⌊x / 113⌋₊ := Nat.floor_mono (by linarith)
  have hf114_119 : ⌊x / 119⌋₊ ≤ ⌊x / 114⌋₊ := Nat.floor_mono (by linarith)
  have hf119_120 : ⌊x / 120⌋₊ ≤ ⌊x / 119⌋₊ := Nat.floor_mono (by linarith)
  have hdisj1 : Disjoint W0 W1 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    omega
  have hdisj2 : Disjoint (W0 ∪ W1) W2 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (h | h) <;> omega
  have hdisj3 : Disjoint ((W0 ∪ W1) ∪ W2) W3 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((h | h) | h) <;> omega
  have hdisj4 : Disjoint (((W0 ∪ W1) ∪ W2) ∪ W3) W4 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((h | h) | h) | h) <;> omega
  have hdisj5 : Disjoint ((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) W5 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((h | h) | h) | h) | h) <;> omega
  have hdisj6 : Disjoint (((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) W6 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((h | h) | h) | h) | h) | h) <;> omega
  have hdisj7 : Disjoint ((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) W7 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj8 : Disjoint (((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) W8 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj9 : Disjoint ((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) W9 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj10 : Disjoint (((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) W10 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj11 : Disjoint ((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) W11 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj12 : Disjoint (((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) W12 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj13 : Disjoint ((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) W13 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj14 : Disjoint (((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) W14 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj15 : Disjoint ((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) W15 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj16 : Disjoint (((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) W16 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj17 : Disjoint ((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) W17 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj18 : Disjoint (((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) W18 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj19 : Disjoint ((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) W19 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj20 : Disjoint (((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) W20 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj21 : Disjoint ((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) W21 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj22 : Disjoint (((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) W22 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj23 : Disjoint ((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) W23 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj24 : Disjoint (((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) W24 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj25 : Disjoint ((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) W25 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj26 : Disjoint (((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) W26 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj27 : Disjoint ((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) W27 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj28 : Disjoint (((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) W28 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj29 : Disjoint ((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) W29 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj30 : Disjoint (((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) W30 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj31 : Disjoint ((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30) W31 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hsub : (((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30) ∪ W31) ⊆ S := by
    intro n hn
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, S, mem_Ioc] at hn ⊢
    rcases hn with (((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hE (n : ℕ) (hn : n ∈ (((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30) ∪ W31)) : E ν (x / n) = 1 := by
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, W31, mem_Ioc] at hn
    rcases hn with (((((((((((((((((((((((((((((((hn | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn)
    · have h := scaled_mem hx (a := (1 : ℝ)) (b := (6 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_1_6 _ h.1 h.2
    · have h := scaled_mem hx (a := (7 : ℝ)) (b := (10 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_7_10 _ h.1 h.2
    · have h := scaled_mem hx (a := (11 : ℝ)) (b := (12 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_11_12 _ h.1 h.2
    · have h := scaled_mem hx (a := (13 : ℝ)) (b := (15 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_13_15 _ h.1 h.2
    · have h := scaled_mem hx (a := (17 : ℝ)) (b := (18 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_17_18 _ h.1 h.2
    · have h := scaled_mem hx (a := (19 : ℝ)) (b := (20 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_19_20 _ h.1 h.2
    · have h := scaled_mem hx (a := (23 : ℝ)) (b := (24 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_23_24 _ h.1 h.2
    · have h := scaled_mem hx (a := (29 : ℝ)) (b := (30 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_29_30 _ h.1 h.2
    · have h := scaled_mem hx (a := (31 : ℝ)) (b := (36 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_31_36 _ h.1 h.2
    · have h := scaled_mem hx (a := (37 : ℝ)) (b := (40 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_37_40 _ h.1 h.2
    · have h := scaled_mem hx (a := (41 : ℝ)) (b := (42 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_41_42 _ h.1 h.2
    · have h := scaled_mem hx (a := (43 : ℝ)) (b := (45 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_43_45 _ h.1 h.2
    · have h := scaled_mem hx (a := (47 : ℝ)) (b := (48 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_47_48 _ h.1 h.2
    · have h := scaled_mem hx (a := (49 : ℝ)) (b := (50 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_49_50 _ h.1 h.2
    · have h := scaled_mem hx (a := (53 : ℝ)) (b := (54 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_53_54 _ h.1 h.2
    · have h := scaled_mem hx (a := (59 : ℝ)) (b := (60 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_59_60 _ h.1 h.2
    · have h := scaled_mem hx (a := (61 : ℝ)) (b := (66 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_61_66 _ h.1 h.2
    · have h := scaled_mem hx (a := (67 : ℝ)) (b := (70 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_67_70 _ h.1 h.2
    · have h := scaled_mem hx (a := (71 : ℝ)) (b := (72 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_71_72 _ h.1 h.2
    · have h := scaled_mem hx (a := (73 : ℝ)) (b := (75 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_73_75 _ h.1 h.2
    · have h := scaled_mem hx (a := (77 : ℝ)) (b := (78 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_77_78 _ h.1 h.2
    · have h := scaled_mem hx (a := (79 : ℝ)) (b := (80 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_79_80 _ h.1 h.2
    · have h := scaled_mem hx (a := (83 : ℝ)) (b := (84 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_83_84 _ h.1 h.2
    · have h := scaled_mem hx (a := (89 : ℝ)) (b := (90 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_89_90 _ h.1 h.2
    · have h := scaled_mem hx (a := (91 : ℝ)) (b := (96 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_91_96 _ h.1 h.2
    · have h := scaled_mem hx (a := (97 : ℝ)) (b := (100 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_97_100 _ h.1 h.2
    · have h := scaled_mem hx (a := (101 : ℝ)) (b := (102 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_101_102 _ h.1 h.2
    · have h := scaled_mem hx (a := (103 : ℝ)) (b := (105 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_103_105 _ h.1 h.2
    · have h := scaled_mem hx (a := (107 : ℝ)) (b := (108 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_107_108 _ h.1 h.2
    · have h := scaled_mem hx (a := (109 : ℝ)) (b := (110 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_109_110 _ h.1 h.2
    · have h := scaled_mem hx (a := (113 : ℝ)) (b := (114 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_113_114 _ h.1 h.2
    · have h := scaled_mem hx (a := (119 : ℝ)) (b := (120 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_119_120 _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show (x / 6) ≤ x by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 10) ≤ (x / 7) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 12) ≤ (x / 11) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 15) ≤ (x / 13) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 18) ≤ (x / 17) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 20) ≤ (x / 19) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 24) ≤ (x / 23) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 30) ≤ (x / 29) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 36) ≤ (x / 31) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 40) ≤ (x / 37) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 42) ≤ (x / 41) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 45) ≤ (x / 43) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 48) ≤ (x / 47) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 50) ≤ (x / 49) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 54) ≤ (x / 53) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 60) ≤ (x / 59) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 66) ≤ (x / 61) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 70) ≤ (x / 67) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 72) ≤ (x / 71) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 75) ≤ (x / 73) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 78) ≤ (x / 77) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 80) ≤ (x / 79) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 84) ≤ (x / 83) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 90) ≤ (x / 89) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 96) ≤ (x / 91) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 100) ≤ (x / 97) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 102) ≤ (x / 101) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 105) ≤ (x / 103) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 108) ≤ (x / 107) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 110) ≤ (x / 109) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 114) ≤ (x / 113) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 120) ≤ (x / 119) by linarith)]
  change ((((((((((((((((((((((((((((((((∑ n ∈ W0, Λ n) + (∑ n ∈ W1, Λ n)) + (∑ n ∈ W2, Λ n)) + (∑ n ∈ W3, Λ n)) + (∑ n ∈ W4, Λ n)) + (∑ n ∈ W5, Λ n)) + (∑ n ∈ W6, Λ n)) + (∑ n ∈ W7, Λ n)) + (∑ n ∈ W8, Λ n)) + (∑ n ∈ W9, Λ n)) + (∑ n ∈ W10, Λ n)) + (∑ n ∈ W11, Λ n)) + (∑ n ∈ W12, Λ n)) + (∑ n ∈ W13, Λ n)) + (∑ n ∈ W14, Λ n)) + (∑ n ∈ W15, Λ n)) + (∑ n ∈ W16, Λ n)) + (∑ n ∈ W17, Λ n)) + (∑ n ∈ W18, Λ n)) + (∑ n ∈ W19, Λ n)) + (∑ n ∈ W20, Λ n)) + (∑ n ∈ W21, Λ n)) + (∑ n ∈ W22, Λ n)) + (∑ n ∈ W23, Λ n)) + (∑ n ∈ W24, Λ n)) + (∑ n ∈ W25, Λ n)) + (∑ n ∈ W26, Λ n)) + (∑ n ∈ W27, Λ n)) + (∑ n ∈ W28, Λ n)) + (∑ n ∈ W29, Λ n)) + (∑ n ∈ W30, Λ n)) + (∑ n ∈ W31, Λ n)) ≤ U x
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← Finset.sum_union hdisj3, ← Finset.sum_union hdisj4, ← Finset.sum_union hdisj5, ← Finset.sum_union hdisj6, ← Finset.sum_union hdisj7, ← Finset.sum_union hdisj8, ← Finset.sum_union hdisj9, ← Finset.sum_union hdisj10, ← Finset.sum_union hdisj11, ← Finset.sum_union hdisj12, ← Finset.sum_union hdisj13, ← Finset.sum_union hdisj14, ← Finset.sum_union hdisj15, ← Finset.sum_union hdisj16, ← Finset.sum_union hdisj17, ← Finset.sum_union hdisj18, ← Finset.sum_union hdisj19, ← Finset.sum_union hdisj20, ← Finset.sum_union hdisj21, ← Finset.sum_union hdisj22, ← Finset.sum_union hdisj23, ← Finset.sum_union hdisj24, ← Finset.sum_union hdisj25, ← Finset.sum_union hdisj26, ← Finset.sum_union hdisj27, ← Finset.sum_union hdisj28, ← Finset.sum_union hdisj29, ← Finset.sum_union hdisj30, ← Finset.sum_union hdisj31]
  rw [hU]
  calc
    ∑ n ∈ (((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30) ∪ W31), Λ n = ∑ n ∈ (((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30) ∪ W31), Λ n * E ν (x / n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hE n hn, mul_one]
    _ ≤ ∑ n ∈ S, Λ n * E ν (x / n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      exact mul_nonneg vonMangoldt_nonneg
        (E_nu_bound _ (div_nonneg hx.le (by positivity))).1

/-- Disjoint weight-zero windows, valid at every positive scale. -/
theorem psi_four_period_zero_windows (x : ℝ) (hx : 0 < x) :
    (((((((((((((((((((((((((((((((ψ (x / 6) - ψ (x / 7)) + (ψ (x / 10) - ψ (x / 11))) + (ψ (x / 12) - ψ (x / 13))) + (ψ (x / 15) - ψ (x / 17))) + (ψ (x / 18) - ψ (x / 19))) + (ψ (x / 20) - ψ (x / 23))) + (ψ (x / 24) - ψ (x / 29))) + (ψ (x / 30) - ψ (x / 31))) + (ψ (x / 36) - ψ (x / 37))) + (ψ (x / 40) - ψ (x / 41))) + (ψ (x / 42) - ψ (x / 43))) + (ψ (x / 45) - ψ (x / 47))) + (ψ (x / 48) - ψ (x / 49))) + (ψ (x / 50) - ψ (x / 53))) + (ψ (x / 54) - ψ (x / 59))) + (ψ (x / 60) - ψ (x / 61))) + (ψ (x / 66) - ψ (x / 67))) + (ψ (x / 70) - ψ (x / 71))) + (ψ (x / 72) - ψ (x / 73))) + (ψ (x / 75) - ψ (x / 77))) + (ψ (x / 78) - ψ (x / 79))) + (ψ (x / 80) - ψ (x / 83))) + (ψ (x / 84) - ψ (x / 89))) + (ψ (x / 90) - ψ (x / 91))) + (ψ (x / 96) - ψ (x / 97))) + (ψ (x / 100) - ψ (x / 101))) + (ψ (x / 102) - ψ (x / 103))) + (ψ (x / 105) - ψ (x / 107))) + (ψ (x / 108) - ψ (x / 109))) + (ψ (x / 110) - ψ (x / 113))) + (ψ (x / 114) - ψ (x / 119))) ≤ ψ x - U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let W0 : Finset ℕ := Ioc ⌊x / 7⌋₊ ⌊x / 6⌋₊
  let W1 : Finset ℕ := Ioc ⌊x / 11⌋₊ ⌊x / 10⌋₊
  let W2 : Finset ℕ := Ioc ⌊x / 13⌋₊ ⌊x / 12⌋₊
  let W3 : Finset ℕ := Ioc ⌊x / 17⌋₊ ⌊x / 15⌋₊
  let W4 : Finset ℕ := Ioc ⌊x / 19⌋₊ ⌊x / 18⌋₊
  let W5 : Finset ℕ := Ioc ⌊x / 23⌋₊ ⌊x / 20⌋₊
  let W6 : Finset ℕ := Ioc ⌊x / 29⌋₊ ⌊x / 24⌋₊
  let W7 : Finset ℕ := Ioc ⌊x / 31⌋₊ ⌊x / 30⌋₊
  let W8 : Finset ℕ := Ioc ⌊x / 37⌋₊ ⌊x / 36⌋₊
  let W9 : Finset ℕ := Ioc ⌊x / 41⌋₊ ⌊x / 40⌋₊
  let W10 : Finset ℕ := Ioc ⌊x / 43⌋₊ ⌊x / 42⌋₊
  let W11 : Finset ℕ := Ioc ⌊x / 47⌋₊ ⌊x / 45⌋₊
  let W12 : Finset ℕ := Ioc ⌊x / 49⌋₊ ⌊x / 48⌋₊
  let W13 : Finset ℕ := Ioc ⌊x / 53⌋₊ ⌊x / 50⌋₊
  let W14 : Finset ℕ := Ioc ⌊x / 59⌋₊ ⌊x / 54⌋₊
  let W15 : Finset ℕ := Ioc ⌊x / 61⌋₊ ⌊x / 60⌋₊
  let W16 : Finset ℕ := Ioc ⌊x / 67⌋₊ ⌊x / 66⌋₊
  let W17 : Finset ℕ := Ioc ⌊x / 71⌋₊ ⌊x / 70⌋₊
  let W18 : Finset ℕ := Ioc ⌊x / 73⌋₊ ⌊x / 72⌋₊
  let W19 : Finset ℕ := Ioc ⌊x / 77⌋₊ ⌊x / 75⌋₊
  let W20 : Finset ℕ := Ioc ⌊x / 79⌋₊ ⌊x / 78⌋₊
  let W21 : Finset ℕ := Ioc ⌊x / 83⌋₊ ⌊x / 80⌋₊
  let W22 : Finset ℕ := Ioc ⌊x / 89⌋₊ ⌊x / 84⌋₊
  let W23 : Finset ℕ := Ioc ⌊x / 91⌋₊ ⌊x / 90⌋₊
  let W24 : Finset ℕ := Ioc ⌊x / 97⌋₊ ⌊x / 96⌋₊
  let W25 : Finset ℕ := Ioc ⌊x / 101⌋₊ ⌊x / 100⌋₊
  let W26 : Finset ℕ := Ioc ⌊x / 103⌋₊ ⌊x / 102⌋₊
  let W27 : Finset ℕ := Ioc ⌊x / 107⌋₊ ⌊x / 105⌋₊
  let W28 : Finset ℕ := Ioc ⌊x / 109⌋₊ ⌊x / 108⌋₊
  let W29 : Finset ℕ := Ioc ⌊x / 113⌋₊ ⌊x / 110⌋₊
  let W30 : Finset ℕ := Ioc ⌊x / 119⌋₊ ⌊x / 114⌋₊
  have hf1_6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hf6_7 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
  have hf7_10 : ⌊x / 10⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
  have hf10_11 : ⌊x / 11⌋₊ ≤ ⌊x / 10⌋₊ := Nat.floor_mono (by linarith)
  have hf11_12 : ⌊x / 12⌋₊ ≤ ⌊x / 11⌋₊ := Nat.floor_mono (by linarith)
  have hf12_13 : ⌊x / 13⌋₊ ≤ ⌊x / 12⌋₊ := Nat.floor_mono (by linarith)
  have hf13_15 : ⌊x / 15⌋₊ ≤ ⌊x / 13⌋₊ := Nat.floor_mono (by linarith)
  have hf15_17 : ⌊x / 17⌋₊ ≤ ⌊x / 15⌋₊ := Nat.floor_mono (by linarith)
  have hf17_18 : ⌊x / 18⌋₊ ≤ ⌊x / 17⌋₊ := Nat.floor_mono (by linarith)
  have hf18_19 : ⌊x / 19⌋₊ ≤ ⌊x / 18⌋₊ := Nat.floor_mono (by linarith)
  have hf19_20 : ⌊x / 20⌋₊ ≤ ⌊x / 19⌋₊ := Nat.floor_mono (by linarith)
  have hf20_23 : ⌊x / 23⌋₊ ≤ ⌊x / 20⌋₊ := Nat.floor_mono (by linarith)
  have hf23_24 : ⌊x / 24⌋₊ ≤ ⌊x / 23⌋₊ := Nat.floor_mono (by linarith)
  have hf24_29 : ⌊x / 29⌋₊ ≤ ⌊x / 24⌋₊ := Nat.floor_mono (by linarith)
  have hf29_30 : ⌊x / 30⌋₊ ≤ ⌊x / 29⌋₊ := Nat.floor_mono (by linarith)
  have hf30_31 : ⌊x / 31⌋₊ ≤ ⌊x / 30⌋₊ := Nat.floor_mono (by linarith)
  have hf31_36 : ⌊x / 36⌋₊ ≤ ⌊x / 31⌋₊ := Nat.floor_mono (by linarith)
  have hf36_37 : ⌊x / 37⌋₊ ≤ ⌊x / 36⌋₊ := Nat.floor_mono (by linarith)
  have hf37_40 : ⌊x / 40⌋₊ ≤ ⌊x / 37⌋₊ := Nat.floor_mono (by linarith)
  have hf40_41 : ⌊x / 41⌋₊ ≤ ⌊x / 40⌋₊ := Nat.floor_mono (by linarith)
  have hf41_42 : ⌊x / 42⌋₊ ≤ ⌊x / 41⌋₊ := Nat.floor_mono (by linarith)
  have hf42_43 : ⌊x / 43⌋₊ ≤ ⌊x / 42⌋₊ := Nat.floor_mono (by linarith)
  have hf43_45 : ⌊x / 45⌋₊ ≤ ⌊x / 43⌋₊ := Nat.floor_mono (by linarith)
  have hf45_47 : ⌊x / 47⌋₊ ≤ ⌊x / 45⌋₊ := Nat.floor_mono (by linarith)
  have hf47_48 : ⌊x / 48⌋₊ ≤ ⌊x / 47⌋₊ := Nat.floor_mono (by linarith)
  have hf48_49 : ⌊x / 49⌋₊ ≤ ⌊x / 48⌋₊ := Nat.floor_mono (by linarith)
  have hf49_50 : ⌊x / 50⌋₊ ≤ ⌊x / 49⌋₊ := Nat.floor_mono (by linarith)
  have hf50_53 : ⌊x / 53⌋₊ ≤ ⌊x / 50⌋₊ := Nat.floor_mono (by linarith)
  have hf53_54 : ⌊x / 54⌋₊ ≤ ⌊x / 53⌋₊ := Nat.floor_mono (by linarith)
  have hf54_59 : ⌊x / 59⌋₊ ≤ ⌊x / 54⌋₊ := Nat.floor_mono (by linarith)
  have hf59_60 : ⌊x / 60⌋₊ ≤ ⌊x / 59⌋₊ := Nat.floor_mono (by linarith)
  have hf60_61 : ⌊x / 61⌋₊ ≤ ⌊x / 60⌋₊ := Nat.floor_mono (by linarith)
  have hf61_66 : ⌊x / 66⌋₊ ≤ ⌊x / 61⌋₊ := Nat.floor_mono (by linarith)
  have hf66_67 : ⌊x / 67⌋₊ ≤ ⌊x / 66⌋₊ := Nat.floor_mono (by linarith)
  have hf67_70 : ⌊x / 70⌋₊ ≤ ⌊x / 67⌋₊ := Nat.floor_mono (by linarith)
  have hf70_71 : ⌊x / 71⌋₊ ≤ ⌊x / 70⌋₊ := Nat.floor_mono (by linarith)
  have hf71_72 : ⌊x / 72⌋₊ ≤ ⌊x / 71⌋₊ := Nat.floor_mono (by linarith)
  have hf72_73 : ⌊x / 73⌋₊ ≤ ⌊x / 72⌋₊ := Nat.floor_mono (by linarith)
  have hf73_75 : ⌊x / 75⌋₊ ≤ ⌊x / 73⌋₊ := Nat.floor_mono (by linarith)
  have hf75_77 : ⌊x / 77⌋₊ ≤ ⌊x / 75⌋₊ := Nat.floor_mono (by linarith)
  have hf77_78 : ⌊x / 78⌋₊ ≤ ⌊x / 77⌋₊ := Nat.floor_mono (by linarith)
  have hf78_79 : ⌊x / 79⌋₊ ≤ ⌊x / 78⌋₊ := Nat.floor_mono (by linarith)
  have hf79_80 : ⌊x / 80⌋₊ ≤ ⌊x / 79⌋₊ := Nat.floor_mono (by linarith)
  have hf80_83 : ⌊x / 83⌋₊ ≤ ⌊x / 80⌋₊ := Nat.floor_mono (by linarith)
  have hf83_84 : ⌊x / 84⌋₊ ≤ ⌊x / 83⌋₊ := Nat.floor_mono (by linarith)
  have hf84_89 : ⌊x / 89⌋₊ ≤ ⌊x / 84⌋₊ := Nat.floor_mono (by linarith)
  have hf89_90 : ⌊x / 90⌋₊ ≤ ⌊x / 89⌋₊ := Nat.floor_mono (by linarith)
  have hf90_91 : ⌊x / 91⌋₊ ≤ ⌊x / 90⌋₊ := Nat.floor_mono (by linarith)
  have hf91_96 : ⌊x / 96⌋₊ ≤ ⌊x / 91⌋₊ := Nat.floor_mono (by linarith)
  have hf96_97 : ⌊x / 97⌋₊ ≤ ⌊x / 96⌋₊ := Nat.floor_mono (by linarith)
  have hf97_100 : ⌊x / 100⌋₊ ≤ ⌊x / 97⌋₊ := Nat.floor_mono (by linarith)
  have hf100_101 : ⌊x / 101⌋₊ ≤ ⌊x / 100⌋₊ := Nat.floor_mono (by linarith)
  have hf101_102 : ⌊x / 102⌋₊ ≤ ⌊x / 101⌋₊ := Nat.floor_mono (by linarith)
  have hf102_103 : ⌊x / 103⌋₊ ≤ ⌊x / 102⌋₊ := Nat.floor_mono (by linarith)
  have hf103_105 : ⌊x / 105⌋₊ ≤ ⌊x / 103⌋₊ := Nat.floor_mono (by linarith)
  have hf105_107 : ⌊x / 107⌋₊ ≤ ⌊x / 105⌋₊ := Nat.floor_mono (by linarith)
  have hf107_108 : ⌊x / 108⌋₊ ≤ ⌊x / 107⌋₊ := Nat.floor_mono (by linarith)
  have hf108_109 : ⌊x / 109⌋₊ ≤ ⌊x / 108⌋₊ := Nat.floor_mono (by linarith)
  have hf109_110 : ⌊x / 110⌋₊ ≤ ⌊x / 109⌋₊ := Nat.floor_mono (by linarith)
  have hf110_113 : ⌊x / 113⌋₊ ≤ ⌊x / 110⌋₊ := Nat.floor_mono (by linarith)
  have hf113_114 : ⌊x / 114⌋₊ ≤ ⌊x / 113⌋₊ := Nat.floor_mono (by linarith)
  have hf114_119 : ⌊x / 119⌋₊ ≤ ⌊x / 114⌋₊ := Nat.floor_mono (by linarith)
  have hdisj1 : Disjoint W0 W1 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    omega
  have hdisj2 : Disjoint (W0 ∪ W1) W2 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (h | h) <;> omega
  have hdisj3 : Disjoint ((W0 ∪ W1) ∪ W2) W3 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((h | h) | h) <;> omega
  have hdisj4 : Disjoint (((W0 ∪ W1) ∪ W2) ∪ W3) W4 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((h | h) | h) | h) <;> omega
  have hdisj5 : Disjoint ((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) W5 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((h | h) | h) | h) | h) <;> omega
  have hdisj6 : Disjoint (((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) W6 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((h | h) | h) | h) | h) | h) <;> omega
  have hdisj7 : Disjoint ((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) W7 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj8 : Disjoint (((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) W8 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj9 : Disjoint ((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) W9 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj10 : Disjoint (((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) W10 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj11 : Disjoint ((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) W11 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj12 : Disjoint (((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) W12 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj13 : Disjoint ((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) W13 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj14 : Disjoint (((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) W14 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj15 : Disjoint ((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) W15 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj16 : Disjoint (((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) W16 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj17 : Disjoint ((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) W17 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj18 : Disjoint (((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) W18 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj19 : Disjoint ((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) W19 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj20 : Disjoint (((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) W20 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj21 : Disjoint ((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) W21 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj22 : Disjoint (((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) W22 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj23 : Disjoint ((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) W23 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj24 : Disjoint (((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) W24 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj25 : Disjoint ((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) W25 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj26 : Disjoint (((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) W26 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj27 : Disjoint ((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) W27 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj28 : Disjoint (((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) W28 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj29 : Disjoint ((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) W29 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with ((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hdisj30 : Disjoint (((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) W30 := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hnA hnB
    rcases hnA with (((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hsub : ((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30) ⊆ S := by
    intro n hn
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, S, mem_Ioc] at hn ⊢
    rcases hn with ((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hE (n : ℕ) (hn : n ∈ ((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30)) : E ν (x / n) = 0 := by
    simp only [mem_union, W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, W30, mem_Ioc] at hn
    rcases hn with ((((((((((((((((((((((((((((((hn | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn) | hn)
    · have h := scaled_mem hx (a := (6 : ℝ)) (b := (7 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_6_7 _ h.1 h.2
    · have h := scaled_mem hx (a := (10 : ℝ)) (b := (11 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_10_11 _ h.1 h.2
    · have h := scaled_mem hx (a := (12 : ℝ)) (b := (13 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_12_13 _ h.1 h.2
    · have h := scaled_mem hx (a := (15 : ℝ)) (b := (17 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_15_17 _ h.1 h.2
    · have h := scaled_mem hx (a := (18 : ℝ)) (b := (19 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_18_19 _ h.1 h.2
    · have h := scaled_mem hx (a := (20 : ℝ)) (b := (23 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_20_23 _ h.1 h.2
    · have h := scaled_mem hx (a := (24 : ℝ)) (b := (29 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_24_29 _ h.1 h.2
    · have h := scaled_mem hx (a := (30 : ℝ)) (b := (31 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_30_31 _ h.1 h.2
    · have h := scaled_mem hx (a := (36 : ℝ)) (b := (37 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_36_37 _ h.1 h.2
    · have h := scaled_mem hx (a := (40 : ℝ)) (b := (41 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_40_41 _ h.1 h.2
    · have h := scaled_mem hx (a := (42 : ℝ)) (b := (43 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_42_43 _ h.1 h.2
    · have h := scaled_mem hx (a := (45 : ℝ)) (b := (47 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_45_47 _ h.1 h.2
    · have h := scaled_mem hx (a := (48 : ℝ)) (b := (49 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_48_49 _ h.1 h.2
    · have h := scaled_mem hx (a := (50 : ℝ)) (b := (53 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_50_53 _ h.1 h.2
    · have h := scaled_mem hx (a := (54 : ℝ)) (b := (59 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_54_59 _ h.1 h.2
    · have h := scaled_mem hx (a := (60 : ℝ)) (b := (61 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_60_61 _ h.1 h.2
    · have h := scaled_mem hx (a := (66 : ℝ)) (b := (67 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_66_67 _ h.1 h.2
    · have h := scaled_mem hx (a := (70 : ℝ)) (b := (71 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_70_71 _ h.1 h.2
    · have h := scaled_mem hx (a := (72 : ℝ)) (b := (73 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_72_73 _ h.1 h.2
    · have h := scaled_mem hx (a := (75 : ℝ)) (b := (77 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_75_77 _ h.1 h.2
    · have h := scaled_mem hx (a := (78 : ℝ)) (b := (79 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_78_79 _ h.1 h.2
    · have h := scaled_mem hx (a := (80 : ℝ)) (b := (83 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_80_83 _ h.1 h.2
    · have h := scaled_mem hx (a := (84 : ℝ)) (b := (89 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_84_89 _ h.1 h.2
    · have h := scaled_mem hx (a := (90 : ℝ)) (b := (91 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_90_91 _ h.1 h.2
    · have h := scaled_mem hx (a := (96 : ℝ)) (b := (97 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_96_97 _ h.1 h.2
    · have h := scaled_mem hx (a := (100 : ℝ)) (b := (101 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_100_101 _ h.1 h.2
    · have h := scaled_mem hx (a := (102 : ℝ)) (b := (103 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_102_103 _ h.1 h.2
    · have h := scaled_mem hx (a := (105 : ℝ)) (b := (107 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_105_107 _ h.1 h.2
    · have h := scaled_mem hx (a := (108 : ℝ)) (b := (109 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_108_109 _ h.1 h.2
    · have h := scaled_mem hx (a := (110 : ℝ)) (b := (113 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_110_113 _ h.1 h.2
    · have h := scaled_mem hx (a := (114 : ℝ)) (b := (119 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_cell_114_119 _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show (x / 7) ≤ (x / 6) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 11) ≤ (x / 10) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 13) ≤ (x / 12) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 17) ≤ (x / 15) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 19) ≤ (x / 18) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 23) ≤ (x / 20) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 29) ≤ (x / 24) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 31) ≤ (x / 30) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 37) ≤ (x / 36) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 41) ≤ (x / 40) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 43) ≤ (x / 42) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 47) ≤ (x / 45) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 49) ≤ (x / 48) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 53) ≤ (x / 50) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 59) ≤ (x / 54) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 61) ≤ (x / 60) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 67) ≤ (x / 66) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 71) ≤ (x / 70) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 73) ≤ (x / 72) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 77) ≤ (x / 75) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 79) ≤ (x / 78) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 83) ≤ (x / 80) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 89) ≤ (x / 84) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 91) ≤ (x / 90) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 97) ≤ (x / 96) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 101) ≤ (x / 100) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 103) ≤ (x / 102) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 107) ≤ (x / 105) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 109) ≤ (x / 108) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 113) ≤ (x / 110) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 119) ≤ (x / 114) by linarith)]
  change (((((((((((((((((((((((((((((((∑ n ∈ W0, Λ n) + (∑ n ∈ W1, Λ n)) + (∑ n ∈ W2, Λ n)) + (∑ n ∈ W3, Λ n)) + (∑ n ∈ W4, Λ n)) + (∑ n ∈ W5, Λ n)) + (∑ n ∈ W6, Λ n)) + (∑ n ∈ W7, Λ n)) + (∑ n ∈ W8, Λ n)) + (∑ n ∈ W9, Λ n)) + (∑ n ∈ W10, Λ n)) + (∑ n ∈ W11, Λ n)) + (∑ n ∈ W12, Λ n)) + (∑ n ∈ W13, Λ n)) + (∑ n ∈ W14, Λ n)) + (∑ n ∈ W15, Λ n)) + (∑ n ∈ W16, Λ n)) + (∑ n ∈ W17, Λ n)) + (∑ n ∈ W18, Λ n)) + (∑ n ∈ W19, Λ n)) + (∑ n ∈ W20, Λ n)) + (∑ n ∈ W21, Λ n)) + (∑ n ∈ W22, Λ n)) + (∑ n ∈ W23, Λ n)) + (∑ n ∈ W24, Λ n)) + (∑ n ∈ W25, Λ n)) + (∑ n ∈ W26, Λ n)) + (∑ n ∈ W27, Λ n)) + (∑ n ∈ W28, Λ n)) + (∑ n ∈ W29, Λ n)) + (∑ n ∈ W30, Λ n)) ≤ ψ x - U x
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← Finset.sum_union hdisj3, ← Finset.sum_union hdisj4, ← Finset.sum_union hdisj5, ← Finset.sum_union hdisj6, ← Finset.sum_union hdisj7, ← Finset.sum_union hdisj8, ← Finset.sum_union hdisj9, ← Finset.sum_union hdisj10, ← Finset.sum_union hdisj11, ← Finset.sum_union hdisj12, ← Finset.sum_union hdisj13, ← Finset.sum_union hdisj14, ← Finset.sum_union hdisj15, ← Finset.sum_union hdisj16, ← Finset.sum_union hdisj17, ← Finset.sum_union hdisj18, ← Finset.sum_union hdisj19, ← Finset.sum_union hdisj20, ← Finset.sum_union hdisj21, ← Finset.sum_union hdisj22, ← Finset.sum_union hdisj23, ← Finset.sum_union hdisj24, ← Finset.sum_union hdisj25, ← Finset.sum_union hdisj26, ← Finset.sum_union hdisj27, ← Finset.sum_union hdisj28, ← Finset.sum_union hdisj29, ← Finset.sum_union hdisj30]
  calc
    ∑ n ∈ ((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30), Λ n = ∑ n ∈ ((((((((((((((((((((((((((((((W0 ∪ W1) ∪ W2) ∪ W3) ∪ W4) ∪ W5) ∪ W6) ∪ W7) ∪ W8) ∪ W9) ∪ W10) ∪ W11) ∪ W12) ∪ W13) ∪ W14) ∪ W15) ∪ W16) ∪ W17) ∪ W18) ∪ W19) ∪ W20) ∪ W21) ∪ W22) ∪ W23) ∪ W24) ∪ W25) ∪ W26) ∪ W27) ∪ W28) ∪ W29) ∪ W30), Λ n * (1 - E ν (x / n)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hE n hn]
      ring
    _ ≤ ∑ n ∈ S, Λ n * (1 - E ν (x / n)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      apply mul_nonneg vonMangoldt_nonneg
      have h := (E_nu_bound (x / (n : ℝ)) (div_nonneg hx.le (by positivity))).2
      linarith
    _ = ψ x - U x := by
      rw [hU, Chebyshev.psi]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, S]

#print axioms psi_four_period_one_windows
#print axioms psi_four_period_zero_windows

end BoseFourPeriodWindows
