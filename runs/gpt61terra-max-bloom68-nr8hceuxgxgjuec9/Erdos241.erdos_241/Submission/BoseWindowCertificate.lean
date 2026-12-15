import Submission.BoseCorrelatedBounds

/-!
# Additional finite Chebyshev windows

The periodic weight underlying `U` is exactly 0 or 1. We record extra
small windows, and prove simultaneous inequalities for their disjoint
von-Mangoldt mass. These are elementary finite certificates, independent of
any prime-gap theorem.
-/

open Filter Finset Real Topology Asymptotics
open ArithmeticFunction hiding log
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev PsiRefinements BoseCoupledBounds BoseSharperChebyshev
open BoseCorrelatedBounds

namespace BoseWindowCertificate

lemma E_nu_of_floor (y : ℝ) :
    E ν y = (⌊y⌋₊ : ℝ) - ((⌊y⌋₊ / 2 : ℕ) : ℝ) - ((⌊y⌋₊ / 3 : ℕ) : ℝ) -
       ((⌊y⌋₊ / 5 : ℕ) : ℝ) + ((⌊y⌋₊ / 30 : ℕ) : ℝ) := by
  have h2 : ⌊y / (2 : ℝ)⌋₊ = ⌊y⌋₊ / 2 := Nat.floor_div_natCast y 2
  have h3 : ⌊y / (3 : ℝ)⌋₊ = ⌊y⌋₊ / 3 := Nat.floor_div_natCast y 3
  have h5 : ⌊y / (5 : ℝ)⌋₊ = ⌊y⌋₊ / 5 := Nat.floor_div_natCast y 5
  have h30 : ⌊y / (30 : ℝ)⌋₊ = ⌊y⌋₊ / 30 := Nat.floor_div_natCast y 30
  simpa only [h2, h3, h5, h30] using (E_nu_expand y)

lemma E_nu_one_thirteen_fifteen (y : ℝ) (hy13 : 13 ≤ y) (hy15 : y < 15) :
    E ν y = 1 := by
  have hfylo : 13 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hy13
  have hfyhi : ⌊y⌋₊ < 15 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hy15)
  have h : ⌊y⌋₊ = 13 ∨ ⌊y⌋₊ = 14 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

lemma E_nu_zero_twenty_twentythree (y : ℝ) (hy20 : 20 ≤ y) (hy23 : y < 23) :
    E ν y = 0 := by
  have hfylo : 20 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hy20
  have hfyhi : ⌊y⌋₊ < 23 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hy23)
  have h : ⌊y⌋₊ = 20 ∨ ⌊y⌋₊ = 21 ∨ ⌊y⌋₊ = 22 := by omega
  rcases h with h | h | h <;> norm_num [E_nu_of_floor, h]

lemma E_nu_one_seventeen_eighteen (y : ℝ) (hlo : 17 ≤ y) (hhi : y < 18) : E ν y = 1 := by
  have hl : 17 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 18 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 17 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_nu_zero_twelve_thirteen (y : ℝ) (hlo : 12 ≤ y) (hhi : y < 13) : E ν y = 0 := by
  have hl : 12 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 13 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 12 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_nu_zero_eighteen_nineteen (y : ℝ) (hlo : 18 ≤ y) (hhi : y < 19) : E ν y = 0 := by
  have hl : 18 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 19 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 18 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_nu_one_nineteen_twenty (y : ℝ) (hlo : 19 ≤ y) (hhi : y < 20) : E ν y = 1 := by
  have hl : 19 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 20 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 19 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_nu_one_twentythree_twentyfour (y : ℝ) (hlo : 23 ≤ y) (hhi : y < 24) : E ν y = 1 := by
  have hl : 23 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 24 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 23 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_nu_one_twentynine_thirty (y : ℝ) (hlo : 29 ≤ y) (hhi : y < 30) : E ν y = 1 := by
  have hl : 29 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 30 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 29 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_nu_zero_ten_eleven (y : ℝ) (hlo : 10 ≤ y) (hhi : y < 11) : E ν y = 0 := by
  have hl : 10 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 11 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 10 := by omega
  norm_num [E_nu_of_floor, h]

lemma E_nu_zero_fifteen_seventeen (y : ℝ) (hlo : 15 ≤ y) (hhi : y < 17) : E ν y = 0 := by
  have hl : 15 ≤ ⌊y⌋₊ := by apply Nat.le_floor; exact_mod_cast hlo
  have hh : ⌊y⌋₊ < 17 := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr (by exact_mod_cast hhi)
  have h : ⌊y⌋₊ = 15 ∨ ⌊y⌋₊ = 16 := by omega
  rcases h with h | h <;> norm_num [E_nu_of_floor, h]

set_option linter.unusedSimpArgs false

/-- Disjoint weight-one windows, valid at every positive scale. -/
theorem psi_five_one_windows_le_U (x : ℝ) (hx : 0 < x) :
    (((((ψ x - ψ (x / 6)) + (ψ (x / 7) - ψ (x / 10))) + (ψ (x / 11) - ψ (x / 12))) + (ψ (x / 13) - ψ (x / 15))) + (ψ (x / 17) - ψ (x / 18))) ≤ U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let A : Finset ℕ := Ioc ⌊x / 6⌋₊ ⌊x⌋₊
  let B : Finset ℕ := Ioc ⌊x / 10⌋₊ ⌊x / 7⌋₊
  let C : Finset ℕ := Ioc ⌊x / 12⌋₊ ⌊x / 11⌋₊
  let D : Finset ℕ := Ioc ⌊x / 15⌋₊ ⌊x / 13⌋₊
  let F : Finset ℕ := Ioc ⌊x / 18⌋₊ ⌊x / 17⌋₊
  have hf1_6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hf6_7 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
  have hf7_10 : ⌊x / 10⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
  have hf10_11 : ⌊x / 11⌋₊ ≤ ⌊x / 10⌋₊ := Nat.floor_mono (by linarith)
  have hf11_12 : ⌊x / 12⌋₊ ≤ ⌊x / 11⌋₊ := Nat.floor_mono (by linarith)
  have hf12_13 : ⌊x / 13⌋₊ ≤ ⌊x / 12⌋₊ := Nat.floor_mono (by linarith)
  have hf13_15 : ⌊x / 15⌋₊ ≤ ⌊x / 13⌋₊ := Nat.floor_mono (by linarith)
  have hf15_17 : ⌊x / 17⌋₊ ≤ ⌊x / 15⌋₊ := Nat.floor_mono (by linarith)
  have hf17_18 : ⌊x / 18⌋₊ ≤ ⌊x / 17⌋₊ := Nat.floor_mono (by linarith)
  have hdisj1 : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    omega
  have hdisj2 : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    rcases hnA with (h | h) <;> omega
  have hdisj3 : Disjoint ((A ∪ B) ∪ C) D := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    rcases hnA with ((h | h) | h) <;> omega
  have hdisj4 : Disjoint (((A ∪ B) ∪ C) ∪ D) F := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    rcases hnA with (((h | h) | h) | h) <;> omega
  have hsub : ((((A ∪ B) ∪ C) ∪ D) ∪ F) ⊆ S := by
    intro n hn
    simp only [mem_union, A, B, C, D, F, S, mem_Ioc] at hn ⊢
    rcases hn with ((((h | h) | h) | h) | h) <;> omega
  have hE (n : ℕ) (hn : n ∈ ((((A ∪ B) ∪ C) ∪ D) ∪ F)) : E ν (x / n) = 1 := by
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hn
    rcases hn with ((((hn | hn) | hn) | hn) | hn)
    · have h := scaled_mem hx (a := (1 : ℝ)) (b := (6 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_one _ ⟨h.1, h.2⟩
    · have h := scaled_mem hx (a := (7 : ℝ)) (b := (10 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_one_seven_ten _ h.1 h.2
    · have h := scaled_mem hx (a := (11 : ℝ)) (b := (12 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_one_eleven_twelve _ h.1 h.2
    · have h := scaled_mem hx (a := (13 : ℝ)) (b := (15 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_one_thirteen_fifteen _ h.1 h.2
    · have h := scaled_mem hx (a := (17 : ℝ)) (b := (18 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_one_seventeen_eighteen _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show (x / 6) ≤ x by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 10) ≤ (x / 7) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 12) ≤ (x / 11) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 15) ≤ (x / 13) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 18) ≤ (x / 17) by linarith)]
  change (((((∑ n ∈ A, Λ n) + (∑ n ∈ B, Λ n)) + (∑ n ∈ C, Λ n)) + (∑ n ∈ D, Λ n)) + (∑ n ∈ F, Λ n)) ≤ U x
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← Finset.sum_union hdisj3, ← Finset.sum_union hdisj4]
  rw [hU]
  calc
    ∑ n ∈ ((((A ∪ B) ∪ C) ∪ D) ∪ F), Λ n = ∑ n ∈ ((((A ∪ B) ∪ C) ∪ D) ∪ F), Λ n * E ν (x / n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hE n hn, mul_one]
    _ ≤ ∑ n ∈ S, Λ n * E ν (x / n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      exact mul_nonneg vonMangoldt_nonneg
        (E_nu_bound _ (div_nonneg hx.le (by positivity))).1

/-- Disjoint weight-zero windows, valid at every positive scale. -/
theorem psi_five_zero_windows_le_psi_sub_U (x : ℝ) (hx : 0 < x) :
    (((((ψ (x / 6) - ψ (x / 7)) + (ψ (x / 12) - ψ (x / 13))) + (ψ (x / 18) - ψ (x / 19))) + (ψ (x / 20) - ψ (x / 23))) + (ψ (x / 24) - ψ (x / 29))) ≤ ψ x - U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let A : Finset ℕ := Ioc ⌊x / 7⌋₊ ⌊x / 6⌋₊
  let B : Finset ℕ := Ioc ⌊x / 13⌋₊ ⌊x / 12⌋₊
  let C : Finset ℕ := Ioc ⌊x / 19⌋₊ ⌊x / 18⌋₊
  let D : Finset ℕ := Ioc ⌊x / 23⌋₊ ⌊x / 20⌋₊
  let F : Finset ℕ := Ioc ⌊x / 29⌋₊ ⌊x / 24⌋₊
  have hf1_6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hf6_7 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
  have hf7_12 : ⌊x / 12⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
  have hf12_13 : ⌊x / 13⌋₊ ≤ ⌊x / 12⌋₊ := Nat.floor_mono (by linarith)
  have hf13_18 : ⌊x / 18⌋₊ ≤ ⌊x / 13⌋₊ := Nat.floor_mono (by linarith)
  have hf18_19 : ⌊x / 19⌋₊ ≤ ⌊x / 18⌋₊ := Nat.floor_mono (by linarith)
  have hf19_20 : ⌊x / 20⌋₊ ≤ ⌊x / 19⌋₊ := Nat.floor_mono (by linarith)
  have hf20_23 : ⌊x / 23⌋₊ ≤ ⌊x / 20⌋₊ := Nat.floor_mono (by linarith)
  have hf23_24 : ⌊x / 24⌋₊ ≤ ⌊x / 23⌋₊ := Nat.floor_mono (by linarith)
  have hf24_29 : ⌊x / 29⌋₊ ≤ ⌊x / 24⌋₊ := Nat.floor_mono (by linarith)
  have hdisj1 : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    omega
  have hdisj2 : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    rcases hnA with (h | h) <;> omega
  have hdisj3 : Disjoint ((A ∪ B) ∪ C) D := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    rcases hnA with ((h | h) | h) <;> omega
  have hdisj4 : Disjoint (((A ∪ B) ∪ C) ∪ D) F := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hnA hnB
    rcases hnA with (((h | h) | h) | h) <;> omega
  have hsub : ((((A ∪ B) ∪ C) ∪ D) ∪ F) ⊆ S := by
    intro n hn
    simp only [mem_union, A, B, C, D, F, S, mem_Ioc] at hn ⊢
    rcases hn with ((((h | h) | h) | h) | h) <;> omega
  have hE (n : ℕ) (hn : n ∈ ((((A ∪ B) ∪ C) ∪ D) ∪ F)) : E ν (x / n) = 0 := by
    simp only [mem_union, A, B, C, D, F, mem_Ioc] at hn
    rcases hn with ((((hn | hn) | hn) | hn) | hn)
    · have h := scaled_mem hx (a := (6 : ℝ)) (b := (7 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_zero_six_seven _ h.1 h.2
    · have h := scaled_mem hx (a := (12 : ℝ)) (b := (13 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_twelve_thirteen _ h.1 h.2
    · have h := scaled_mem hx (a := (18 : ℝ)) (b := (19 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_eighteen_nineteen _ h.1 h.2
    · have h := scaled_mem hx (a := (20 : ℝ)) (b := (23 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_twenty_twentythree _ h.1 h.2
    · have h := scaled_mem hx (a := (24 : ℝ)) (b := (29 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_zero_twentyfour_twentynine _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show (x / 7) ≤ (x / 6) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 13) ≤ (x / 12) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 19) ≤ (x / 18) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 23) ≤ (x / 20) by linarith),
      PsiIntervals.psi_sub_eq_sum (show (x / 29) ≤ (x / 24) by linarith)]
  change (((((∑ n ∈ A, Λ n) + (∑ n ∈ B, Λ n)) + (∑ n ∈ C, Λ n)) + (∑ n ∈ D, Λ n)) + (∑ n ∈ F, Λ n)) ≤ ψ x - U x
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← Finset.sum_union hdisj3, ← Finset.sum_union hdisj4]
  calc
    ∑ n ∈ ((((A ∪ B) ∪ C) ∪ D) ∪ F), Λ n = ∑ n ∈ ((((A ∪ B) ∪ C) ∪ D) ∪ F), Λ n * (1 - E ν (x / n)) := by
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

/-- Disjoint weight-one windows, valid at every positive scale. -/
theorem psi_eight_one_windows_le_U (x : ℝ) (hx : 0 < x) :
    ((((((((ψ x - ψ (x / 6)) + (ψ (x / 7) - ψ (x / 10))) + (ψ (x / 11) - ψ (x / 12))) + (ψ (x / 13) - ψ (x / 15))) + (ψ (x / 17) - ψ (x / 18))) + (ψ (x / 19) - ψ (x / 20))) + (ψ (x / 23) - ψ (x / 24))) + (ψ (x / 29) - ψ (x / 30))) ≤ U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let A : Finset ℕ := Ioc ⌊x / 6⌋₊ ⌊x⌋₊
  let B : Finset ℕ := Ioc ⌊x / 10⌋₊ ⌊x / 7⌋₊
  let C : Finset ℕ := Ioc ⌊x / 12⌋₊ ⌊x / 11⌋₊
  let D : Finset ℕ := Ioc ⌊x / 15⌋₊ ⌊x / 13⌋₊
  let F : Finset ℕ := Ioc ⌊x / 18⌋₊ ⌊x / 17⌋₊
  let G : Finset ℕ := Ioc ⌊x / 20⌋₊ ⌊x / 19⌋₊
  let I : Finset ℕ := Ioc ⌊x / 24⌋₊ ⌊x / 23⌋₊
  let J : Finset ℕ := Ioc ⌊x / 30⌋₊ ⌊x / 29⌋₊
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
  have hdisj1 : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hnA hnB
    omega
  have hdisj2 : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hnA hnB
    rcases hnA with (h | h) <;> omega
  have hdisj3 : Disjoint ((A ∪ B) ∪ C) D := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hnA hnB
    rcases hnA with ((h | h) | h) <;> omega
  have hdisj4 : Disjoint (((A ∪ B) ∪ C) ∪ D) F := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hnA hnB
    rcases hnA with (((h | h) | h) | h) <;> omega
  have hdisj5 : Disjoint ((((A ∪ B) ∪ C) ∪ D) ∪ F) G := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hnA hnB
    rcases hnA with ((((h | h) | h) | h) | h) <;> omega
  have hdisj6 : Disjoint (((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) I := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hnA hnB
    rcases hnA with (((((h | h) | h) | h) | h) | h) <;> omega
  have hdisj7 : Disjoint ((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I) J := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hnA hnB
    rcases hnA with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
  have hsub : (((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I) ∪ J) ⊆ S := by
    intro n hn
    simp only [mem_union, A, B, C, D, F, G, I, J, S, mem_Ioc] at hn ⊢
    rcases hn with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hE (n : ℕ) (hn : n ∈ (((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I) ∪ J)) : E ν (x / n) = 1 := by
    simp only [mem_union, A, B, C, D, F, G, I, J, mem_Ioc] at hn
    rcases hn with (((((((hn | hn) | hn) | hn) | hn) | hn) | hn) | hn)
    · have h := scaled_mem hx (a := (1 : ℝ)) (b := (6 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_one _ ⟨h.1, h.2⟩
    · have h := scaled_mem hx (a := (7 : ℝ)) (b := (10 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_one_seven_ten _ h.1 h.2
    · have h := scaled_mem hx (a := (11 : ℝ)) (b := (12 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_one_eleven_twelve _ h.1 h.2
    · have h := scaled_mem hx (a := (13 : ℝ)) (b := (15 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_one_thirteen_fifteen _ h.1 h.2
    · have h := scaled_mem hx (a := (17 : ℝ)) (b := (18 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_one_seventeen_eighteen _ h.1 h.2
    · have h := scaled_mem hx (a := (19 : ℝ)) (b := (20 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_one_nineteen_twenty _ h.1 h.2
    · have h := scaled_mem hx (a := (23 : ℝ)) (b := (24 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_one_twentythree_twentyfour _ h.1 h.2
    · have h := scaled_mem hx (a := (29 : ℝ)) (b := (30 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_one_twentynine_thirty _ h.1 h.2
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
      PsiIntervals.psi_sub_eq_sum (show (x / 30) ≤ (x / 29) by linarith)]
  change ((((((((∑ n ∈ A, Λ n) + (∑ n ∈ B, Λ n)) + (∑ n ∈ C, Λ n)) + (∑ n ∈ D, Λ n)) + (∑ n ∈ F, Λ n)) + (∑ n ∈ G, Λ n)) + (∑ n ∈ I, Λ n)) + (∑ n ∈ J, Λ n)) ≤ U x
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← Finset.sum_union hdisj3, ← Finset.sum_union hdisj4, ← Finset.sum_union hdisj5, ← Finset.sum_union hdisj6, ← Finset.sum_union hdisj7]
  rw [hU]
  calc
    ∑ n ∈ (((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I) ∪ J), Λ n = ∑ n ∈ (((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I) ∪ J), Λ n * E ν (x / n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hE n hn, mul_one]
    _ ≤ ∑ n ∈ S, Λ n * E ν (x / n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      exact mul_nonneg vonMangoldt_nonneg
        (E_nu_bound _ (div_nonneg hx.le (by positivity))).1

/-- Disjoint weight-zero windows, valid at every positive scale. -/
theorem psi_seven_zero_windows_le_psi_sub_U (x : ℝ) (hx : 0 < x) :
    (((((((ψ (x / 6) - ψ (x / 7)) + (ψ (x / 10) - ψ (x / 11))) + (ψ (x / 12) - ψ (x / 13))) + (ψ (x / 15) - ψ (x / 17))) + (ψ (x / 18) - ψ (x / 19))) + (ψ (x / 20) - ψ (x / 23))) + (ψ (x / 24) - ψ (x / 29))) ≤ ψ x - U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let A : Finset ℕ := Ioc ⌊x / 7⌋₊ ⌊x / 6⌋₊
  let B : Finset ℕ := Ioc ⌊x / 11⌋₊ ⌊x / 10⌋₊
  let C : Finset ℕ := Ioc ⌊x / 13⌋₊ ⌊x / 12⌋₊
  let D : Finset ℕ := Ioc ⌊x / 17⌋₊ ⌊x / 15⌋₊
  let F : Finset ℕ := Ioc ⌊x / 19⌋₊ ⌊x / 18⌋₊
  let G : Finset ℕ := Ioc ⌊x / 23⌋₊ ⌊x / 20⌋₊
  let I : Finset ℕ := Ioc ⌊x / 29⌋₊ ⌊x / 24⌋₊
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
  have hdisj1 : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, mem_Ioc] at hnA hnB
    omega
  have hdisj2 : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, mem_Ioc] at hnA hnB
    rcases hnA with (h | h) <;> omega
  have hdisj3 : Disjoint ((A ∪ B) ∪ C) D := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, mem_Ioc] at hnA hnB
    rcases hnA with ((h | h) | h) <;> omega
  have hdisj4 : Disjoint (((A ∪ B) ∪ C) ∪ D) F := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, mem_Ioc] at hnA hnB
    rcases hnA with (((h | h) | h) | h) <;> omega
  have hdisj5 : Disjoint ((((A ∪ B) ∪ C) ∪ D) ∪ F) G := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, mem_Ioc] at hnA hnB
    rcases hnA with ((((h | h) | h) | h) | h) <;> omega
  have hdisj6 : Disjoint (((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) I := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [mem_union, A, B, C, D, F, G, I, mem_Ioc] at hnA hnB
    rcases hnA with (((((h | h) | h) | h) | h) | h) <;> omega
  have hsub : ((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I) ⊆ S := by
    intro n hn
    simp only [mem_union, A, B, C, D, F, G, I, S, mem_Ioc] at hn ⊢
    rcases hn with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
  have hE (n : ℕ) (hn : n ∈ ((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I)) : E ν (x / n) = 0 := by
    simp only [mem_union, A, B, C, D, F, G, I, mem_Ioc] at hn
    rcases hn with ((((((hn | hn) | hn) | hn) | hn) | hn) | hn)
    · have h := scaled_mem hx (a := (6 : ℝ)) (b := (7 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_zero_six_seven _ h.1 h.2
    · have h := scaled_mem hx (a := (10 : ℝ)) (b := (11 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_ten_eleven _ h.1 h.2
    · have h := scaled_mem hx (a := (12 : ℝ)) (b := (13 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_twelve_thirteen _ h.1 h.2
    · have h := scaled_mem hx (a := (15 : ℝ)) (b := (17 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_fifteen_seventeen _ h.1 h.2
    · have h := scaled_mem hx (a := (18 : ℝ)) (b := (19 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_eighteen_nineteen _ h.1 h.2
    · have h := scaled_mem hx (a := (20 : ℝ)) (b := (23 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_zero_twenty_twentythree _ h.1 h.2
    · have h := scaled_mem hx (a := (24 : ℝ)) (b := (29 : ℝ))
        (by norm_num) (by norm_num) (by simpa using hn.1) (by simpa using hn.2)
      exact E_nu_eq_zero_twentyfour_twentynine _ h.1 h.2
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
      PsiIntervals.psi_sub_eq_sum (show (x / 29) ≤ (x / 24) by linarith)]
  change (((((((∑ n ∈ A, Λ n) + (∑ n ∈ B, Λ n)) + (∑ n ∈ C, Λ n)) + (∑ n ∈ D, Λ n)) + (∑ n ∈ F, Λ n)) + (∑ n ∈ G, Λ n)) + (∑ n ∈ I, Λ n)) ≤ ψ x - U x
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← Finset.sum_union hdisj3, ← Finset.sum_union hdisj4, ← Finset.sum_union hdisj5, ← Finset.sum_union hdisj6]
  calc
    ∑ n ∈ ((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I), Λ n = ∑ n ∈ ((((((A ∪ B) ∪ C) ∪ D) ∪ F) ∪ G) ∪ I), Λ n * (1 - E ν (x / n)) := by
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

#print axioms E_nu_of_floor
#print axioms psi_five_one_windows_le_U
#print axioms psi_five_zero_windows_le_psi_sub_U
#print axioms psi_eight_one_windows_le_U
#print axioms psi_seven_zero_windows_le_psi_sub_U

end BoseWindowCertificate
