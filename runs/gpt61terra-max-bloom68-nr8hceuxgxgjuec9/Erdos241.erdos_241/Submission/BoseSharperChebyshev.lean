import Submission.BoseCoupledBounds

/-!
# Further correlated Chebyshev windows

The elementary periodic weight is zero on `[6,7)` and `[24,29)`, and one on
`[1,6)`, `[7,10)`, and `[11,12)`.  Using the same transform at `x`, `x/6`,
and `x/10` retains correlations between these windows.  This improves the
fixed relative interval obtained from the elementary estimates.  It does not
establish all-width prime gaps or the liminf-1 claim.
-/

open Filter Finset Real Topology Asymptotics
open ArithmeticFunction hiding log
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev PsiRefinements BoseCoupledBounds

namespace BoseSharperChebyshev

lemma E_nu_eq_zero_six_seven (y : ℝ) (hy6 : 6 ≤ y) (hy7 : y < 7) :
    E ν y = 0 := by
  have hy0 : 0 ≤ y := by linarith
  have hfylo : 6 ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast hy6
  have hfyhi : ⌊y⌋₊ < 7 := (Nat.floor_lt hy0).mpr (by exact_mod_cast hy7)
  have h2 := floor_div_bounds hy0 (k := 2) (by norm_num)
  have h3 := floor_div_bounds hy0 (k := 3) (by norm_num)
  have h5 := floor_div_bounds hy0 (k := 5) (by norm_num)
  push_cast at h2 h3 h5
  have h30 : ⌊y / 30⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have heq : ⌊y⌋₊ = ⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ := by omega
  rw [E_nu_expand, h30, heq]
  push_cast
  ring

lemma E_nu_eq_one_eleven_twelve (y : ℝ) (hy11 : 11 ≤ y) (hy12 : y < 12) :
    E ν y = 1 := by
  have hy0 : 0 ≤ y := by linarith
  have hfylo : 11 ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast hy11
  have hfyhi : ⌊y⌋₊ < 12 := (Nat.floor_lt hy0).mpr (by exact_mod_cast hy12)
  have h2 := floor_div_bounds hy0 (k := 2) (by norm_num)
  have h3 := floor_div_bounds hy0 (k := 3) (by norm_num)
  have h5 := floor_div_bounds hy0 (k := 5) (by norm_num)
  push_cast at h2 h3 h5
  have h30 : ⌊y / 30⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have heq : ⌊y⌋₊ = ⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ + 1 := by omega
  rw [E_nu_expand, h30, heq]
  push_cast
  ring

/-- Both disjoint zero windows contribute to `ψ(x) - U(x)`. -/
theorem psi_two_increments_le_psi_sub_U (x : ℝ) (hx : 0 < x) :
    (ψ (x / 6) - ψ (x / 7)) + (ψ (x / 24) - ψ (x / 29)) ≤ ψ x - U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let A : Finset ℕ := Ioc ⌊x / 7⌋₊ ⌊x / 6⌋₊
  let B : Finset ℕ := Ioc ⌊x / 29⌋₊ ⌊x / 24⌋₊
  have hfloor6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hfloor7 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
  have hfloor24 : ⌊x / 24⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [A, B, mem_Ioc] at hnA hnB
    omega
  have hsub : A ∪ B ⊆ S := by
    intro n hn
    simp only [mem_union, A, B, S, mem_Ioc] at hn ⊢
    rcases hn with hn | hn <;> omega
  have hE (n : ℕ) (hn : n ∈ A ∪ B) : E ν (x / n) = 0 := by
    simp only [mem_union, A, B, mem_Ioc] at hn
    rcases hn with hn | hn
    · have h := scaled_mem hx (a := (6 : ℝ)) (b := (7 : ℝ))
        (by norm_num) (by norm_num) hn.1 hn.2
      exact E_nu_eq_zero_six_seven _ h.1 h.2
    · have h := scaled_mem hx (a := (24 : ℝ)) (b := (29 : ℝ))
        (by norm_num) (by norm_num) hn.1 hn.2
      exact E_nu_eq_zero_twentyfour_twentynine _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show x / 7 ≤ x / 6 by linarith),
      PsiIntervals.psi_sub_eq_sum (show x / 29 ≤ x / 24 by linarith)]
  change (∑ n ∈ A, Λ n) + (∑ n ∈ B, Λ n) ≤ ψ x - U x
  rw [← Finset.sum_union hdisj]
  calc
    ∑ n ∈ A ∪ B, Λ n = ∑ n ∈ A ∪ B, Λ n * (1 - E ν (x / n)) := by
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

/-- All three disjoint one windows contribute to the same transform. -/
theorem psi_three_increments_le_U (x : ℝ) (hx : 0 < x) :
    (ψ x - ψ (x / 6)) + (ψ (x / 7) - ψ (x / 10)) +
      (ψ (x / 11) - ψ (x / 12)) ≤ U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let A : Finset ℕ := Ioc ⌊x / 6⌋₊ ⌊x⌋₊
  let B : Finset ℕ := Ioc ⌊x / 10⌋₊ ⌊x / 7⌋₊
  let C : Finset ℕ := Ioc ⌊x / 12⌋₊ ⌊x / 11⌋₊
  have hfloor11 : ⌊x / 11⌋₊ ≤ ⌊x / 10⌋₊ := Nat.floor_mono (by linarith)
  have hfloor10 : ⌊x / 10⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
  have hfloor7 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
  have hfloor6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hdisjAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [A, B, mem_Ioc] at hnA hnB
    omega
  have hdisjABC : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro n hnAB hnC
    simp only [mem_union, A, B, C, mem_Ioc] at hnAB hnC
    rcases hnAB with hnA | hnB <;> omega
  have hsub : (A ∪ B) ∪ C ⊆ S := by
    intro n hn
    simp only [mem_union, A, B, C, S, mem_Ioc] at hn ⊢
    rcases hn with (hn | hn) | hn <;> omega
  have hE (n : ℕ) (hn : n ∈ (A ∪ B) ∪ C) : E ν (x / n) = 1 := by
    simp only [mem_union, A, B, C, mem_Ioc] at hn
    rcases hn with (hn | hn) | hn
    · apply E_nu_eq_one
      simp only [Set.mem_Ico]
      exact scaled_mem hx (a := (1 : ℝ)) (b := (6 : ℝ)) (by norm_num) (by norm_num)
        (by simpa using hn.1) (by simpa using hn.2)
    · have h := scaled_mem hx (a := (7 : ℝ)) (b := (10 : ℝ))
        (by norm_num) (by norm_num) hn.1 hn.2
      exact E_nu_eq_one_seven_ten _ h.1 h.2
    · have h := scaled_mem hx (a := (11 : ℝ)) (b := (12 : ℝ))
        (by norm_num) (by norm_num) hn.1 hn.2
      exact E_nu_eq_one_eleven_twelve _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show x / 6 ≤ x by linarith),
      PsiIntervals.psi_sub_eq_sum (show x / 10 ≤ x / 7 by linarith),
      PsiIntervals.psi_sub_eq_sum (show x / 12 ≤ x / 11 by linarith)]
  change ((∑ n ∈ A, Λ n) + (∑ n ∈ B, Λ n)) + (∑ n ∈ C, Λ n) ≤ U x
  rw [← Finset.sum_union hdisjAB, ← Finset.sum_union hdisjABC, hU]
  calc
    ∑ n ∈ (A ∪ B) ∪ C, Λ n = ∑ n ∈ (A ∪ B) ∪ C, Λ n * E ν (x / n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hE n hn, mul_one]
    _ ≤ ∑ n ∈ S, Λ n * E ν (x / n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      exact mul_nonneg vonMangoldt_nonneg
        (E_nu_bound _ (div_nonneg hx.le (by positivity))).1

#print axioms E_nu_eq_zero_six_seven
#print axioms E_nu_eq_one_eleven_twelve
#print axioms psi_two_increments_le_psi_sub_U
#print axioms psi_three_increments_le_U

end BoseSharperChebyshev
