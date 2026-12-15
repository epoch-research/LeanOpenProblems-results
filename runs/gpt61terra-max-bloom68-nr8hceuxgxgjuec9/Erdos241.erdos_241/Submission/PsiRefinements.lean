import Submission.BoseLimitBootstrap

/-!
# A zero window in the Chebyshev weight

On `[24,29)` the finite-difference weight vanishes. Therefore the complement
`ψ - U` contains the whole `ψ` increment from `x/29` to `x/24`. This gives
another unconditional relation between the real liminf and limsup of `ψ(x)/x`.
-/

open Filter Finset Real Topology Asymptotics
open ArithmeticFunction hiding log
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev

namespace PsiRefinements

/-- A window where the finite-difference weight is zero. -/
lemma E_nu_eq_zero_twentyfour_twentynine (y : ℝ) (hy24 : 24 ≤ y) (hy29 : y < 29) :
    E ν y = 0 := by
  have hy0 : 0 ≤ y := by linarith
  have hfylo : 24 ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast hy24
  have hfyhi : ⌊y⌋₊ < 29 := (Nat.floor_lt hy0).mpr (by exact_mod_cast hy29)
  have h2 := floor_div_bounds hy0 (k := 2) (by norm_num)
  have h3 := floor_div_bounds hy0 (k := 3) (by norm_num)
  have h5 := floor_div_bounds hy0 (k := 5) (by norm_num)
  push_cast at h2 h3 h5
  have h30 : ⌊y / 30⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have heq : ⌊y⌋₊ = ⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ := by omega
  rw [E_nu_expand, h30, heq]
  push_cast
  ring

/-- The complement of `U` contains a whole second `ψ` increment. -/
theorem psi_increment_le_psi_sub_U (x : ℝ) (hx : 0 < x) :
    ψ (x / 24) - ψ (x / 29) ≤ ψ x - U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let B : Finset ℕ := Ioc ⌊x / 29⌋₊ ⌊x / 24⌋₊
  have hfloor24 : ⌊x / 24⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hsub : B ⊆ S := by
    intro n hn
    simp only [B, S, mem_Ioc] at hn ⊢
    omega
  have hE (n : ℕ) (hn : n ∈ B) : E ν (x / n) = 0 := by
    have hn' := Finset.mem_Ioc.mp hn
    have h := scaled_mem hx (a := (24 : ℝ)) (b := (29 : ℝ))
      (by norm_num) (by norm_num) hn'.1 hn'.2
    exact E_nu_eq_zero_twentyfour_twentynine _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show x / 29 ≤ x / 24 by linarith)]
  change (∑ n ∈ B, Λ n) ≤ ψ x - U x
  calc
    ∑ n ∈ B, Λ n = ∑ n ∈ B, Λ n * (1 - E ν (x / n)) := by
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

/-- The `U(x) ~ a*x` estimate in its lower-bound form. -/
theorem eventually_U_lower (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (a - η) * x ≤ U x := by
  have hlog : (fun x : ℝ => 5 * log x - 5) =o[atTop] (id : ℝ → ℝ) := by
    simpa using (Real.isLittleO_log_id_atTop.const_mul_left (5 : ℝ)).sub
      (isLittleO_const_id_atTop (5 : ℝ))
  have hsmall := hlog.bound (c := η) hη
  filter_upwards [hsmall, eventually_ge_atTop (30 : ℝ)] with x hsmall hx
  have hxpos : 0 < x := by linarith
  have hs : |5 * log x - 5| ≤ η * x := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hxpos] using hsmall
  have hb := U_bound x hx
  have h1 := (neg_le_abs (U x - a * x)).trans hb
  have h2 := (le_abs_self (5 * log x - 5)).trans hs
  nlinarith

#print axioms E_nu_eq_zero_twentyfour_twentynine
#print axioms psi_increment_le_psi_sub_U
#print axioms eventually_U_lower

end PsiRefinements
