import Submission.PsiIntervals

/-!
# A refinement of the elementary Chebyshev interval bound

The finite-difference weight already used in `ChebyshevAux` is one not only on
`[1,6)` but also on `[7,10)`. Accounting for this extra interval can improve
its upper estimate for `ψ`, without assuming PNT or a prime-gap theorem.
-/

open Filter Finset Real Topology Asymptotics
open ArithmeticFunction hiding log
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux

/- The existing Submission.ChebyshevAux keeps these two elementary lemmas
private. We reproduce their original proofs here, unchanged, so downstream
certificates can use their public names without changing the existing file.
Copyright (c) 2026 Junqi Liu, Jujian Zhang. All rights reserved.
Released under the Apache 2.0 license; see LICENSE. Authors: Junqi Liu,
Jujian Zhang. Adapted from LeanPool/Zeta3Irrational/Chebyshev.lean. -/
namespace LeanPool.Zeta3Irrational.ChebyshevAux

open _root_.Finsupp

lemma E_nu_expand (y : ℝ) :
    E ν y = ⌊y⌋₊ - ⌊y / 2⌋₊ - ⌊y / 3⌋₊ - ⌊y / 5⌋₊ + ⌊y / 30⌋₊ := by
  rw [E, ν, sum_add_index' (by grind) (by grind)]
  grind [sum_single_index, sum_sub_index]

lemma floor_div_bounds {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    k * ⌊y / k⌋₊ ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ < k * ⌊y / k⌋₊ + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdivnn : 0 ≤ y / k := div_nonneg hy hk'.le
  refine ⟨Nat.le_floor ?_, ?_⟩
  · push_cast
    have := Nat.floor_le hdivnn
    calc ((k : ℝ) * ⌊y / k⌋₊) = k * (y / k) - k * (y / k - ⌊y / k⌋₊) := by ring
      _ ≤ k * (y / k) := by nlinarith [Nat.floor_le hdivnn]
      _ = y := mul_div_cancel₀ _ hk'.ne'
  · have hlt : y / k < ⌊y / k⌋₊ + 1 := Nat.lt_floor_add_one (y / k)
    have hy_lt : y < (k : ℝ) * (⌊y / k⌋₊ + 1) := by linarith [(div_lt_iff₀ hk').mp hlt]
    have : (⌊y⌋₊ : ℝ) < (k : ℝ) * (⌊y / k⌋₊ + 1) := (Nat.floor_le hy).trans_lt hy_lt
    exact_mod_cast this


end LeanPool.Zeta3Irrational.ChebyshevAux

namespace BoseRefinedChebyshev

/-- The same finite-difference weight equals one on a second window. -/
lemma E_nu_eq_one_seven_ten (y : ℝ) (hy7 : 7 ≤ y) (hy10 : y < 10) :
    E ν y = 1 := by
  have hy0 : 0 ≤ y := by linarith
  have hfylo : 7 ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast hy7
  have hfyhi : ⌊y⌋₊ < 10 := (Nat.floor_lt (by positivity : 0 ≤ y)).mpr (by exact_mod_cast hy10)
  have h2 := floor_div_bounds hy0 (k := 2) (by norm_num)
  have h3 := floor_div_bounds hy0 (k := 3) (by norm_num)
  have h5 := floor_div_bounds hy0 (k := 5) (by norm_num)
  push_cast at h2 h3 h5
  have h30 : ⌊y / 30⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have heq : ⌊y⌋₊ = ⌊y / 2⌋₊ + ⌊y / 3⌋₊ + ⌊y / 5⌋₊ + 1 := by omega
  rw [E_nu_expand, h30, heq]
  push_cast
  ring

/-- A scaled natural interval is mapped into a given interval by `n ↦ x/n`. -/
lemma scaled_mem {x a b : ℝ} {n : ℕ} (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b)
    (hlo : ⌊x / b⌋₊ < n) (hhi : n ≤ ⌊x / a⌋₊) :
    a ≤ x / n ∧ x / n < b := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hupper : (n : ℝ) ≤ x / a := (Nat.le_floor_iff (by positivity)).mp hhi
  have hlower : x / b < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hlo
  constructor
  · apply (le_div_iff₀ hn).2
    have h := (le_div_iff₀ ha).1 hupper
    nlinarith
  · apply (div_lt_iff₀ hn).2
    have h := (div_lt_iff₀ hb).1 hlower
    nlinarith

/-- The two disjoint windows where the weight is one both contribute to `U`. -/
theorem psi_two_increments_le_U (x : ℝ) (hx : 0 < x) :
    (ψ x - ψ (x / 6)) + (ψ (x / 7) - ψ (x / 10)) ≤ U x := by
  classical
  let S : Finset ℕ := Ioc 0 ⌊x⌋₊
  let A : Finset ℕ := Ioc ⌊x / 6⌋₊ ⌊x⌋₊
  let B : Finset ℕ := Ioc ⌊x / 10⌋₊ ⌊x / 7⌋₊
  have hfloor7 : ⌊x / 7⌋₊ ≤ ⌊x / 6⌋₊ := Nat.floor_mono (by linarith)
  have hfloor10 : ⌊x / 10⌋₊ ≤ ⌊x / 7⌋₊ := Nat.floor_mono (by linarith)
  have hfloor6 : ⌊x / 6⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hnA hnB
    simp only [A, B, mem_Ioc] at hnA hnB
    omega
  have hsub : A ∪ B ⊆ S := by
    intro n hn
    simp only [mem_union, A, B, S, mem_Ioc] at hn ⊢
    rcases hn with hn | hn <;> omega
  have hE (n : ℕ) (hn : n ∈ A ∪ B) : E ν (x / n) = 1 := by
    simp only [mem_union, A, B, mem_Ioc] at hn
    rcases hn with hn | hn
    · apply E_nu_eq_one
      simp only [Set.mem_Ico]
      have h := scaled_mem hx (a := (1 : ℝ)) (b := (6 : ℝ)) (by norm_num) (by norm_num)
        (by simpa using hn.1) (by simpa using hn.2)
      exact h
    · have h := scaled_mem hx (a := (7 : ℝ)) (b := (10 : ℝ)) (by norm_num) (by norm_num)
        hn.1 hn.2
      exact E_nu_eq_one_seven_ten _ h.1 h.2
  have hU : U x = ∑ n ∈ S, Λ n * E ν (x / n) := by
    unfold U
    rw [T.weighted_eq_sum]
    congr 1
  rw [PsiIntervals.psi_sub_eq_sum (show x / 6 ≤ x by linarith),
      PsiIntervals.psi_sub_eq_sum (show x / 10 ≤ x / 7 by linarith)]
  change (∑ n ∈ A, Λ n) + (∑ n ∈ B, Λ n) ≤ U x
  rw [← Finset.sum_union hdisj, hU]
  calc
    ∑ n ∈ A ∪ B, Λ n = ∑ n ∈ A ∪ B, Λ n * E ν (x / n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hE n hn, mul_one]
    _ ≤ ∑ n ∈ S, Λ n * E ν (x / n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      exact mul_nonneg vonMangoldt_nonneg
        (E_nu_bound _ (div_nonneg hx.le (by positivity))).1

/-- The factorial transform has linear main term `a*x` and sublinear error. -/
theorem eventually_U_upper (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, U x ≤ (a + η) * x := by
  have hlog : (fun x : ℝ => 5 * log x - 5) =o[atTop] (id : ℝ → ℝ) := by
    simpa using (Real.isLittleO_log_id_atTop.const_mul_left (5 : ℝ)).sub
      (isLittleO_const_id_atTop (5 : ℝ))
  have hsmall := hlog.bound (c := η) hη
  filter_upwards [hsmall, eventually_ge_atTop (30 : ℝ)] with x hsmall hx
  have hxpos : 0 < x := by linarith
  have hs : |5 * log x - 5| ≤ η * x := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hxpos] using hsmall
  have hb := U_bound x hx
  have h1 := (le_abs_self (U x - a * x)).trans hb
  have h2 := (le_abs_self (5 * log x - 5)).trans hs
  nlinarith

/-- An eventual upper coefficient, with arbitrary positive additive error. -/
def PsiUpper (b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop, ψ x ≤ (b * a + η) * x

/-- The two-window identity turns any eventual upper coefficient `b` into
`1 + 4b/15 - 1/7`. The lower bound in the subtracted term is unconditional. -/
theorem upper_bootstrap {b : ℝ} (hupper : PsiUpper b) :
    PsiUpper (1 + (4/15 : ℝ) * b - 1/7) := by
  intro η hη
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h6 : Tendsto (fun x : ℝ => x / 6) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/6 by norm_num))
  have h7 : Tendsto (fun x : ℝ => x / 7) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/7 by norm_num))
  have h10 : Tendsto (fun x : ℝ => x / 10) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/10 by norm_num))
  filter_upwards [eventually_U_upper δ hδ,
    h6.eventually (hupper δ hδ), h10.eventually (hupper δ hδ),
    h7.eventually (BoseChebyshev.eventually_theta_lower δ hδ),
    eventually_ge_atTop (1 : ℝ)] with x hU hψ6 hψ10 hθ7 hx
  have hxpos : 0 < x := by linarith
  have hψ7 : (a - δ) * (x / 7) ≤ ψ (x / 7) :=
    hθ7.trans (Chebyshev.theta_le_psi (x / 7))
  have hinc := psi_two_increments_le_U x hxpos
  have hδx : 0 ≤ δ * x := mul_nonneg hδ.le hxpos.le
  dsimp [δ] at *
  nlinarith

/-- Two applications of the elementary bootstrap give an explicit new
unconditional upper coefficient. -/
theorem psi_upper_two_steps : PsiUpper (3074/2625 : ℝ) := by
  have h0 : PsiUpper (6/5 : ℝ) := by
    intro η hη
    exact BoseChebyshev.eventually_psi_upper η hη
  have h1 := upper_bootstrap h0
  have h2 := upper_bootstrap h1
  convert h2 using 1 <;> norm_num

/-- An unconditional prime-in-relative-interval result, stronger than the
original `5/6` consequence. The allowed left endpoint remains bounded away
from one; this is not a proof of relative prime gaps. -/
theorem eventually_prime_near (c : ℝ) (hc : 0 < c) (hc0 : c < 2625/3074) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c*x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let G := a - (3074/2625 : ℝ) * a * c
  have hG : 0 < G := by
    dsimp [G]
    have hp : 0 < a * ((2625/3074 : ℝ) - c) :=
      mul_pos BoseChebyshev.a_pos (by linarith)
    nlinarith
  let η := G / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hcoeff : ((3074/2625 : ℝ) * a + η) * c < a - η := by
    have hfac : 0 < G * (3 - c) / 4 := by
      apply div_pos (mul_pos hG (by linarith)) (by norm_num)
    have hid : (a - η) - (((3074/2625 : ℝ) * a + η) * c) = G * (3 - c) / 4 := by
      dsimp [η, G]
      ring
    linarith
  have hcx : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hlo := BoseChebyshev.eventually_theta_lower η hη
  have hup := hcx.eventually (psi_upper_two_steps η hη)
  filter_upwards [hlo, hup, eventually_ge_atTop (1 : ℝ)] with x hlo hup hx
  have hxpos : 0 < x := by linarith
  have hcx_le : c*x ≤ x := by nlinarith
  have hcst := mul_lt_mul_of_pos_right hcoeff hxpos
  have htheta : θ (c*x) < θ x := by
    have := Chebyshev.theta_le_psi (c*x)
    nlinarith
  by_contra h
  have hno : ∀ p : ℕ, p.Prime → c*x < (p : ℝ) → (p : ℝ) ≤ x → False := by
    intro p hp hlow hhigh
    exact h ⟨p, hp, hlow, hhigh⟩
  have heq := BosePrimeGap.theta_eq_of_no_prime hcx_le hno
  linarith

/-- Every constant below the new explicit ratio is eventually beaten by the
normalized extremal function. -/
theorem eventually_ratio_gt {r : ℕ} (hr : 2 ≤ r) (c : ℝ)
    (hc : 0 < c) (hc0 : c < 2625/3074) :
    ∀ᶠ N : ℕ in atTop, c < (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N := by
  have hr0 : r ≠ 0 := by omega
  have hroot := BoseAsymptotic.scale_tendsto r (by omega)
  filter_upwards [hroot.eventually (eventually_prime_near c hc hc0),
    eventually_ge_atTop 1] with N hN hNpos
  obtain ⟨p, hp, hlo, hup⟩ := hN
  have hp_powR : (p : ℝ)^r ≤ (N : ℝ) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (p : ℝ) by positivity) hup r
    simpa only [BoseAsymptotic.scale_pow r N hr0] using h
  have hp_pow : p^r ≤ N := by exact_mod_cast hp_powR
  have hp_sub : p^r - 1 ≤ N := by omega
  have hp_f : p ≤ Erdos241.f N r := BoseBound.bose_chowla_le_of_pow_le hp.isPrimePow hr hp_sub
  apply (lt_div_iff₀ (BoseAsymptotic.scale_pos (r := r) (by omega))).2
  exact hlo.trans_le (by exact_mod_cast hp_f)

/-- Unconditional and kernel-checked improvement of the previous `5/6`
liminf estimate, for every fixed `r ≥ 2`. -/
theorem liminf_ratio_ge_2625_div_3074 {r : ℕ} (hr : 2 ≤ r) :
    (2625 / 3074 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hhalf : (1/2 : ℝ) ≤ L := BoseCounting.liminf_ratio_ge_half hr
  have hupper := BoseCounting.eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  by_contra h
  have hL : L < 2625/3074 := lt_of_not_ge h
  let c := (L + 2625/3074) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc0 : c < 2625/3074 := by dsimp [c]; linarith
  have he := (eventually_ratio_gt hr c hc hc0).mono fun _ h => h.le
  have hb : c ≤ L := le_liminf_of_le hco he
  dsimp [c] at hb
  linarith

/-- The new lower bound specialized to the exact triple normalization. -/
theorem triple_liminf_ge_2625_div_3074 :
    (2625 / 3074 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using
    (liminf_ratio_ge_2625_div_3074 (r := 3) (by decide))

#print axioms E_nu_eq_one_seven_ten
#print axioms scaled_mem
#print axioms psi_two_increments_le_U
#print axioms eventually_U_upper
#print axioms upper_bootstrap
#print axioms psi_upper_two_steps
#print axioms eventually_prime_near
#print axioms eventually_ratio_gt
#print axioms liminf_ratio_ge_2625_div_3074
#print axioms triple_liminf_ge_2625_div_3074

end BoseRefinedChebyshev
