import FormalConjecturesUtil
import Submission.Linear
import Submission.General
import Submission.Quadratic
import Submission.ModRootAsymptotics

/-!
# Erdős Problem 975 — General-Degree Divisor Bounds, Lower Asymptotic, and Range-II Equivalence

This module establishes three unconditional results valid across arbitrary polynomial degrees:
1. `exists_sigma_zero_le_rpow`: the classical sub-polynomial divisor bound
   `∀ ε > 0, ∃ C ≥ 1, ∀ m ≥ 1, (σ 0 m : ℝ) ≤ C * (m : ℝ) ^ ε`, proved with an explicit closed-form
   constant via prime-power factorization and Bernoulli's inequality.
2. `erdos_975_lower_bound_of_two_le_natDegree`: the unconditional Erdős–Nagell lower bound of exact
   order `x log x` (`liminf ≥ 2 α_f > 0`) for every irreducible `f : ℤ[X]` of degree `g ≥ 2`
   eventually `≥ 1`.
3. `erdos_975_iff_rangeII_tendsto`: for every irreducible `f : ℤ[X]` of degree `g ≥ 3` eventually
   `≥ 1` with modular root density `α > 0`, the full Erdős 975 asymptotic
   `(∑_{n ≤ ⌊x⌋₊} σ 0 ⌊f(n)⌋₊) / (x log x) → g * α` holds **if and only if** the Range-II divisor
   sum (`⌊x / log x⌋₊ / 2 < d ≤ √⌊f(n)⌋₊` over `⌊x ^ (3/4)⌋₊ < n ≤ ⌊x⌋₊`) divided by `x log x`
   converges to `(g / 2 - 1) * α`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Finset Topology

namespace Erdos975

/- Section 1: Explicit sub-polynomial divisor bound `σ_0(m) ≤ C_ε m^ε` -/

private theorem nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    omega

/-- Explicit sub-polynomial divisor bound: for every `ε > 0`, there exists `C ≥ 1` such that
`(σ 0 m : ℝ) ≤ C * (m : ℝ) ^ ε` for all `m ≥ 1`. -/
theorem exists_sigma_zero_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → (σ 0 m : ℝ) ≤ C * (m : ℝ) ^ ε := by
  let r₂ : ℝ := (2 : ℝ) ^ ε
  have hr₂_gt1 : 1 < r₂ := Real.one_lt_rpow (by norm_num) hε
  have hδ_pos : 0 < r₂ - 1 := sub_pos.mpr hr₂_gt1
  let C₁ : ℝ := 1 / (r₂ - 1) + 1
  have hC₁_ge1 : 1 ≤ C₁ := by
    have : 0 ≤ 1 / (r₂ - 1) := by positivity
    dsimp [C₁]; linarith
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 2
  let C : ℝ := C₁ ^ P₀
  refine ⟨C, one_le_pow₀ hC₁_ge1, ?_⟩
  intro m hm1
  have hm_ne : m ≠ 0 := by omega
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm_ne, Nat.cast_prod]
  -- Factor `(m : ℝ) ^ ε` over `p ∈ m.primeFactors`
  have hm_prod : (∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hm_ne
  have hrpow_prod :
      (m : ℝ) ^ ε = ∏ p ∈ m.primeFactors, (((p ^ m.factorization p : ℕ) : ℝ)) ^ ε := by
    rw [← hm_prod]
    exact (Real.finsetProd_rpow m.primeFactors
      (fun p ↦ ((p ^ m.factorization p : ℕ) : ℝ)) (fun _ _ ↦ by positivity) ε).symm
  rw [hrpow_prod]
  -- Split `m.primeFactors` into `p < P₀` and `P₀ ≤ p`
  have hfactor_le : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < P₀ then C₁ else 1) * (((p ^ m.factorization p : ℕ) : ℝ)) ^ ε := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    set k : ℕ := m.factorization p
    have hrpow_pk : (((p ^ k : ℕ) : ℝ)) ^ ε = ((p : ℝ) ^ ε) ^ k := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hrpow_pk]
    by_cases hp_lt : p < P₀
    · rw [if_pos hp_lt]
      have hrp_ge : r₂ ≤ (p : ℝ) ^ ε :=
        Real.rpow_le_rpow (by norm_num) hp2 hε.le
      have hbern : 1 + (k : ℝ) * (r₂ - 1) ≤ r₂ ^ k := by
        have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r₂ - 1) k
        simpa [add_sub_cancel] using h1
      have hr2_le_rp : r₂ ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
        pow_le_pow_left₀ (by positivity) hrp_ge k
      have hk_le : (k : ℝ) ≤ ((p : ℝ) ^ ε) ^ k / (r₂ - 1) := by
        rw [le_div_iff₀ hδ_pos]
        linarith
      have h1_le : (1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ k :=
        one_le_pow₀ (by linarith)
      calc
        ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        _ ≤ ((p : ℝ) ^ ε) ^ k / (r₂ - 1) + ((p : ℝ) ^ ε) ^ k := add_le_add hk_le h1_le
        _ = C₁ * ((p : ℝ) ^ ε) ^ k := by dsimp [C₁]; ring
    · rw [if_neg hp_lt, one_mul]
      have hp_ge_P0 : P₀ ≤ p := not_lt.mp hp_lt
      have hp_ge_2inv : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hceil : (2 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
        have hp_cast : (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (by dsimp [P₀] at hp_ge_P0; omega : Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p)
        linarith
      have hrp_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge_2inv hε.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
        exact h1
      have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_succ_le_two_pow k
      exact le_trans h2k (pow_le_pow_left₀ (by norm_num) hrp_ge2 k)
  calc
    ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ m.primeFactors,
            ((if p < P₀ then C₁ else 1) * (((p ^ m.factorization p : ℕ) : ℝ)) ^ ε) := by
          refine Finset.prod_le_prod (fun _ _ ↦ by positivity) hfactor_le
    _ = (∏ p ∈ m.primeFactors, (if p < P₀ then C₁ else 1)) *
          ∏ p ∈ m.primeFactors, (((p ^ m.factorization p : ℕ) : ℝ)) ^ ε :=
          Finset.prod_mul_distrib
    _ ≤ C * ∏ p ∈ m.primeFactors, (((p ^ m.factorization p : ℕ) : ℝ)) ^ ε := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have hcard_le : #(m.primeFactors.filter (· < P₀)) ≤ P₀ := by
            have hsub : m.primeFactors.filter (· < P₀) ⊆ Finset.range P₀ := by
              intro p hp_f
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hp_f).2
            exact le_trans (Finset.card_le_card hsub) (by simp)
          exact pow_le_pow_right₀ hC₁_ge1 hcard_le

/- Section 2: Unconditional Erdős–Nagell lower bound for all degrees `g ≥ 2` -/

/-- **Unconditional Erdős–Nagell Lower Bound (`g ≥ 2`)**: for every irreducible `f : ℤ[X]` with
`2 ≤ f.natDegree` and `∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n`, there exists `α > 0` such that for every
`ε > 0`, eventually `(2 * α - ε) * (x * log x) ≤ ∑_{n ≤ ⌊x⌋₊} σ_0(⌊f(n)⌋₊)`. -/
theorem erdos_975_lower_bound_of_two_le_natDegree (f : ℤ[X]) (hf_deg2 : 2 ≤ f.natDegree)
    (hf_irr : Irreducible f) (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ α > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      (2 * α - ε) * (x * Real.log x) ≤ ∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) := by
  have hf_deg : f.natDegree ≠ 0 := by omega
  obtain ⟨α, hα_pos, hsum⟩ := tendsto_sum_modRootCount_div f hf_deg hf_irr
  refine ⟨α, hα_pos, ?_⟩
  intro ε hε
  have hlead_z : 1 ≤ f.leadingCoeff := leadingCoeff_pos_of_eventually_ge_one hf_deg hf_pos
  let A : ℕ := f.leadingCoeff.toNat
  have hA_pos : 1 ≤ A := by omega
  have hA_cast : (A : ℤ) = f.leadingCoeff := Int.toNat_of_nonneg (by omega)
  obtain ⟨N₀_raw, _, hN₀_raw⟩ := eval_two_sided_bounds hf_deg hlead_z
  let N₀ : ℕ := max N₀_raw 2
  have hf_lo : ∀ n : ℕ, N₀ ≤ n → 1 ≤ f.eval (n : ℤ) ∧ A * n ^ 2 ≤ 2 * ⌊f.eval (n : ℤ)⌋₊ := by
    intro n hn
    have hraw := hN₀_raw (n : ℤ) (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    rw [← hA_cast] at hraw
    have hpow_ge : n ^ 2 ≤ n ^ f.natDegree :=
      Nat.pow_le_pow_right (by omega) hf_deg2
    have hAn2 : (A : ℤ) * (n : ℤ) ^ 2 ≤ (A : ℤ) * (n : ℤ) ^ f.natDegree := by
      have hnat := Nat.mul_le_mul_left A hpow_ge
      exact_mod_cast hnat
    have heval_pos : 1 ≤ f.eval (n : ℤ) := by
      have h2_le : (2 : ℤ) ≤ (A : ℤ) * (n : ℤ) ^ 2 := by
        have : 2 ≤ A * n ^ 2 := by nlinarith
        exact_mod_cast this
      linarith [hraw.1, hAn2]
    have hm_cast : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) = f.eval (n : ℤ) :=
      cast_natFloor_int_of_nonneg (by omega)
    refine ⟨heval_pos, ?_⟩
    have hz : ((A * n ^ 2 : ℕ) : ℤ) ≤ ((2 * ⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) := by
      push_cast; rw [hm_cast]; linarith [hraw.1, hAn2]
    exact_mod_cast hz
  have hharm := tendsto_harmonic_of_tendsto_cesaro hsum
  obtain ⟨B₀, hB₀_pos, hR_le, _⟩ := modRoot_sum_and_harmonic_le f hsum
  have hW_lim := quadratic_lower_squeeze_tendsto f hB₀_pos hharm hR_le
  have hW_ev := (tendsto_order.mp hW_lim).1 (2 * α - ε) (by linarith)
  filter_upwards [hW_ev,
    (tendsto_atTop.mp tendsto_div_log_atTop) ((N₀ + 4 : ℕ) : ℝ),
    eventually_ge_atTop (3 : ℝ)] with x hxW hx_div hx3
  have hlog_ge1 : 1 ≤ Real.log x := by
    have := Real.exp_one_lt_d9
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_pos : 0 < Real.log x := by linarith
  have hxlog_pos : 0 < x * Real.log x := by positivity
  let N : ℕ := ⌊x⌋₊
  let L : ℕ := ⌊x / Real.log x⌋₊
  have hL_ge : N₀ + 4 ≤ L := Nat.le_floor hx_div
  have hLN : L ≤ N := Nat.floor_le_floor (div_le_self (by linarith) hlog_ge1)
  have hsub_Icc : Finset.Icc L N ⊆ Finset.Iic N := fun n hn ↦
    Finset.mem_Iic.mpr (Finset.mem_Icc.mp hn).2
  have hS_ge_Icc : ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) ≤
      ∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
  have hsqrt_lo : ∀ n ∈ Finset.Icc L N, L / 2 ≤ Nat.sqrt ⌊f.eval (n : ℤ)⌋₊ := by
    intro n hn
    have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
    have hfb := hf_lo n (by omega)
    refine Nat.le_sqrt.mpr ?_
    have h1 : 4 * (L / 2) ^ 2 ≤ L ^ 2 := by
      have hdiv : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
      calc 4 * (L / 2) ^ 2 = (2 * (L / 2)) ^ 2 := by ring
        _ ≤ L ^ 2 := Nat.pow_le_pow_left hdiv 2
    have h2 : L ^ 2 ≤ A * n ^ 2 := by
      have : n ^ 2 ≤ A * n ^ 2 := Nat.le_mul_of_pos_left _ hA_pos
      have : L ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hnL 2
      omega
    nlinarith [hfb.2]
  have hpos_LN : ∀ n ∈ Finset.Icc L N, 1 ≤ f.eval (n : ℤ) := fun n hn ↦
    (hf_lo n (by have := (Finset.mem_Icc.mp hn).1; omega)).1
  have hsmall_lo := sum_smallDivs_eval_lower f hLN hpos_LN hsqrt_lo
  have hsigma_lo :
      2 * (∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ)) -
          ((N + 1 - L : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
    have h1 :
        ∑ n ∈ Finset.Icc L N, (2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ)) ≤
          ∑ n ∈ Finset.Icc L N, ((σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) + 1) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hpos_m : 1 ≤ ⌊f.eval (n : ℤ)⌋₊ := Nat.le_floor (hpos_LN n hn)
      exact_mod_cast two_mul_smallDivs_le_sigma_zero_add_one hpos_m
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one] at h1
    linarith
  have hlen_lo : x - x / Real.log x - 2 ≤ ((N + 1 - L : ℕ) : ℝ) := by
    have hN_gt : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
    have hL_le : (L : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
    have hcast : ((N + 1 - L : ℕ) : ℝ) = (N : ℝ) + 1 - (L : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  have hlen_hi : ((N + 1 - L : ℕ) : ℝ) ≤ x := by
    have hsub_le : N + 1 - L ≤ N := by omega
    exact le_trans (by exact_mod_cast hsub_le) (Nat.floor_le (by linarith))
  have hH_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 (L / 2), (modRootCount f d : ℝ) / (d : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmul_lo := mul_le_mul_of_nonneg_right hlen_lo hH_nn
  have hW_mul :
      (2 * α - ε) * (x * Real.log x) <
        2 * (x - x / Real.log x - 2) *
            (∑ d ∈ Finset.Icc 1 (L / 2), (modRootCount f d : ℝ) / (d : ℝ)) -
          2 * (∑ d ∈ Finset.Icc 1 (L / 2), (modRootCount f d : ℝ)) - x :=
    (lt_div_iff₀ hxlog_pos).mp hxW
  linarith

/- Section 3: Exact Range-II equivalence for `f.natDegree ≥ 3` -/

/-- Range-II divisor count for `f` at scale `x`: counts divisors `d ∣ ⌊f(n)⌋₊` in the
super-linear window `⌊x / log x⌋₊ / 2 < d ≤ √⌊f(n)⌋₊` across `⌊x ^ (3 / 4)⌋₊ < n ≤ ⌊x⌋₊`. -/
noncomputable def rangeIISum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
    (#((Finset.Ioc (⌊x / Real.log x⌋₊ / 2) (Nat.sqrt ⌊f.eval (n : ℤ)⌋₊)).filter
      fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ)

/-- Initial-segment negligibility: using `σ_0(m) ≤ C_ε m^ε` with `ε = 1 / (8 * f.natDegree)`,
`(∑_{n ≤ ⌊x^(3/4)⌋₊} σ_0(⌊f(n)⌋₊)) / (x * log x) → 0` for every polynomial `f : ℤ[X]` with
`1 ≤ f.natDegree` and `1 ≤ f.leadingCoeff`. -/
theorem tendsto_init_rpow_three_quarters_div (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (hlead : 1 ≤ f.leadingCoeff) :
    Tendsto (fun x : ℝ ↦
      (∑ n ∈ Finset.Iic ⌊x ^ (3 / 4 : ℝ)⌋₊, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) / (x * Real.log x))
      atTop (𝓝 0) := by
  let g : ℕ := f.natDegree
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  let ε : ℝ := 1 / (8 * (g : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C_ε, hC_ε_ge1, hC_ε⟩ := exists_sigma_zero_le_rpow hε_pos
  let A : ℕ := f.leadingCoeff.toNat
  have hA_pos : 1 ≤ A := by omega
  have hA_cast : (A : ℤ) = f.leadingCoeff := Int.toNat_of_nonneg (by omega)
  obtain ⟨N₀_raw, _, hN₀_raw⟩ := eval_two_sided_bounds hf_deg hlead
  let N₀ : ℕ := max N₀_raw 1
  let C_0 : ℝ := ∑ n ∈ Finset.Ico 0 N₀, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
  have hC0_nn : 0 ≤ C_0 := Finset.sum_nonneg fun _ _ ↦ by positivity
  let K_const : ℝ := C_0 + 2 * C_ε * (((2 * A : ℕ) : ℝ)) ^ ε
  have hK_pos : 0 < K_const := by positivity
  -- Upper squeeze by `K_const * (Real.log x)⁻¹` (since `x^(3/4 + 3/32) ≤ x` for `x ≥ 1`!)
  have hup_zero : Tendsto (fun x : ℝ ↦ K_const * (Real.log x)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tendsto_inv_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  · filter_upwards [eventually_ge_atTop (max (3 : ℝ) (((N₀ + 2 : ℕ) : ℝ) ^ (4 / 3 : ℝ)))]
      with x hx_max
    have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_left _ _) hx_max
    have hx_N0 : ((N₀ + 2 : ℕ) : ℝ) ^ (4 / 3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx_max
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    let M : ℕ := ⌊x ^ (3 / 4 : ℝ)⌋₊
    have hM_ge1 : 1 ≤ M := by
      refine Nat.le_floor ?_
      exact_mod_cast Real.one_le_rpow (by linarith : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    -- Split `Finset.Iic M ⊆ Finset.Ico 0 N₀ ∪ Finset.Icc N₀ M`
    have hcover : Finset.Iic M ⊆ Finset.Ico 0 N₀ ∪ Finset.Icc N₀ M := by
      intro n hn
      simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
      omega
    have hsplit : ∑ n ∈ Finset.Iic M, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤
        C_0 + ∑ n ∈ Finset.Icc N₀ M, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hcover
        (f := fun n : ℕ ↦ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) (fun _ _ _ ↦ by positivity)
      have hu := Finset.sum_union_inter (s₁ := Finset.Ico 0 N₀) (s₂ := Finset.Icc N₀ M)
        (f := fun n : ℕ ↦ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ))
      have hi : 0 ≤ ∑ n ∈ Finset.Ico 0 N₀ ∩ Finset.Icc N₀ M, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      dsimp only [C_0]
      linarith
    -- For each `n ∈ Finset.Icc N₀ M`, `(σ 0 ⌊f(n)⌋₊ : ℝ) ≤ C_ε * (2 * A)^ε * x^(3/32)`
    have hterm_le : ∀ n ∈ Finset.Icc N₀ M,
        (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤
          C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ) := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn0, hnM⟩
      by_cases hm0 : ⌊f.eval (n : ℤ)⌋₊ = 0
      · rw [hm0, ArithmeticFunction.map_zero, Nat.cast_zero]
        positivity
      · have hm1 : 1 ≤ ⌊f.eval (n : ℤ)⌋₊ := Nat.pos_of_ne_zero hm0
        have hraw := hN₀_raw (n : ℤ) (by exact_mod_cast le_trans (le_max_left _ _) hn0)
        rw [← hA_cast] at hraw
        have hm_le_nat : ⌊f.eval (n : ℤ)⌋₊ ≤ 2 * A * n ^ g := by
          have hf_nn : 0 ≤ f.eval (n : ℤ) := by
            have : (0 : ℤ) ≤ (A : ℤ) * (n : ℤ) ^ f.natDegree := by positivity
            linarith [hraw.1]
          have hm_cast : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) = f.eval (n : ℤ) :=
            cast_natFloor_int_of_nonneg hf_nn
          have hz : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) ≤ ((2 * A * n ^ g : ℕ) : ℤ) := by
            push_cast; rw [hm_cast]; exact hraw.2
          exact_mod_cast hz
        have hn_le_x34 : (n : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
          le_trans (by exact_mod_cast hnM) (Nat.floor_le (by positivity))
        have hng_le : ((n ^ g : ℕ) : ℝ) ≤ x ^ ((3 / 4 : ℝ) * (g : ℝ)) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]
          calc
            (n : ℝ) ^ (g : ℝ) ≤ (x ^ (3 / 4 : ℝ)) ^ (g : ℝ) :=
              Real.rpow_le_rpow (by positivity) hn_le_x34 (by positivity)
            _ = x ^ ((3 / 4 : ℝ) * (g : ℝ)) := (Real.rpow_mul (by linarith) _ _).symm
        have hm_rpow : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℝ) ^ ε ≤
            (((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ) := by
          have h1 : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℝ) ≤
              ((2 * A : ℕ) : ℝ) * x ^ ((3 / 4 : ℝ) * (g : ℝ)) := by
            have hcast : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℝ) ≤
                ((2 * A : ℕ) : ℝ) * ((n ^ g : ℕ) : ℝ) := by exact_mod_cast hm_le_nat
            exact le_trans hcast (mul_le_mul_of_nonneg_left hng_le (by positivity))
          calc
            ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℝ) ^ ε
                ≤ (((2 * A : ℕ) : ℝ) * x ^ ((3 / 4 : ℝ) * (g : ℝ))) ^ ε :=
                  Real.rpow_le_rpow (by positivity) h1 hε_pos.le
            _ = (((2 * A : ℕ) : ℝ)) ^ ε * (x ^ ((3 / 4 : ℝ) * (g : ℝ))) ^ ε :=
                  Real.mul_rpow (by positivity) (by positivity)
            _ = (((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ) := by
                  rw [← Real.rpow_mul (by linarith)]
                  congr 2
                  dsimp [ε]
                  field_simp [hg_pos.ne']
                  ring
        calc
          (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
              ≤ C_ε * ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℝ) ^ ε := hC_ε _ hm1
          _ ≤ C_ε * ((((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ)) :=
                mul_le_mul_of_nonneg_left hm_rpow (by positivity)
          _ = C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ) := by ring
    have hsum_mid : ∑ n ∈ Finset.Icc N₀ M, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤
        2 * C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x := by
      have hcard_le : (#(Finset.Icc N₀ M) : ℝ) ≤ 2 * x ^ (3 / 4 : ℝ) := by
        rw [Nat.card_Icc]
        have h1 : ((M + 1 - N₀ : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le (M + 1) N₀
        have h2 : (M : ℝ) ≤ x ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
        have h3 : (1 : ℝ) ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        push_cast at h1 ⊢
        linarith
      have hx_pow : x ^ (3 / 4 : ℝ) * x ^ (3 / 32 : ℝ) ≤ x := by
        rw [← Real.rpow_add (by linarith)]
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
          (by norm_num : (3 / 4 : ℝ) + 3 / 32 ≤ 1)
      calc
        ∑ n ∈ Finset.Icc N₀ M, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
            ≤ ∑ _n ∈ Finset.Icc N₀ M,
                (C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ)) :=
              Finset.sum_le_sum hterm_le
        _ = (#(Finset.Icc N₀ M) : ℝ) *
              (C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * x ^ (3 / 4 : ℝ)) *
              (C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x ^ (3 / 32 : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (2 * C_ε * (((2 * A : ℕ) : ℝ)) ^ ε) *
              (x ^ (3 / 4 : ℝ) * x ^ (3 / 32 : ℝ)) := by ring
        _ ≤ 2 * C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x :=
              mul_le_mul_of_nonneg_left hx_pow (by positivity)
    have hnum_le : ∑ n ∈ Finset.Iic M, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤ K_const * x := by
      have hC0_x : C_0 ≤ C_0 * x := le_mul_of_one_le_right hC0_nn (by linarith)
      have hK_eq : K_const * x = C_0 * x + 2 * C_ε * (((2 * A : ℕ) : ℝ)) ^ ε * x := by
        dsimp [K_const]; ring
      linarith
    calc
      (∑ n ∈ Finset.Iic M, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) / (x * Real.log x)
          ≤ (K_const * x) / (x * Real.log x) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = K_const * (Real.log x)⁻¹ := by
            have hx_ne : x ≠ 0 := by linarith
            field_simp [hx_ne, hlog_pos.ne']

/-- Unconditional Range-I asymptotic on `Ioc ⌊x ^ (3 / 4)⌋₊ ⌊x⌋₊`: for `3 ≤ f.natDegree`,
the sum of divisors `1 ≤ d ≤ ⌊x / log x⌋₊ / 2` of `⌊f(n)⌋₊` across `⌊x^(3/4)⌋₊ < n ≤ ⌊x⌋₊`,
divided by `x * log x`, converges to the modular root density `α`. -/
theorem tendsto_rangeI_div_of_three_le_natDegree (f : ℤ[X]) (hf_deg3 : 3 ≤ f.natDegree)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) {α : ℝ}
    (hsum : Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (modRootCount f d : ℝ)) / (N : ℝ))
      atTop (𝓝 α)) :
    Tendsto (fun x : ℝ ↦
      (∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
        (#((Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2)).filter
          fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ)) / (x * Real.log x))
      atTop (𝓝 α) := by
  have hf_deg : f.natDegree ≠ 0 := by omega
  have hlead : 1 ≤ f.leadingCoeff := leadingCoeff_pos_of_eventually_ge_one hf_deg hf_pos
  obtain ⟨N₀_raw, _, hN₀_raw⟩ := eval_two_sided_bounds hf_deg hlead
  let N₀ : ℕ := max N₀_raw 2
  have hharm := tendsto_harmonic_of_tendsto_cesaro hsum
  obtain ⟨B₀, hB₀_pos, hR_le, _⟩ := modRoot_sum_and_harmonic_le f hsum
  let H_fn : ℕ → ℝ := fun D ↦ ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)
  let R_fn : ℕ → ℝ := fun D ↦ ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ)
  have hD_lo_atTop : Tendsto (fun x : ℝ ↦ ⌊x / Real.log x⌋₊ / 2) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [(tendsto_atTop.mp tendsto_div_log_atTop) ((2 * b + 2 : ℕ) : ℝ)] with x hx
    have hfl : 2 * b + 2 ≤ ⌊x / Real.log x⌋₊ := Nat.le_floor hx
    omega
  have hH_lo :
      Tendsto (fun x : ℝ ↦ H_fn (⌊x / Real.log x⌋₊ / 2) / Real.log x) atTop (𝓝 α) := by
    have hprod := (hharm.comp hD_lo_atTop).mul tendsto_log_half_floor_div_log_div_log
    have heq : ∀ᶠ x : ℝ in atTop,
        (H_fn (⌊x / Real.log x⌋₊ / 2) /
            Real.log (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ))) *
          (Real.log (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) / Real.log x) =
        H_fn (⌊x / Real.log x⌋₊ / 2) / Real.log x := by
      filter_upwards [(tendsto_atTop.mp hD_lo_atTop) 3] with x hx
      have hlog_ne : Real.log (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ≠ 0 := by
        refine (Real.log_pos ?_).ne'
        have : (3 : ℝ) ≤ ((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ) := by exact_mod_cast hx
        linarith
      field_simp [hlog_ne]
    simpa [mul_one] using Tendsto.congr' heq hprod
  have hR_zero :
      Tendsto (fun x : ℝ ↦ R_fn (⌊x / Real.log x⌋₊ / 2) / (x * Real.log x)) atTop (𝓝 0) := by
    have hup : Tendsto (fun x : ℝ ↦ B₀ * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_inv_log_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    · filter_upwards [(tendsto_atTop.mp hD_lo_atTop) 1,
        eventually_ge_atTop (3 : ℝ)] with x hxD hx3
      have hlog_ge1 : 1 ≤ Real.log x := by
        have := Real.exp_one_lt_d9
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith)
      have hlog_pos : 0 < Real.log x := by linarith
      have hD_le_x : (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ≤ x := by
        have h1 : (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ≤ (⌊x / Real.log x⌋₊ : ℝ) := by
          exact_mod_cast Nat.div_le_self _ 2
        have h2 : (⌊x / Real.log x⌋₊ : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
        have h3 : x / Real.log x ≤ x := div_le_self (by linarith) hlog_ge1
        linarith
      calc
        R_fn (⌊x / Real.log x⌋₊ / 2) / (x * Real.log x)
            ≤ (B₀ * (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ))) / (x * Real.log x) :=
              div_le_div_of_nonneg_right (hR_le _ hxD) (by positivity)
        _ ≤ (B₀ * x) / (x * Real.log x) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hD_le_x hB₀_pos.le) (by positivity)
        _ = B₀ * (Real.log x)⁻¹ := by
              have hx_ne : x ≠ 0 := by linarith
              field_simp [hx_ne, hlog_pos.ne']
  have hlen_tendsto :
      Tendsto (fun x : ℝ ↦ (((⌊x⌋₊ - ⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ)) / x) atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun x : ℝ ↦ 1 - x ^ (- (1 / 4 : ℝ)) - 2 * x⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (- (1 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 : Tendsto (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds (x := (2 : ℝ)) |>.mul tendsto_inv_atTop_zero
      simpa using (tendsto_const_nhds.sub h1).sub h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx16
      have hx_pos : 0 < x := by linarith
      have hx34_le : x ^ (3 / 4 : ℝ) ≤ x :=
        Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
      have hle_fl : ⌊x ^ (3 / 4 : ℝ)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hx34_le
      have hN_gt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      have hM_le : (⌊x ^ (3 / 4 : ℝ)⌋₊ : ℝ) ≤ x ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
      have hsub_ge : x - x ^ (3 / 4 : ℝ) - 2 ≤ (((⌊x⌋₊ - ⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hle_fl]
        linarith
      calc
        1 - x ^ (- (1 / 4 : ℝ)) - 2 * x⁻¹
            = (x - x ^ (3 / 4 : ℝ) - 2) / x := by
              have hpow : x * x ^ (- (1 / 4 : ℝ)) = x ^ (3 / 4 : ℝ) := by
                have h1 : x ^ (1 : ℝ) * x ^ (- (1 / 4 : ℝ)) = x ^ (3 / 4 : ℝ) := by
                  rw [← Real.rpow_add hx_pos]
                  norm_num
                rwa [Real.rpow_one] at h1
              field_simp [hx_pos.ne']
              linarith
        _ ≤ (((⌊x⌋₊ - ⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ)) / x :=
              div_le_div_of_nonneg_right hsub_ge hx_pos.le
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
      have hx_pos : 0 < x := by linarith
      have hle : (((⌊x⌋₊ - ⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ)) ≤ x :=
        le_trans (by exact_mod_cast Nat.sub_le ⌊x⌋₊ _) (Nat.floor_le hx_pos.le)
      exact (div_le_one hx_pos).mpr hle
  -- Squeeze the Range-I sum between `(len * H_fn D_lo - R_fn D_lo) / (x log x)` and `+ R_fn D_lo`
  have hmain_lim :
      Tendsto (fun x : ℝ ↦
        ((((⌊x⌋₊ - ⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ)) / x) *
          (H_fn (⌊x / Real.log x⌋₊ / 2) / Real.log x)) atTop (𝓝 α) := by
    simpa using hlen_tendsto.mul hH_lo
  have hlo_sq := hmain_lim.sub hR_zero
  have hhi_sq := hmain_lim.add hR_zero
  simp only [sub_zero, add_zero] at hlo_sq hhi_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_sq hhi_sq ?_ ?_
  · filter_upwards [(tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)))
      ((N₀ + 2 : ℕ) : ℝ), eventually_ge_atTop (16 : ℝ)] with x hx_rpow hx16
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    let M : ℕ := ⌊x ^ (3 / 4 : ℝ)⌋₊
    let N : ℕ := ⌊x⌋₊
    let D_lo : ℕ := ⌊x / Real.log x⌋₊ / 2
    have hM_ge : N₀ + 2 ≤ M := Nat.le_floor hx_rpow
    have hMN : M + 1 ≤ N := by
      have hx34_lt : x ^ (3 / 4 : ℝ) + 2 ≤ x := by
        have h16 : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
          have h16_eq : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [h16_eq]
          exact Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hprod : 2 * x ^ (3 / 4 : ℝ) ≤ x := by
          calc
            2 * x ^ (3 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
            _ = x := by rw [← Real.rpow_add (by linarith)]; norm_num
        linarith
      refine Nat.le_floor ?_
      have := Nat.floor_le (by positivity : 0 ≤ x ^ (3 / 4 : ℝ))
      push_cast
      linarith
    have hIoc_eq : Finset.Ioc M N = Finset.Icc (M + 1) N := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hswap :
        ∑ n ∈ Finset.Icc (M + 1) N,
            (#((Finset.Icc 1 D_lo).filter fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ) =
          ∑ d ∈ Finset.Icc 1 D_lo,
            (#((Finset.Icc (M + 1) N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
      have hdvd_eq : ∀ n ∈ Finset.Icc (M + 1) N, ∀ d : ℕ,
          (d ∣ ⌊f.eval (n : ℤ)⌋₊) ↔ ((d : ℤ) ∣ f.eval (n : ℤ)) := by
        intro n hn d
        have hn0 : N₀ ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hraw := hN₀_raw (n : ℤ) (by exact_mod_cast le_trans (le_max_left _ _) hn0)
        have hf_pos_n : 0 ≤ f.eval (n : ℤ) := by
          have : (0 : ℤ) ≤ f.leadingCoeff * (n : ℤ) ^ f.natDegree := by positivity
          linarith [hraw.1]
        rw [← Int.natCast_dvd_natCast, cast_natFloor_int_of_nonneg hf_pos_n]
      have hcongr :
          ∑ n ∈ Finset.Icc (M + 1) N,
              (#((Finset.Icc 1 D_lo).filter fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ) =
            ∑ n ∈ Finset.Icc (M + 1) N,
              (#((Finset.Icc 1 D_lo).filter fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        congr 2
        exact Finset.filter_congr fun d _ ↦ hdvd_eq n hn d
      rw [hcongr]
      norm_cast
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hlo_sum :
        ((N - M : ℕ) : ℝ) * H_fn D_lo - R_fn D_lo ≤
          ∑ d ∈ Finset.Icc 1 D_lo,
            (#((Finset.Icc (M + 1) N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
      have hlen_eq : N + 1 - (M + 1) = N - M := by omega
      calc
        ((N - M : ℕ) : ℝ) * H_fn D_lo - R_fn D_lo
            = ∑ d ∈ Finset.Icc 1 D_lo,
                ((((N + 1 - (M + 1) : ℕ) : ℝ) / (d : ℝ) - 1) * (modRootCount f d : ℝ)) := by
              rw [hlen_eq]
              dsimp only [H_fn, R_fn]
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              ring
        _ ≤ ∑ d ∈ Finset.Icc 1 D_lo,
              (#((Finset.Icc (M + 1) N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
              refine Finset.sum_le_sum fun d hd ↦ ?_
              exact (card_Icc_dvd_eval_bounds f (Finset.mem_Icc.mp hd).1 (by omega : M + 1 ≤ N)).1
    rw [hIoc_eq, hswap]
    have hrew_lhs :
        (((N - M : ℕ) : ℝ) / x) * (H_fn D_lo / Real.log x) - R_fn D_lo / (x * Real.log x) =
          (((N - M : ℕ) : ℝ) * H_fn D_lo - R_fn D_lo) / (x * Real.log x) := by
      have hx_ne : x ≠ 0 := by linarith
      field_simp [hx_ne, hlog_pos.ne']
    dsimp only [M, N, D_lo] at hrew_lhs hlo_sum ⊢
    rw [hrew_lhs]
    exact div_le_div_of_nonneg_right hlo_sum (by positivity)
  · filter_upwards [(tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)))
      ((N₀ + 2 : ℕ) : ℝ), eventually_ge_atTop (16 : ℝ)] with x hx_rpow hx16
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    let M : ℕ := ⌊x ^ (3 / 4 : ℝ)⌋₊
    let N : ℕ := ⌊x⌋₊
    let D_lo : ℕ := ⌊x / Real.log x⌋₊ / 2
    have hM_ge : N₀ + 2 ≤ M := Nat.le_floor hx_rpow
    have hMN : M + 1 ≤ N := by
      have h16 : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have h16_eq : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h16_eq]
        exact Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hx16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hprod : 2 * x ^ (3 / 4 : ℝ) ≤ x := by
        calc
          2 * x ^ (3 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h16 (by positivity)
          _ = x := by rw [← Real.rpow_add (by linarith)]; norm_num
      refine Nat.le_floor ?_
      have := Nat.floor_le (by positivity : 0 ≤ x ^ (3 / 4 : ℝ))
      push_cast
      linarith
    have hIoc_eq : Finset.Ioc M N = Finset.Icc (M + 1) N := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hswap :
        ∑ n ∈ Finset.Icc (M + 1) N,
            (#((Finset.Icc 1 D_lo).filter fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ) =
          ∑ d ∈ Finset.Icc 1 D_lo,
            (#((Finset.Icc (M + 1) N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
      have hdvd_eq : ∀ n ∈ Finset.Icc (M + 1) N, ∀ d : ℕ,
          (d ∣ ⌊f.eval (n : ℤ)⌋₊) ↔ ((d : ℤ) ∣ f.eval (n : ℤ)) := by
        intro n hn d
        have hn0 : N₀ ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hraw := hN₀_raw (n : ℤ) (by exact_mod_cast le_trans (le_max_left _ _) hn0)
        have hf_pos_n : 0 ≤ f.eval (n : ℤ) := by
          have : (0 : ℤ) ≤ f.leadingCoeff * (n : ℤ) ^ f.natDegree := by positivity
          linarith [hraw.1]
        rw [← Int.natCast_dvd_natCast, cast_natFloor_int_of_nonneg hf_pos_n]
      have hcongr :
          ∑ n ∈ Finset.Icc (M + 1) N,
              (#((Finset.Icc 1 D_lo).filter fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ) =
            ∑ n ∈ Finset.Icc (M + 1) N,
              (#((Finset.Icc 1 D_lo).filter fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        congr 2
        exact Finset.filter_congr fun d _ ↦ hdvd_eq n hn d
      rw [hcongr]
      norm_cast
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hhi_sum :
        ∑ d ∈ Finset.Icc 1 D_lo,
            (#((Finset.Icc (M + 1) N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) ≤
          ((N - M : ℕ) : ℝ) * H_fn D_lo + R_fn D_lo := by
      have hlen_eq : N + 1 - (M + 1) = N - M := by omega
      calc
        ∑ d ∈ Finset.Icc 1 D_lo,
            (#((Finset.Icc (M + 1) N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ)
            ≤ ∑ d ∈ Finset.Icc 1 D_lo,
                ((((N + 1 - (M + 1) : ℕ) : ℝ) / (d : ℝ) + 1) * (modRootCount f d : ℝ)) := by
              refine Finset.sum_le_sum fun d hd ↦ ?_
              exact (card_Icc_dvd_eval_bounds f (Finset.mem_Icc.mp hd).1 hMN).2
        _ = ((N - M : ℕ) : ℝ) * H_fn D_lo + R_fn D_lo := by
              rw [hlen_eq]
              dsimp only [H_fn, R_fn]
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              ring
    rw [hIoc_eq, hswap]
    have hrew_rhs :
        (((N - M : ℕ) : ℝ) / x) * (H_fn D_lo / Real.log x) + R_fn D_lo / (x * Real.log x) =
          (((N - M : ℕ) : ℝ) * H_fn D_lo + R_fn D_lo) / (x * Real.log x) := by
      have hx_ne : x ≠ 0 := by linarith
      field_simp [hx_ne, hlog_pos.ne']
    dsimp only [M, N, D_lo] at hrew_rhs hhi_sum ⊢
    rw [hrew_rhs]
    exact div_le_div_of_nonneg_right hhi_sum (by positivity)

/-- **Exact Range-II Equivalence Theorem (`f.natDegree ≥ 3`)**:
for any polynomial `f : ℤ[X]` with `3 ≤ f.natDegree` and `∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n`
whose modular root counts satisfy `(∑_{d=1}^N modRootCount f d) / N → α`, the Erdős 975 divisor
sum satisfies `(∑_{n ≤ ⌊x⌋₊} σ_0(⌊f(n)⌋₊)) / (x log x) → f.natDegree * α` **if and only if**
`rangeIISum f x / (x log x) → ((f.natDegree : ℝ) / 2 - 1) * α`. -/
theorem erdos_975_iff_rangeII_tendsto (f : ℤ[X]) (hf_deg3 : 3 ≤ f.natDegree)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) {α : ℝ}
    (hsum : Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (modRootCount f d : ℝ)) / (N : ℝ))
      atTop (𝓝 α)) :
    Tendsto (fun x : ℝ ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x))
        atTop (𝓝 ((f.natDegree : ℝ) * α)) ↔
      Tendsto (fun x : ℝ ↦ rangeIISum f x / (x * Real.log x))
        atTop (𝓝 (((f.natDegree : ℝ) / 2 - 1) * α)) := by
  have hf_deg : f.natDegree ≠ 0 := by omega
  have hlead : 1 ≤ f.leadingCoeff := leadingCoeff_pos_of_eventually_ge_one hf_deg hf_pos
  let A : ℕ := f.leadingCoeff.toNat
  have hA_pos : 1 ≤ A := by omega
  have hA_cast : (A : ℤ) = f.leadingCoeff := Int.toNat_of_nonneg (by omega)
  obtain ⟨N₀_raw, _, hN₀_raw⟩ := eval_two_sided_bounds hf_deg hlead
  let N₀ : ℕ := max N₀_raw 2
  have hinit_lim := tendsto_init_rpow_three_quarters_div f hf_deg hlead
  have hrangeI_lim := tendsto_rangeI_div_of_three_le_natDegree f hf_deg3 hf_pos hsum
  -- Show that `(∑_{n ∈ Ioc ⌊x^(3/4)⌋₊ ⌊x⌋₊} (σ 0 ⌊f(n)⌋₊ - 2 * #(smallDivs ⌊f(n)⌋₊))) / (x log x) → 0`
  let sqErr : ℝ → ℝ := fun x ↦
    (∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
      ((σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) - 2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ))) /
        (x * Real.log x)
  -- First show `⌊x / log x⌋₊ / 2 ≤ Nat.sqrt ⌊f.eval n⌋₊` for all `n > ⌊x ^ (3 / 4)⌋₊` when `x` is large!
  have hevent_split : ∀ᶠ x : ℝ in atTop,
      (∀ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
        1 ≤ ⌊f.eval (n : ℤ)⌋₊ ∧
          ⌊x / Real.log x⌋₊ / 2 ≤ Nat.sqrt ⌊f.eval (n : ℤ)⌋₊) ∧
      ⌊x ^ (3 / 4 : ℝ)⌋₊ ≤ ⌊x⌋₊ := by
    filter_upwards [(tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)))
        ((N₀ + 4 : ℕ) : ℝ),
      eventually_ge_atTop (256 : ℝ)] with x hx_rpow hx256
    have hx34_le : x ^ (3 / 4 : ℝ) ≤ x :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    refine ⟨fun n hn ↦ ?_, Nat.floor_le_floor hx34_le⟩
    have hn_gt_fl : ⌊x ^ (3 / 4 : ℝ)⌋₊ < n := (Finset.mem_Ioc.mp hn).1
    have hn_gt_x34 : x ^ (3 / 4 : ℝ) < (n : ℝ) := Nat.lt_of_floor_lt hn_gt_fl
    have hfl_ge : N₀ + 4 ≤ ⌊x ^ (3 / 4 : ℝ)⌋₊ := Nat.le_floor hx_rpow
    have hn0 : N₀ ≤ n := by omega
    have hraw := hN₀_raw (n : ℤ) (by exact_mod_cast le_trans (le_max_left _ _) hn0)
    rw [← hA_cast] at hraw
    have hn3_le_ng : n ^ 3 ≤ A * n ^ f.natDegree := by
      have h1 : n ^ 3 ≤ n ^ f.natDegree := Nat.pow_le_pow_right (by omega) hf_deg3
      exact le_trans h1 (Nat.le_mul_of_pos_left _ hA_pos)
    have hf_pos_n : 1 ≤ f.eval (n : ℤ) := by
      have h8 : 8 ≤ n ^ 3 := by
        have h2n : 2 ≤ n := by omega
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ n ^ 3 := Nat.pow_le_pow_left h2n 3
      have h8z : (8 : ℤ) ≤ (A : ℤ) * (n : ℤ) ^ f.natDegree := by
        exact_mod_cast le_trans h8 hn3_le_ng
      linarith [hraw.1]
    have hm1 : 1 ≤ ⌊f.eval (n : ℤ)⌋₊ := Nat.le_floor hf_pos_n
    refine ⟨hm1, Nat.le_sqrt.mpr ?_⟩
    -- Since `x ≥ 256`, `x ^ (1 / 4) ≥ 4`, so `n ^ 3 > x ^ (9 / 4) = x ^ (1 / 4) * x ^ 2 ≥ 4 * x ^ 2`!
    have hx14_ge4 : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      have h256_eq : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact h256_eq.trans_le
        (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 256) hx256 (by norm_num : (0 : ℝ) ≤ 1 / 4))
    have hn3_gt_4x2 : 2 * x ^ 2 < ((n ^ 3 : ℕ) : ℝ) := by
      have hcube : (x ^ (3 / 4 : ℝ)) ^ (3 : ℕ) < ((n ^ 3 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact pow_lt_pow_left₀ hn_gt_x34 (by positivity) (by norm_num)
      have hrpow94 : (x ^ (3 / 4 : ℝ)) ^ (3 : ℕ) = x ^ (1 / 4 : ℝ) * x ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          show (3 / 4 : ℝ) * ((3 : ℕ) : ℝ) = (1 / 4 : ℝ) + 2 by norm_num,
          Real.rpow_add (by linarith), Real.rpow_two]
      rw [hrpow94] at hcube
      nlinarith [sq_nonneg x]
    have hD_le_x : (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ≤ x := by
      have hlog_ge1 : 1 ≤ Real.log x := by
        have := Real.exp_one_lt_d9
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith)
      have h1 : (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ≤ (⌊x / Real.log x⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_le_self _ 2
      have h2 : (⌊x / Real.log x⌋₊ : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
      have h3 : x / Real.log x ≤ x := div_le_self (by linarith) hlog_ge1
      linarith
    have hD2_lt : 2 * (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ^ 2 < ((n ^ 3 : ℕ) : ℝ) := by
      have : (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ^ 2 ≤ x ^ 2 :=
        pow_le_pow_left₀ (by positivity) hD_le_x 2
      linarith
    have h2m_ge : n ^ 3 ≤ 2 * ⌊f.eval (n : ℤ)⌋₊ := by
      have hm_cast : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) = f.eval (n : ℤ) :=
        cast_natFloor_int_of_nonneg (by omega)
      have hz : ((A * n ^ f.natDegree : ℕ) : ℤ) ≤ ((2 * ⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) := by
        push_cast; rw [hm_cast]; exact hraw.1
      exact le_trans hn3_le_ng (by exact_mod_cast hz)
    have hnat_lt : 2 * (⌊x / Real.log x⌋₊ / 2) ^ 2 < 2 * ⌊f.eval (n : ℤ)⌋₊ := by
      have hreal : (2 * (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) ^ 2) <
          ((2 * ⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℝ) :=
        lt_of_lt_of_le hD2_lt (by exact_mod_cast h2m_ge)
      exact_mod_cast hreal
    have hsq_eq : (⌊x / Real.log x⌋₊ / 2) * (⌊x / Real.log x⌋₊ / 2) =
        (⌊x / Real.log x⌋₊ / 2) ^ 2 := (sq _).symm
    omega
  have hsqErr_lim : Tendsto sqErr atTop (𝓝 0) := by
    have hlo : Tendsto (fun x : ℝ ↦ - (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_log_atTop.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hevent_split, eventually_ge_atTop (3 : ℝ)] with x hx_sp hx3
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hterm_ge : ∀ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
          (-1 : ℝ) ≤ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) - 2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
        intro n hn
        have hm1 := (hx_sp.1 n hn).1
        have h2 := two_mul_smallDivs_le_sigma_zero_add_one hm1
        have h2r : 2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) ≤
            (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) + 1 := by exact_mod_cast h2
        linarith
      have hsum_ge : - (⌊x⌋₊ : ℝ) ≤
          ∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
            ((σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) - 2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ)) := by
        calc
          - (⌊x⌋₊ : ℝ) ≤ - (((⌊x⌋₊ - ⌊x ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ)) := by
            exact neg_le_neg (by exact_mod_cast Nat.sub_le ⌊x⌋₊ _)
          _ = ∑ _n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊, (-1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
          _ ≤ ∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
                ((σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) -
                  2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ)) :=
            Finset.sum_le_sum hterm_ge
      have hfl_le : - x ≤ - (⌊x⌋₊ : ℝ) := neg_le_neg (Nat.floor_le (by linarith))
      calc
        - (Real.log x)⁻¹ = (- x) / (x * Real.log x) := by
          have hx_ne : x ≠ 0 := by linarith
          field_simp [hx_ne, hlog_pos.ne']
        _ ≤ sqErr x :=
          div_le_div_of_nonneg_right (le_trans hfl_le hsum_ge) (by positivity)
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun n _ ↦ ?_) (by positivity)
      have hle : (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤ 2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
        exact_mod_cast sigma_zero_le_two_mul_smallDivs _
      linarith
  -- Eventual exact decomposition:
  -- `(∑_{n ≤ ⌊x⌋₊} σ 0 ⌊f(n)⌋₊) / (x log x) = init + sqErr + 2 * rangeI + 2 * rangeII`
  let initFn : ℝ → ℝ := fun x ↦
    (∑ n ∈ Finset.Iic ⌊x ^ (3 / 4 : ℝ)⌋₊, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) / (x * Real.log x)
  let rangeIFn : ℝ → ℝ := fun x ↦
    (∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
      (#((Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2)).filter
        fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ)) / (x * Real.log x)
  let rangeIIFn : ℝ → ℝ := fun x ↦ rangeIISum f x / (x * Real.log x)
  let totalFn : ℝ → ℝ := fun x ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x)
  have hdecomp : ∀ᶠ x : ℝ in atTop,
      totalFn x = initFn x + sqErr x + 2 * rangeIFn x + 2 * rangeIIFn x := by
    filter_upwards [hevent_split, eventually_ge_atTop (3 : ℝ)] with x hx_sp hx3
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hxlog_ne : x * Real.log x ≠ 0 := by positivity
    -- Partition `Finset.Iic ⌊x⌋₊ = Finset.Iic ⌊x^(3/4)⌋₊ ∪ Finset.Ioc ⌊x^(3/4)⌋₊ ⌊x⌋₊`
    have hunion_n : Finset.Iic ⌊x⌋₊ =
        Finset.Iic ⌊x ^ (3 / 4 : ℝ)⌋₊ ∪ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊ := by
      ext n
      simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]
      have := hx_sp.2
      omega
    have hdisj_n : Disjoint (Finset.Iic ⌊x ^ (3 / 4 : ℝ)⌋₊)
        (Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Iic, Finset.mem_Ioc] at hn1 hn2
      omega
    have hsum_n : ∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) =
        (∑ n ∈ Finset.Iic ⌊x ^ (3 / 4 : ℝ)⌋₊, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) +
          ∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
      rw [hunion_n, Finset.sum_union hdisj_n]
    -- Partition `smallDivs ⌊f(n)⌋₊` into `Icc 1 D_lo` and `Ioc D_lo (Nat.sqrt ⌊f(n)⌋₊)`
    have hsmall_split : ∀ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
        (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) =
          (#((Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2)).filter
              fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ) +
            (#((Finset.Ioc (⌊x / Real.log x⌋₊ / 2) (Nat.sqrt ⌊f.eval (n : ℤ)⌋₊)).filter
              fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
      intro n hn
      rcases hx_sp.1 n hn with ⟨hm1, hD_sqrt⟩
      set m : ℕ := ⌊f.eval (n : ℤ)⌋₊
      have hsmall_eq : smallDivs m =
          (Finset.Icc 1 (Nat.sqrt m)).filter (fun d : ℕ ↦ d ∣ m) := by
        ext d
        simp only [smallDivs, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        refine ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm1, Nat.le_sqrt.mpr h.2⟩, h.1.1⟩,
          fun h ↦ ⟨⟨h.2, by omega⟩, Nat.le_sqrt.mp h.1.2⟩⟩
      have hunion_d : Finset.Icc 1 (Nat.sqrt m) =
          Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2) ∪
            Finset.Ioc (⌊x / Real.log x⌋₊ / 2) (Nat.sqrt m) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj_d : Disjoint
          ((Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2)).filter (fun d : ℕ ↦ d ∣ m))
          ((Finset.Ioc (⌊x / Real.log x⌋₊ / 2) (Nat.sqrt m)).filter (fun d : ℕ ↦ d ∣ m)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2
        omega
      rw [hsmall_eq, hunion_d, Finset.filter_union, Finset.card_union_of_disjoint hdisj_d]
      push_cast
      rfl
    have hsum_small :
        ∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) =
          (∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
              (#((Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2)).filter
                fun d : ℕ ↦ d ∣ ⌊f.eval (n : ℤ)⌋₊) : ℝ)) +
            rangeIISum f x := by
      dsimp only [rangeIISum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsmall_split
    dsimp only [totalFn, initFn, sqErr, rangeIFn, rangeIIFn]
    rw [hsum_n]
    have hsub_sum :
        ∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
            ((σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) - 2 * (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ)) =
          (∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) -
            2 * ∑ n ∈ Finset.Ioc ⌊x ^ (3 / 4 : ℝ)⌋₊ ⌊x⌋₊,
              (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub_sum, hsum_small]
    field_simp [hxlog_ne]
    ring
  -- Combine `initFn → 0`, `sqErr → 0`, `rangeIFn → α` via `hdecomp`!
  have hknown_lim :
      Tendsto (fun x : ℝ ↦ initFn x + sqErr x + 2 * rangeIFn x) atTop (𝓝 (2 * α)) := by
    have h1 : Tendsto (fun x : ℝ ↦ initFn x + sqErr x + 2 * rangeIFn x) atTop
        (𝓝 ((0 : ℝ) + 0 + 2 * α)) :=
      (hinit_lim.add hsqErr_lim).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hrangeI_lim)
    have h0 : (0 : ℝ) + 0 + 2 * α = 2 * α := by ring
    rwa [h0] at h1
  constructor
  · intro htotal
    have hdiff_eq : ∀ᶠ x : ℝ in atTop,
        rangeIIFn x = (1 / 2 : ℝ) * (totalFn x - (initFn x + sqErr x + 2 * rangeIFn x)) := by
      filter_upwards [hdecomp] with x hx
      linarith
    have hlim := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.mul (htotal.sub hknown_lim)
    have hval : (1 / 2 : ℝ) * ((f.natDegree : ℝ) * α - 2 * α) =
        ((f.natDegree : ℝ) / 2 - 1) * α := by ring
    rw [hval] at hlim
    exact Tendsto.congr' (EventuallyEq.symm hdiff_eq) hlim
  · intro hrangeII
    have hlim := hknown_lim.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hrangeII)
    have hval : 2 * α + 2 * (((f.natDegree : ℝ) / 2 - 1) * α) = (f.natDegree : ℝ) * α := by ring
    rw [hval] at hlim
    exact Tendsto.congr' (EventuallyEq.symm hdecomp) hlim

/-- Reduction of `Erdos975.erdos_975` for `3 ≤ f.natDegree` to the Range-II asymptotic. -/
theorem erdos_975_of_natDegree_ge_three_of_rangeII (f : ℤ[X]) (hf_deg3 : 3 ≤ f.natDegree)
    (hf_irr : Irreducible f) (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (hrangeII : ∀ α : ℝ, 0 < α →
      Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (modRootCount f d : ℝ)) / (N : ℝ))
        atTop (𝓝 α) →
      Tendsto (fun x : ℝ ↦ rangeIISum f x / (x * Real.log x))
        atTop (𝓝 (((f.natDegree : ℝ) / 2 - 1) * α))) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x))
        atTop (𝓝 c) := by
  obtain ⟨α, hα_pos, hsum⟩ :=
    tendsto_sum_modRootCount_div f (by omega : f.natDegree ≠ 0) hf_irr
  have hc_pos : 0 < (f.natDegree : ℝ) * α := by positivity
  refine ⟨(f.natDegree : ℝ) * α, hc_pos, ?_⟩
  exact (erdos_975_iff_rangeII_tendsto f hf_deg3 hf_pos hsum).mpr (hrangeII α hα_pos hsum)

end Erdos975
