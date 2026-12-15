import Submission.PolyRootAsymptotic
import Submission.Quadratic

/-!
# General-Degree Polynomial Growth Bounds, Degree-2 Unconditional Theorem, and Master Reduction

In this file we:
1. Combine `exists_tendsto_sum_polyRootCount_div` (`Submission/PolyRootAsymptotic.lean`) with
   `erdos_975_deg_two_of_tendsto_polyRootCount` and `tendsto_sum_small_divisors_Iic_div_mul_log`
   (`Submission/Quadratic.lean`) to obtain the unconditional degree-2 theorem `erdos_975_deg_two`
   and unconditional small-divisor asymptotic for all degrees `g ≥ 1`.
2. Establish uniform polynomial growth bounds `(n / 2) ^ g < ⌊f.eval n⌋₊ ≤ (C₁ * M) ^ g` for
   arbitrary degree `g = f.natDegree ≥ 1`.
3. Prove the logarithmic asymptotic `log (Nat.sqrt (N ^ g)) / log M → g / 2` and the general-degree
   divisor-pairing reduction of `Erdos975.erdos_975`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology BigOperators

namespace Erdos975

/-
## 1. Unconditional Small-Divisor Asymptotic (All Degrees) and Degree-2 Theorem
-/

/-- **Unconditional small-divisor asymptotic** for any irreducible polynomial `f : ℤ[X]` of positive
degree with `1 ≤ f.eval n` eventually. -/
theorem exists_tendsto_sum_small_divisors_Iic_div_mul_log (f : ℤ[X])
    (hf_deg : f.natDegree ≠ 0) (hf_irr : Irreducible f)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ A > (0 : ℝ), ∀ c₀ : ℕ, 1 ≤ c₀ →
      Tendsto (fun M : ℕ ↦
        (∑ n ∈ Finset.Iic M,
          (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ c₀ * M)).card : ℝ)) /
          ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 A) := by
  rcases exists_tendsto_sum_polyRootCount_div f hf_deg hf_irr with ⟨A, hA_pos, h_root⟩
  exact ⟨A, hA_pos, fun c₀ hc₀ ↦
    tendsto_sum_small_divisors_Iic_div_mul_log f c₀ hc₀ hf_pos h_root⟩

/-- **Unconditional resolution of Erdős Problem 975 for `deg(f) = 2`**. -/
theorem erdos_975_deg_two (f : ℤ[X])
    (hf_deg : f.natDegree = 2) (hf_irr : Irreducible f)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ erdos975SumAux f x / (x * Real.log x)) atTop (𝓝 c) := by
  rcases exists_tendsto_sum_polyRootCount_div f (by omega) hf_irr with ⟨A, hA_pos, h_root⟩
  exact erdos_975_deg_two_of_tendsto_polyRootCount f hf_deg hf_pos hA_pos h_root

/-
## 2. General-Degree Polynomial Growth Bounds
-/

/-- Coefficient sum bound for the lower-degree terms of `f : ℤ[X]`. -/
def lowerCoeffAbsSum (f : ℤ[X]) : ℕ :=
  ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs

theorem eval_split_leading (f : ℤ[X]) (z : ℤ) :
    f.eval z =
      (∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i) +
        f.leadingCoeff * z ^ f.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff]

theorem sum_lower_coeff_le (f : ℤ[X]) (hg : 1 ≤ f.natDegree) {z : ℤ} (hz : 1 ≤ z) :
    ∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i ≤
      (lowerCoeffAbsSum f : ℤ) * z ^ (f.natDegree - 1) := by
  dsimp [lowerCoeffAbsSum]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi ↦ ?_)
  simp only [Finset.mem_range] at hi
  have hi_le : i ≤ f.natDegree - 1 := by omega
  have hpow : z ^ i ≤ z ^ (f.natDegree - 1) := pow_le_pow_right₀ hz hi_le
  have hpow_nonneg : 0 ≤ z ^ i := by positivity
  have hc : f.coeff i ≤ ((f.coeff i).natAbs : ℤ) := Int.le_natAbs
  have h1 : f.coeff i * z ^ i ≤ ((f.coeff i).natAbs : ℤ) * z ^ i :=
    mul_le_mul_of_nonneg_right hc hpow_nonneg
  have h2 : ((f.coeff i).natAbs : ℤ) * z ^ i ≤
      ((f.coeff i).natAbs : ℤ) * z ^ (f.natDegree - 1) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  exact le_trans h1 h2

theorem neg_sum_lower_coeff_le (f : ℤ[X]) (hg : 1 ≤ f.natDegree) {z : ℤ} (hz : 1 ≤ z) :
    -((lowerCoeffAbsSum f : ℤ) * z ^ (f.natDegree - 1)) ≤
      ∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i := by
  dsimp [lowerCoeffAbsSum]
  rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum (fun i hi ↦ ?_)
  simp only [Finset.mem_range] at hi
  have hi_le : i ≤ f.natDegree - 1 := by omega
  have hpow : z ^ i ≤ z ^ (f.natDegree - 1) := pow_le_pow_right₀ hz hi_le
  have hpow_nonneg : 0 ≤ z ^ i := by positivity
  have hc : -((f.coeff i).natAbs : ℤ) ≤ f.coeff i := by
    have := @Int.le_natAbs (-f.coeff i)
    simp only [Int.natAbs_neg] at this
    omega
  have h1 : -(((f.coeff i).natAbs : ℤ) * z ^ (f.natDegree - 1)) ≤
      -(((f.coeff i).natAbs : ℤ) * z ^ i) :=
    neg_le_neg_iff.mpr (mul_le_mul_of_nonneg_left hpow (by positivity))
  have h2 : -(((f.coeff i).natAbs : ℤ) * z ^ i) ≤ f.coeff i * z ^ i := by
    nlinarith
  exact le_trans h1 h2

/-- **Uniform polynomial growth bounds for arbitrary degree `g = f.natDegree ≥ 1`**. -/
theorem exists_poly_growth_bounds (f : ℤ[X]) (hf_deg : f.natDegree ≠ 0)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ N₀ C₁ : ℕ, 1 ≤ N₀ ∧ 1 ≤ C₁ ∧
      (∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ)) ∧
      (∀ M ≥ N₀, ∀ n ∈ Finset.Ico N₀ (M + 1), ⌊f.eval (n : ℤ)⌋₊ ≤ (C₁ * M) ^ f.natDegree) ∧
      (∀ n ≥ N₀, (n : ℤ) ^ f.natDegree < 2 * f.eval (n : ℤ)) ∧
      (∀ n ≥ N₀, (n / 2) ^ f.natDegree < ⌊f.eval (n : ℤ)⌋₊) := by
  have hg : 1 ≤ f.natDegree := by omega
  have hlc_pos : 1 ≤ f.leadingCoeff :=
    leadingCoeff_pos_of_eventually_ge_one f hf_deg hf_pos
  rcases Filter.eventually_atTop.mp hf_pos with ⟨Z₀, hZ₀⟩
  let C₀ : ℕ := lowerCoeffAbsSum f
  let N₀ : ℕ := Z₀.toNat + 2 * C₀ + 2
  let C₁ : ℕ := f.leadingCoeff.toNat + C₀ + 1
  have hN₀_pos : ∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ) := by
    intro n hn
    exact hZ₀ (n : ℤ) (by dsimp [N₀] at hn; omega)
  have hN₀_lower : ∀ n ≥ N₀, (n : ℤ) ^ f.natDegree < 2 * f.eval (n : ℤ) := by
    intro n hn
    have hz1 : (1 : ℤ) ≤ (n : ℤ) := by dsimp [N₀] at hn; omega
    have hz_ge : (2 * (C₀ : ℤ) + 2) ≤ (n : ℤ) := by dsimp [N₀] at hn; omega
    have hlow := neg_sum_lower_coeff_le f hg hz1
    have hsplit := eval_split_leading f (n : ℤ)
    have hpow_split : (n : ℤ) ^ f.natDegree = (n : ℤ) * (n : ℤ) ^ (f.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hg, pow_succ']
    have hpow_pos : (0 : ℤ) < (n : ℤ) ^ (f.natDegree - 1) := by positivity
    have hlc_mul : (n : ℤ) ^ f.natDegree ≤ f.leadingCoeff * (n : ℤ) ^ f.natDegree :=
      le_mul_of_one_le_left (by positivity) hlc_pos
    nlinarith
  refine ⟨N₀, C₁, by dsimp [N₀]; omega, by dsimp [C₁]; omega, hN₀_pos, ?_, hN₀_lower, ?_⟩
  · intro M hM n hn
    simp only [Finset.mem_Ico] at hn
    have heval_pos : 1 ≤ f.eval (n : ℤ) := hN₀_pos n hn.1
    have hfloor : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
      rw [natFloor_int_eq_toNat _ (by omega), Int.toNat_of_nonneg (by omega)]
    have hz1 : (1 : ℤ) ≤ (n : ℤ) := by dsimp [N₀] at hn; omega
    have hup := sum_lower_coeff_le f hg hz1
    have hsplit := eval_split_leading f (n : ℤ)
    have hpow_le : (n : ℤ) ^ (f.natDegree - 1) ≤ (n : ℤ) ^ f.natDegree :=
      pow_le_pow_right₀ hz1 (by omega)
    have hn_le_M : (n : ℤ) ≤ (M : ℤ) := by omega
    have hnpow_le_Mpow : (n : ℤ) ^ f.natDegree ≤ (M : ℤ) ^ f.natDegree :=
      pow_le_pow_left₀ (by positivity) hn_le_M _
    have hlc_eq : (f.leadingCoeff.toNat : ℤ) = f.leadingCoeff :=
      Int.toNat_of_nonneg (by omega)
    have hC₁_ge : (C₀ : ℤ) + f.leadingCoeff ≤ (C₁ : ℤ) := by
      dsimp [C₁]
      omega
    have hC₁_pow : (C₁ : ℤ) ≤ (C₁ : ℤ) ^ f.natDegree :=
      le_self_pow₀ (by dsimp [C₁]; omega) hf_deg
    have h_eval_le : f.eval (n : ℤ) ≤ ((C₁ * M : ℕ) : ℤ) ^ f.natDegree := by
      push_cast
      rw [mul_pow]
      have h1 : f.eval (n : ℤ) ≤ ((C₀ : ℤ) + f.leadingCoeff) * (n : ℤ) ^ f.natDegree := by
        nlinarith
      have h2 : ((C₀ : ℤ) + f.leadingCoeff) * (n : ℤ) ^ f.natDegree ≤
          (C₁ : ℤ) * (M : ℤ) ^ f.natDegree := by
        have : ((C₀ : ℤ) + f.leadingCoeff) * (n : ℤ) ^ f.natDegree ≤
            (C₁ : ℤ) * (n : ℤ) ^ f.natDegree :=
          mul_le_mul_of_nonneg_right hC₁_ge (by positivity)
        have : (C₁ : ℤ) * (n : ℤ) ^ f.natDegree ≤ (C₁ : ℤ) * (M : ℤ) ^ f.natDegree :=
          mul_le_mul_of_nonneg_left hnpow_le_Mpow (by positivity)
        linarith
      have h3 : (C₁ : ℤ) * (M : ℤ) ^ f.natDegree ≤
          (C₁ : ℤ) ^ f.natDegree * (M : ℤ) ^ f.natDegree :=
        mul_le_mul_of_nonneg_right hC₁_pow (by positivity)
      linarith
    rw [← hfloor] at h_eval_le
    exact_mod_cast h_eval_le
  · intro n hn
    have heval_pos : 1 ≤ f.eval (n : ℤ) := hN₀_pos n hn
    have hfloor : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
      rw [natFloor_int_eq_toNat _ (by omega), Int.toNat_of_nonneg (by omega)]
    have hlow := hN₀_lower n hn
    have hdiv : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hpow1 : (2 * (n / 2)) ^ f.natDegree ≤ n ^ f.natDegree :=
      Nat.pow_le_pow_left hdiv f.natDegree
    have hpow2 : 2 * (n / 2) ^ f.natDegree ≤ (2 * (n / 2)) ^ f.natDegree := by
      rw [mul_pow]
      refine Nat.mul_le_mul_right ((n / 2) ^ f.natDegree) ?_
      have : 2 ^ 1 ≤ 2 ^ f.natDegree := Nat.pow_le_pow_right (by omega) hg
      simpa using this
    have hpow_int : 2 * (((n / 2) ^ f.natDegree : ℕ) : ℤ) ≤ ((n : ℤ) ^ f.natDegree) := by
      have : 2 * (n / 2) ^ f.natDegree ≤ n ^ f.natDegree := le_trans hpow2 hpow1
      exact_mod_cast this
    have h_ineq : (((n / 2) ^ f.natDegree : ℕ) : ℤ) < (⌊f.eval (n : ℤ)⌋₊ : ℤ) := by
      rw [hfloor]
      linarith
    exact_mod_cast h_ineq

/-
## 3. Logarithmic Asymptotics of `Nat.sqrt (N ^ g)` and General-Degree Squeeze Reduction
-/

theorem tendsto_sqrt_pow_atTop (g : ℕ) (hg : 1 ≤ g) :
    Tendsto (fun N : ℕ ↦ Nat.sqrt (N ^ g)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨(B + 1) ^ 2, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := by
    have : 0 < (B + 1) ^ 2 := by positivity
    omega
  have h1 : N ^ 1 ≤ N ^ g := Nat.pow_le_pow_right hN_pos hg
  rw [pow_one] at h1
  have h2 : (B + 1) ^ 2 ≤ N ^ g := le_trans hN h1
  have h3 := Nat.sqrt_le_sqrt h2
  rw [sq, Nat.sqrt_eq] at h3
  omega

theorem tendsto_sqrt_pow_succ_atTop (g : ℕ) (hg : 1 ≤ g) :
    Tendsto (fun N : ℕ ↦ Nat.sqrt (N ^ g) + 1) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  rcases Filter.tendsto_atTop_atTop.mp (tendsto_sqrt_pow_atTop g hg) B with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun N hN ↦ by have := hN₀ N hN; omega⟩

theorem tendsto_log_sqrt_pow_div_log (g : ℕ) (hg : 1 ≤ g) :
    Tendsto (fun N : ℕ ↦ Real.log ((Nat.sqrt (N ^ g) : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 ((g : ℝ) / 2)) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖Real.log ((Nat.sqrt (N ^ g) : ℕ) : ℝ) / Real.log (N : ℝ) - (g : ℝ) / 2‖ ≤
        Real.log 2 / Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 4] with N hN
    let s := Nat.sqrt (N ^ g)
    have hN1 : 4 ≤ N ^ g := by
      have h : N ^ 1 ≤ N ^ g := Nat.pow_le_pow_right (by omega) hg
      rw [pow_one] at h
      omega
    have hs_ge : 2 ≤ s := by
      have h : (2 * 2).sqrt ≤ (N ^ g).sqrt := Nat.sqrt_le_sqrt hN1
      rw [Nat.sqrt_eq] at h
      exact h
    have hs_sq_le : s ^ 2 ≤ N ^ g := by
      dsimp [s]
      rw [sq]
      exact Nat.sqrt_le (N ^ g)
    have hlt_succ : N ^ g < (s + 1) ^ 2 := by
      dsimp [s]
      rw [sq]
      exact Nat.lt_succ_sqrt (N ^ g)
    have hs_succ_le : (s + 1) ^ 2 ≤ (2 * s) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hNg_le : N ^ g ≤ (2 * s) ^ 2 := le_of_lt (lt_of_lt_of_le hlt_succ hs_succ_le)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_low : 2 * Real.log (s : ℝ) ≤ (g : ℝ) * Real.log (N : ℝ) := by
      have hcast : ((s : ℝ) ^ 2) ≤ ((N : ℝ) ^ g) := by exact_mod_cast hs_sq_le
      have hlog := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hlog_high : (g : ℝ) * Real.log (N : ℝ) ≤ 2 * Real.log 2 + 2 * Real.log (s : ℝ) := by
      have hcast : ((N : ℝ) ^ g) ≤ ((2 * (s : ℝ)) ^ 2) := by exact_mod_cast hNg_le
      have hlog := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hs_pos)] at hlog
      push_cast at hlog
      linarith
    rw [Real.norm_eq_abs]
    have hdiv : Real.log (s : ℝ) / Real.log (N : ℝ) - (g : ℝ) / 2 =
        (Real.log (s : ℝ) - ((g : ℝ) / 2) * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hlogN_pos)]
    change |Real.log (s : ℝ) / Real.log (N : ℝ) - (g : ℝ) / 2| ≤ _
    rw [hdiv, abs_div, abs_of_pos hlogN_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlogN_pos)
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun N : ℕ ↦ Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_log_sqrt_pow_succ_div_log (g : ℕ) (hg : 1 ≤ g) :
    Tendsto (fun N : ℕ ↦ Real.log ((Nat.sqrt (N ^ g) + 1 : ℕ) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 ((g : ℝ) / 2)) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖Real.log ((Nat.sqrt (N ^ g) + 1 : ℕ) : ℝ) / Real.log (N : ℝ) - (g : ℝ) / 2‖ ≤
        Real.log 2 / Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 4] with N hN
    let s := Nat.sqrt (N ^ g)
    have hN1 : 4 ≤ N ^ g := by
      have h : N ^ 1 ≤ N ^ g := Nat.pow_le_pow_right (by omega) hg
      rw [pow_one] at h
      omega
    have hs_ge : 2 ≤ s := by
      have h : (2 * 2).sqrt ≤ (N ^ g).sqrt := Nat.sqrt_le_sqrt hN1
      rw [Nat.sqrt_eq] at h
      exact h
    have hs_sq_le : s ^ 2 ≤ N ^ g := by
      dsimp [s]
      rw [sq]
      exact Nat.sqrt_le (N ^ g)
    have hlt_succ : N ^ g < (s + 1) ^ 2 := by
      dsimp [s]
      rw [sq]
      exact Nat.lt_succ_sqrt (N ^ g)
    have hs_succ_le : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by
      have : s + 1 ≤ 2 * s := by omega
      calc (s + 1) ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left this 2
        _ = 4 * s ^ 2 := by ring
    have h_up : (s + 1) ^ 2 ≤ 4 * N ^ g := le_trans hs_succ_le (Nat.mul_le_mul_left 4 hs_sq_le)
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_low : (g : ℝ) * Real.log (N : ℝ) ≤ 2 * Real.log ((s + 1 : ℕ) : ℝ) := by
      have hcast : ((N : ℝ) ^ g) ≤ (((s + 1 : ℕ) : ℝ) ^ 2) := by
        exact_mod_cast le_of_lt hlt_succ
      have hlog := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow, Real.log_pow] at hlog
      exact_mod_cast hlog
    have hlog_high : 2 * Real.log ((s + 1 : ℕ) : ℝ) ≤
        2 * Real.log 2 + (g : ℝ) * Real.log (N : ℝ) := by
      have hcast : (((s + 1 : ℕ) : ℝ) ^ 2) ≤ (2 : ℝ) ^ 2 * ((N : ℝ) ^ g) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [← h4]
        exact_mod_cast h_up
      have hlog := Real.log_le_log (by positivity) hcast
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog
      exact_mod_cast hlog
    rw [Real.norm_eq_abs]
    have hdiv : Real.log ((s + 1 : ℕ) : ℝ) / Real.log (N : ℝ) - (g : ℝ) / 2 =
        (Real.log ((s + 1 : ℕ) : ℝ) - ((g : ℝ) / 2) * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hlogN_pos)]
    change |Real.log ((s + 1 : ℕ) : ℝ) / Real.log (N : ℝ) - (g : ℝ) / 2| ≤ _
    rw [hdiv, abs_div, abs_of_pos hlogN_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlogN_pos)
    rw [abs_le]
    constructor <;> linarith
  have hzero : Tendsto (fun N : ℕ ↦ Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

theorem tendsto_H_sqrt_mul_pow_succ_div_log {H : ℕ → ℝ} {A : ℝ}
    (hH : Tendsto (fun K : ℕ ↦ H K / Real.log (K : ℝ)) atTop (𝓝 A))
    (g c₀ : ℕ) (hg : 1 ≤ g) (hc₀ : 1 ≤ c₀) :
    Tendsto (fun M : ℕ ↦ H (Nat.sqrt ((c₀ * M) ^ g) + 1) / Real.log (M : ℝ))
      atTop (𝓝 (A * ((g : ℝ) / 2))) := by
  let Y : ℕ → ℕ := fun M ↦ Nat.sqrt ((c₀ * M) ^ g) + 1
  have hY_atTop : Tendsto Y atTop atTop :=
    (tendsto_sqrt_pow_succ_atTop g hg).comp (tendsto_mul_atTop_nat c₀ hc₀)
  have heq : (fun M : ℕ ↦ H (Y M) / Real.log (M : ℝ)) =ᶠ[atTop]
      (fun M : ℕ ↦ (H (Y M) / Real.log ((Y M : ℕ) : ℝ)) *
        (Real.log ((Y M : ℕ) : ℝ) / Real.log ((c₀ * M : ℕ) : ℝ)) *
        (Real.log ((c₀ * M : ℕ) : ℝ) / Real.log (M : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hcM : 1 < c₀ * M := by nlinarith
    have hY_gt : 1 < Y M := by
      dsimp [Y]
      have h1 : 1 ≤ (c₀ * M) ^ g := one_le_pow₀ (by omega)
      have h2 := Nat.sqrt_pos.mpr (by omega : 0 < (c₀ * M) ^ g)
      omega
    have hlogY : (0 : ℝ) < Real.log ((Y M : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast hY_gt)
    have hlogcM : (0 : ℝ) < Real.log ((c₀ * M : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast hcM)
    rw [div_mul_div_cancel₀ (ne_of_gt hlogY), div_mul_div_cancel₀ (ne_of_gt hlogcM)]
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun M : ℕ ↦ H (Y M) / Real.log ((Y M : ℕ) : ℝ)) atTop (𝓝 A) :=
    hH.comp hY_atTop
  have h2 : Tendsto (fun M : ℕ ↦ Real.log ((Y M : ℕ) : ℝ) / Real.log ((c₀ * M : ℕ) : ℝ))
      atTop (𝓝 ((g : ℝ) / 2)) :=
    (tendsto_log_sqrt_pow_succ_div_log g hg).comp (tendsto_mul_atTop_nat c₀ hc₀)
  have h3 := tendsto_log_mul_div_log c₀ hc₀
  simpa using (h1.mul h2).mul h3

theorem tendsto_H_sqrt_div_pow_div_log {H : ℕ → ℝ} {A : ℝ}
    (hH : Tendsto (fun K : ℕ ↦ H K / Real.log (K : ℝ)) atTop (𝓝 A))
    (g k : ℕ) (hg : 1 ≤ g) (hk : 1 ≤ k) :
    Tendsto (fun M : ℕ ↦ H (Nat.sqrt ((M / k) ^ g)) / Real.log (M : ℝ))
      atTop (𝓝 (A * ((g : ℝ) / 2))) := by
  let Y : ℕ → ℕ := fun M ↦ Nat.sqrt ((M / k) ^ g)
  have hY_atTop : Tendsto Y atTop atTop :=
    (tendsto_sqrt_pow_atTop g hg).comp (tendsto_div_atTop_nat k hk)
  have heq : (fun M : ℕ ↦ H (Y M) / Real.log (M : ℝ)) =ᶠ[atTop]
      (fun M : ℕ ↦ (H (Y M) / Real.log ((Y M : ℕ) : ℝ)) *
        (Real.log ((Y M : ℕ) : ℝ) / Real.log ((M / k : ℕ) : ℝ)) *
        (Real.log ((M / k : ℕ) : ℝ) / Real.log (M : ℝ))) := by
    filter_upwards [eventually_ge_atTop (4 * k)] with M hM
    have hdiv := Nat.div_add_mod M k
    have hmod : M % k < k := Nat.mod_lt M (by omega)
    have hq : 4 ≤ M / k := by nlinarith
    have hq_pow : 4 ≤ (M / k) ^ g := by
      have h : (M / k) ^ 1 ≤ (M / k) ^ g := Nat.pow_le_pow_right (by omega) hg
      rw [pow_one] at h
      omega
    have hY_gt : 1 < Y M := by
      dsimp [Y]
      have h : (2 * 2).sqrt ≤ ((M / k) ^ g).sqrt := Nat.sqrt_le_sqrt hq_pow
      rw [Nat.sqrt_eq] at h
      omega
    have hlogY : (0 : ℝ) < Real.log ((Y M : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast hY_gt)
    have hlogq : (0 : ℝ) < Real.log ((M / k : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M / k))
    rw [div_mul_div_cancel₀ (ne_of_gt hlogY), div_mul_div_cancel₀ (ne_of_gt hlogq)]
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun M : ℕ ↦ H (Y M) / Real.log ((Y M : ℕ) : ℝ)) atTop (𝓝 A) :=
    hH.comp hY_atTop
  have h2 : Tendsto (fun M : ℕ ↦ Real.log ((Y M : ℕ) : ℝ) / Real.log ((M / k : ℕ) : ℝ))
      atTop (𝓝 ((g : ℝ) / 2)) :=
    (tendsto_log_sqrt_pow_div_log g hg).comp (tendsto_div_atTop_nat k hk)
  have h3 := tendsto_log_div_div_log k hk
  simpa using (h1.mul h2).mul h3

/-- **General-degree squeeze reduction of Erdős Problem 975**:
For any polynomial `f : ℤ[X]` of degree `g = f.natDegree ≥ 1` with `1 ≤ f.eval n` eventually,
if the divisor counts up to `Nat.sqrt ((C₁ * M) ^ g) + 1` and `Nat.sqrt ((M / k) ^ g)` have
their expected main-term asymptotics `(g / 2) * A` and `(1 - 2 / k) * ((g / 2) * A)`, then
`Erdos975Sum f x / (x * log x) → g * A`. -/
theorem erdos_975_tendsto_deg_mul_of_sqrt_divisors (f : ℤ[X])
    (hf_deg : f.natDegree ≠ 0) (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    {A : ℝ} (hA_pos : 0 < A)
    (h_upper_asymp : ∀ N₀ C₁ : ℕ, 1 ≤ C₁ → (∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ)) →
      Tendsto (fun M : ℕ ↦
        (∑ n ∈ Finset.Ico N₀ (M + 1),
          (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
            (· ≤ Nat.sqrt ((C₁ * M) ^ f.natDegree) + 1)).card : ℝ)) /
          ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 (((f.natDegree : ℝ) / 2) * A)))
    (h_lower_asymp : ∀ N₀ k : ℕ, 3 ≤ k → (∀ n ≥ N₀, 1 ≤ f.eval (n : ℤ)) →
      Tendsto (fun M : ℕ ↦
        (∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1),
          (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
            (· ≤ Nat.sqrt ((M / k) ^ f.natDegree))).card : ℝ)) /
          ((M : ℝ) * Real.log (M : ℝ)))
        atTop (𝓝 ((1 - 2 / (k : ℝ)) * (((f.natDegree : ℝ) / 2) * A)))) :
    Tendsto (fun x : ℝ ↦ erdos975SumAux f x / (x * Real.log x))
      atTop (𝓝 ((f.natDegree : ℝ) * A)) := by
  have hg : 1 ≤ f.natDegree := by omega
  have hg_pos : (0 : ℝ) < (f.natDegree : ℝ) := by positivity
  rcases exists_poly_growth_bounds f hf_deg hf_pos with
    ⟨N₀, C₁, _, hC₁_one, hN₀_pos, h_upper_pow, _, h_lower_pow⟩
  let g_fn : ℕ → ℝ := fun n ↦ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
  change Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Iic ⌊x⌋₊, g_fn n) / (x * Real.log x))
    atTop (𝓝 ((f.natDegree : ℝ) * A))
  rw [tendsto_sum_Iic_div_mul_log_iff N₀ g_fn ((f.natDegree : ℝ) * A)]
  refine tendsto_div_mul_log_of_tendsto_nat
    (fun M ↦ ∑ n ∈ Finset.Ico N₀ (M + 1), g_fn n) ((f.natDegree : ℝ) * A) ?_
  let Q : ℕ → ℝ := fun M ↦ (∑ n ∈ Finset.Ico N₀ (M + 1), g_fn n) / ((M : ℝ) * Real.log (M : ℝ))
  let U : ℕ → ℝ := fun M ↦
    2 * ((∑ n ∈ Finset.Ico N₀ (M + 1),
      (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
        (· ≤ Nat.sqrt ((C₁ * M) ^ f.natDegree) + 1)).card : ℝ)) /
      ((M : ℝ) * Real.log (M : ℝ)))
  have hU_tendsto : Tendsto U atTop (𝓝 ((f.natDegree : ℝ) * A)) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul
      (h_upper_asymp N₀ C₁ hC₁_one hN₀_pos)
    have h_alg : 2 * (((f.natDegree : ℝ) / 2) * A) = (f.natDegree : ℝ) * A := by ring
    rwa [h_alg] at h1
  have hQ_le_U : ∀ᶠ M : ℕ in atTop, Q M ≤ U M := by
    filter_upwards [eventually_ge_atTop (max N₀ 2)] with M hM
    have hM_N₀ : N₀ ≤ M := le_trans (le_max_left _ _) hM
    have hM_two : 2 ≤ M := le_trans (le_max_right _ _) hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hMlog_pos : (0 : ℝ) < (M : ℝ) * Real.log (M : ℝ) := mul_pos hM_pos hlog_pos
    dsimp [Q, U]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hMlog_pos)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn ↦ ?_)
    simp only [Finset.mem_Ico] at hn
    have heval_pos : 1 ≤ f.eval (n : ℤ) := hN₀_pos n hn.1
    have hm_pos : 1 ≤ ⌊f.eval (n : ℤ)⌋₊ := by
      rw [natFloor_int_eq_toNat _ (by omega)]
      omega
    have hm_le_pow : ⌊f.eval (n : ℤ)⌋₊ ≤ (C₁ * M) ^ f.natDegree :=
      h_upper_pow M hM_N₀ n (Finset.mem_Ico.mpr hn)
    have hpow_le_sq : (C₁ * M) ^ f.natDegree ≤
        (Nat.sqrt ((C₁ * M) ^ f.natDegree) + 1) ^ 2 := by
      rw [sq]
      exact le_of_lt (Nat.lt_succ_sqrt _)
    have hdiv_le := card_divisors_le_two_mul_card_filter_le hm_pos (le_trans hm_le_pow hpow_le_sq)
    have hsigma : σ 0 ⌊f.eval (n : ℤ)⌋₊ = (⌊f.eval (n : ℤ)⌋₊).divisors.card := by
      simp [ArithmeticFunction.sigma_apply]
    change (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤ _
    rw [hsigma]
    exact_mod_cast hdiv_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let cA : ℝ := (f.natDegree : ℝ) * A
  have hcA_pos : 0 < cA := mul_pos hg_pos hA_pos
  let k : ℕ := max 3 (⌈(4 * cA) / ε⌉₊ + 1)
  have hk_ge_3 : 3 ≤ k := le_max_left _ _
  have hk_gt : (4 * cA) / ε < (k : ℝ) := by
    have h1 : (4 * cA) / ε ≤ (⌈(4 * cA) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈(4 * cA) / ε⌉₊ < k := by dsimp [k]; omega
    have h2' : (⌈(4 * cA) / ε⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast h2
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2cA_lt : (2 * cA) / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hε).mp hk_gt
    linarith
  let L : ℕ → ℝ := fun M ↦
    2 * ((∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1),
      (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
        (· ≤ Nat.sqrt ((M / k) ^ f.natDegree))).card : ℝ)) /
      ((M : ℝ) * Real.log (M : ℝ)))
  have hL_tendsto : Tendsto L atTop (𝓝 ((1 - 2 / (k : ℝ)) * cA)) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul
      (h_lower_asymp N₀ k hk_ge_3 hN₀_pos)
    have h_alg : 2 * ((1 - 2 / (k : ℝ)) * (((f.natDegree : ℝ) / 2) * A)) =
        (1 - 2 / (k : ℝ)) * cA := by
      dsimp [cA]
      ring
    rwa [h_alg] at h1
  have hL_le_Q : ∀ᶠ M : ℕ in atTop, L M ≤ Q M := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hMlog_pos : (0 : ℝ) < (M : ℝ) * Real.log (M : ℝ) := mul_pos hM_pos hlog_pos
    dsimp [L, Q]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hMlog_pos)
    rw [Finset.mul_sum]
    have hsub : Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1) ⊆ Finset.Ico N₀ (M + 1) :=
      Finset.Ico_subset_Ico (by omega) le_rfl
    calc ∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1),
          2 * (((⌊f.eval (n : ℤ)⌋₊).divisors.filter
            (· ≤ Nat.sqrt ((M / k) ^ f.natDegree))).card : ℝ)
      _ ≤ ∑ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1), g_fn n := by
          refine Finset.sum_le_sum (fun n hn ↦ ?_)
          simp only [Finset.mem_Ico] at hn
          have hn_N₀ : N₀ ≤ n := by omega
          have hqk_le : M / k ≤ n / 2 := by omega
          have hsq_le : (Nat.sqrt ((M / k) ^ f.natDegree)) ^ 2 ≤ (M / k) ^ f.natDegree := by
            rw [sq]
            exact Nat.sqrt_le _
          have hpow_le : (M / k) ^ f.natDegree ≤ (n / 2) ^ f.natDegree :=
            Nat.pow_le_pow_left hqk_le f.natDegree
          have hsq_lt : (Nat.sqrt ((M / k) ^ f.natDegree)) ^ 2 < ⌊f.eval (n : ℤ)⌋₊ :=
            lt_of_le_of_lt (le_trans hsq_le hpow_le) (h_lower_pow n hn_N₀)
          have hdiv_ge := two_mul_card_filter_le_card_divisors hsq_lt
          have hsigma : σ 0 ⌊f.eval (n : ℤ)⌋₊ = (⌊f.eval (n : ℤ)⌋₊).divisors.card := by
            simp [ArithmeticFunction.sigma_apply]
          change _ ≤ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)
          rw [hsigma]
          exact_mod_cast hdiv_ge
      _ ≤ ∑ n ∈ Finset.Ico N₀ (M + 1), g_fn n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ by dsimp [g_fn]; positivity)
  have hU_ev := (Metric.tendsto_nhds.mp hU_tendsto) ε hε
  have hL_ev := (Metric.tendsto_nhds.mp hL_tendsto) (ε / 2) (half_pos hε)
  filter_upwards [hQ_le_U, hL_le_Q, hU_ev, hL_ev] with M hQU hLQ hU_dist hL_dist
  rw [Real.dist_eq] at hU_dist hL_dist ⊢
  have hU_high := (abs_lt.mp hU_dist).2
  have hL_low := (abs_lt.mp hL_dist).1
  have h_alg : (1 - 2 / (k : ℝ)) * cA = cA - (2 * cA) / (k : ℝ) := by ring
  change |Q M - cA| < ε
  rw [abs_lt]
  constructor <;> linarith

/-
## 4. Reduction of Divisor Discrepancy to Middle Divisors `d ∈ (c₀ * M, Y M]`
-/

theorem divisor_discrepancy_split_Ioc (f : ℤ[X]) (A B X₀ X₁ : ℕ)
    (hAB : A ≤ B) (hX₀ : 1 ≤ X₀)
    (hpos : ∀ n ∈ Finset.Ico A B, 1 ≤ f.eval (n : ℤ)) :
    |((∑ n ∈ Finset.Ico A B, (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ X₁)).card : ℝ)) -
        ((B - A : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ) / (d : ℝ))) -
      ∑ d ∈ Finset.Ioc X₀ X₁,
        (((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          ((B - A : ℕ) : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ))| ≤
      2 * (∑ d ∈ Finset.Icc 1 X₀, (polyRootCount f d : ℝ)) := by
  rw [sum_Ico_card_divisors_filter_le_eq f A B X₁ hpos]
  let term : ℕ → ℝ := fun d ↦
    ((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
      ((B - A : ℕ) : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ)
  have hsum_X₁ :
      (∑ d ∈ Finset.Icc 1 X₁,
        ((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ)) -
      ((B - A : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 X₁, (polyRootCount f d : ℝ) / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X₁, term d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ ↦ ?_)
    dsimp [term]
    ring
  rw [hsum_X₁]
  change |(∑ d ∈ Finset.Icc 1 X₁, term d) - ∑ d ∈ Finset.Ioc X₀ X₁, term d| ≤ _
  have hpart : Finset.Icc 1 X₁ = Finset.Icc 1 (min X₀ X₁) ∪ Finset.Ioc X₀ X₁ := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc, Nat.le_min]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (min X₀ X₁)) (Finset.Ioc X₀ X₁) := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.le_min] at hd₁ hd₂
    omega
  have hsplit_sum : (∑ d ∈ Finset.Icc 1 X₁, term d) - ∑ d ∈ Finset.Ioc X₀ X₁, term d =
      ∑ d ∈ Finset.Icc 1 (min X₀ X₁), term d := by
    rw [hpart, Finset.sum_union hdisj, add_sub_cancel_right]
  rw [hsplit_sum]
  have hBA_cast : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := Nat.cast_sub hAB
  have h_unif := sum_Icc_card_Ico_filter_dvd_eval_bounds_uniform f A B (min X₀ X₁) hAB
  rw [ ← hBA_cast] at h_unif
  have hsum_min :
      ∑ d ∈ Finset.Icc 1 (min X₀ X₁), term d =
      (∑ d ∈ Finset.Icc 1 (min X₀ X₁),
        ((((Finset.Ico A B).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ)) -
      ((B - A : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 (min X₀ X₁), (polyRootCount f d : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ ↦ ?_)
    dsimp [term]
    ring
  rw [hsum_min]
  refine le_trans h_unif ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ by positivity)
  exact Finset.Icc_subset_Icc le_rfl (Nat.min_le_left X₀ X₁)

theorem tendsto_small_root_sum_div_mul_log (f : ℤ[X]) {A : ℝ}
    (hA_sum : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A))
    (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    Tendsto (fun M : ℕ ↦
      (2 * (∑ d ∈ Finset.Icc 1 (c₀ * M), (polyRootCount f d : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0) := by
  have heq : (fun M : ℕ ↦
      (2 * (∑ d ∈ Finset.Icc 1 (c₀ * M), (polyRootCount f d : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) =ᶠ[atTop]
      (fun M : ℕ ↦
        (2 * (c₀ : ℝ)) *
          ((∑ d ∈ Finset.Icc 1 (c₀ * M), (polyRootCount f d : ℝ)) / ((c₀ * M : ℕ) : ℝ)) *
          (1 / Real.log (M : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    push_cast
    field_simp
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun M : ℕ ↦
      (∑ d ∈ Finset.Icc 1 (c₀ * M), (polyRootCount f d : ℝ)) / ((c₀ * M : ℕ) : ℝ))
      atTop (𝓝 A) :=
    hA_sum.comp (tendsto_mul_atTop_nat c₀ hc₀)
  have h2 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 := ((@tendsto_const_nhds _ _ _ (2 * (c₀ : ℝ)) _).mul h1).mul h2
  simpa using h3

theorem tendsto_divisor_discrepancy_of_tendsto_middle_Ioc (f : ℤ[X]) {A : ℝ}
    (hA_sum : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A))
    (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (L Y : ℕ → ℕ)
    (hL : ∀ᶠ M : ℕ in atTop, L M ≤ M + 1)
    (hpos : ∀ᶠ M : ℕ in atTop, ∀ n ∈ Finset.Ico (L M) (M + 1), 1 ≤ f.eval (n : ℤ))
    (hmid : Tendsto (fun M : ℕ ↦
      (∑ d ∈ Finset.Ioc (c₀ * M) (Y M),
        (((((Finset.Ico (L M) (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          ((M + 1 - L M : ℕ) : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      ((∑ n ∈ Finset.Ico (L M) (M + 1), (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ Y M)).card : ℝ)) -
        ((M + 1 - L M : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 (Y M), (polyRootCount f d : ℝ) / (d : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0) := by
  let D_tot : ℕ → ℝ := fun M ↦
    ((∑ n ∈ Finset.Ico (L M) (M + 1), (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ Y M)).card : ℝ)) -
      ((M + 1 - L M : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 (Y M), (polyRootCount f d : ℝ) / (d : ℝ))) /
      ((M : ℝ) * Real.log (M : ℝ))
  let D_mid : ℕ → ℝ := fun M ↦
    (∑ d ∈ Finset.Ioc (c₀ * M) (Y M),
      (((((Finset.Ico (L M) (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
        ((M + 1 - L M : ℕ) : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ))) /
      ((M : ℝ) * Real.log (M : ℝ))
  have hdiff_tendsto : Tendsto (fun M : ℕ ↦ D_tot M - D_mid M) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ M : ℕ in atTop,
        ‖(D_tot M - D_mid M) - 0‖ ≤
          (2 * (∑ d ∈ Finset.Icc 1 (c₀ * M), (polyRootCount f d : ℝ))) /
            ((M : ℝ) * Real.log (M : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2, hL, hpos] with M hM hLM hposM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < M))
      have hMlog_pos : (0 : ℝ) < (M : ℝ) * Real.log (M : ℝ) := mul_pos hM_pos hlog_pos
      rw [sub_zero, Real.norm_eq_abs]
      dsimp [D_tot, D_mid]
      rw [← sub_div, abs_div, abs_of_pos hMlog_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hMlog_pos)
      exact divisor_discrepancy_split_Ioc f (L M) (M + 1) (c₀ * M) (Y M) hLM (by nlinarith) hposM
    exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound
      (tendsto_small_root_sum_div_mul_log f hA_sum c₀ hc₀)
  have heq : D_tot = fun M : ℕ ↦ (D_tot M - D_mid M) + D_mid M := by
    ext M; ring
  have hmid' : Tendsto D_mid atTop (𝓝 0) := hmid
  have hsum := hdiff_tendsto.add hmid'
  rw [add_zero] at hsum
  change Tendsto D_tot atTop (𝓝 0)
  rwa [heq]

theorem tendsto_sum_Ico_divisors_filter_of_tendsto_middle_Ioc (f : ℤ[X]) {A α B : ℝ}
    (hA_sum : Tendsto (fun K : ℕ ↦ (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ)) / (K : ℝ))
      atTop (𝓝 A))
    (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (L Y : ℕ → ℕ)
    (hL : ∀ᶠ M : ℕ in atTop, L M ≤ M + 1)
    (hpos : ∀ᶠ M : ℕ in atTop, ∀ n ∈ Finset.Ico (L M) (M + 1), 1 ≤ f.eval (n : ℤ))
    (hα : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) - (L M : ℝ)) / (M : ℝ)) atTop (𝓝 α))
    (hH : Tendsto (fun M : ℕ ↦
      (∑ d ∈ Finset.Icc 1 (Y M), (polyRootCount f d : ℝ) / (d : ℝ)) / Real.log (M : ℝ))
      atTop (𝓝 B))
    (hmid : Tendsto (fun M : ℕ ↦
      (∑ d ∈ Finset.Ioc (c₀ * M) (Y M),
        (((((Finset.Ico (L M) (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          ((M + 1 - L M : ℕ) : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Ico (L M) (M + 1),
        (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ Y M)).card : ℝ)) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 (α * B)) := by
  have hdisc := tendsto_divisor_discrepancy_of_tendsto_middle_Ioc f hA_sum c₀ hc₀ L Y hL hpos hmid
  let S : ℕ → ℝ := fun M ↦
    (∑ n ∈ Finset.Ico (L M) (M + 1),
      (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ Y M)).card : ℝ)) /
      ((M : ℝ) * Real.log (M : ℝ))
  let main : ℕ → ℝ := fun M ↦
    ((((M + 1 : ℕ) : ℝ) - (L M : ℝ)) / (M : ℝ)) *
      ((∑ d ∈ Finset.Icc 1 (Y M), (polyRootCount f d : ℝ) / (d : ℝ)) / Real.log (M : ℝ))
  let D_tot : ℕ → ℝ := fun M ↦
    ((∑ n ∈ Finset.Ico (L M) (M + 1), (((⌊f.eval (n : ℤ)⌋₊).divisors.filter (· ≤ Y M)).card : ℝ)) -
      ((M + 1 - L M : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 (Y M), (polyRootCount f d : ℝ) / (d : ℝ))) /
      ((M : ℝ) * Real.log (M : ℝ))
  have hmain : Tendsto main atTop (𝓝 (α * B)) := hα.mul hH
  have hdisc' : Tendsto D_tot atTop (𝓝 0) := hdisc
  have heq : S =ᶠ[atTop] fun M : ℕ ↦ main M + D_tot M := by
    filter_upwards [hL] with M hLM
    dsimp [S, main, D_tot]
    rw [Nat.cast_sub hLM, div_mul_div_comm, ← add_div]
    ring
  change Tendsto S atTop (𝓝 (α * B))
  rw [tendsto_congr' heq]
  have hsum := hmain.add hdisc'
  rwa [add_zero] at hsum

/-- **Master Reduction of Erdős Problem 975 to Middle-Divisor Discrepancy**:
For any irreducible `f : ℤ[X]` with `f.natDegree ≠ 0` and `∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n`,
`Erdos975Sum f x / (x * log x)` converges to `(f.natDegree : ℝ) * A > 0` provided the
middle-divisor discrepancy over `d ∈ (c₀ * M, Y M]` (with `Y M ≤ √((C₁ * M)^g) + 1`) is
`o(M * log M)`. -/
theorem erdos_975_of_tendsto_middle_discrepancy (f : ℤ[X])
    (hf_deg : f.natDegree ≠ 0) (hf_irr : Irreducible f)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (h_mid : ∀ (C₁ : ℕ) (L Y : ℕ → ℕ), 1 ≤ C₁ →
      (∀ᶠ M : ℕ in atTop, L M ≤ M + 1) →
      (∀ᶠ M : ℕ in atTop, Y M ≤ Nat.sqrt ((C₁ * M) ^ f.natDegree) + 1) →
      Tendsto (fun M : ℕ ↦
        (∑ d ∈ Finset.Ioc ((C₁ + 1) * M) (Y M),
          (((((Finset.Ico (L M) (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
            ((M + 1 - L M : ℕ) : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ))) /
          ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0)) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ erdos975SumAux f x / (x * Real.log x)) atTop (𝓝 c) := by
  have hg : 1 ≤ f.natDegree := by omega
  have hg_pos : (0 : ℝ) < (f.natDegree : ℝ) := by positivity
  rcases exists_tendsto_sum_polyRootCount_div f hf_deg hf_irr with ⟨A, hA_pos, hA_sum⟩
  have hH_base : Tendsto (fun K : ℕ ↦
      (∑ d ∈ Finset.Icc 1 K, (polyRootCount f d : ℝ) / (d : ℝ)) / Real.log (K : ℝ))
      atTop (𝓝 A) :=
    tendsto_sum_div_log_of_tendsto_sum_div (fun d ↦ (polyRootCount f d : ℝ)) A hA_sum
  refine ⟨(f.natDegree : ℝ) * A, mul_pos hg_pos hA_pos, ?_⟩
  refine erdos_975_tendsto_deg_mul_of_sqrt_divisors f hf_deg hf_pos hA_pos ?_ ?_
  · intro N₀ C₁ hC₁ hpos
    have hL : ∀ᶠ M : ℕ in atTop, N₀ ≤ M + 1 := by
      filter_upwards [eventually_ge_atTop N₀] with M hM; omega
    have hpos' : ∀ᶠ M : ℕ in atTop, ∀ n ∈ Finset.Ico N₀ (M + 1), 1 ≤ f.eval (n : ℤ) :=
      Eventually.of_forall (fun M n hn ↦ hpos n (Finset.mem_Ico.mp hn).1)
    have hα : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) - (N₀ : ℝ)) / (M : ℝ)) atTop (𝓝 1) := by
      have heq : (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) - (N₀ : ℝ)) / (M : ℝ)) =ᶠ[atTop]
          (fun M : ℕ ↦ 1 + (1 - (N₀ : ℝ)) / (M : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        push_cast; field_simp; ring
      rw [tendsto_congr' heq]
      have hzero : Tendsto (fun M : ℕ ↦ (1 - (N₀ : ℝ)) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hzero
    have hH := tendsto_H_sqrt_mul_pow_succ_div_log hH_base f.natDegree C₁ hg hC₁
    have hmid := h_mid C₁ (fun _ ↦ N₀) (fun M ↦ Nat.sqrt ((C₁ * M) ^ f.natDegree) + 1)
      hC₁ hL (Eventually.of_forall (fun _ ↦ le_rfl))
    have hres := tendsto_sum_Ico_divisors_filter_of_tendsto_middle_Ioc f hA_sum (C₁ + 1) (by omega)
      (fun _ ↦ N₀) (fun M ↦ Nat.sqrt ((C₁ * M) ^ f.natDegree) + 1) hL hpos' hα hH hmid
    have halg : (1 : ℝ) * (A * ((f.natDegree : ℝ) / 2)) = ((f.natDegree : ℝ) / 2) * A := by ring
    rwa [halg] at hres
  · intro N₀ k hk hpos
    have hL : ∀ᶠ M : ℕ in atTop, 2 * (M / k) + N₀ + 2 ≤ M + 1 := by
      filter_upwards [eventually_ge_atTop (3 * (N₀ + 2))] with M hM
      have h1 : M / k ≤ M / 3 := Nat.div_le_div_left hk (by omega)
      omega
    have hpos' : ∀ᶠ M : ℕ in atTop, ∀ n ∈ Finset.Ico (2 * (M / k) + N₀ + 2) (M + 1),
        1 ≤ f.eval (n : ℤ) :=
      Eventually.of_forall (fun M n hn ↦ by
        have := (Finset.mem_Ico.mp hn).1
        exact hpos n (by omega))
    have hα := tendsto_sub_div_k_div_M N₀ k (by omega)
    have hH := tendsto_H_sqrt_div_pow_div_log hH_base f.natDegree k hg (by omega)
    have hY_le : ∀ᶠ M : ℕ in atTop,
        Nat.sqrt ((M / k) ^ f.natDegree) ≤ Nat.sqrt ((1 * M) ^ f.natDegree) + 1 := by
      filter_upwards [eventually_ge_atTop 1] with M _
      have hqk_le : M / k ≤ 1 * M := by rw [one_mul]; exact Nat.div_le_self M k
      have hpow_le : (M / k) ^ f.natDegree ≤ (1 * M) ^ f.natDegree :=
        Nat.pow_le_pow_left hqk_le f.natDegree
      have hsqrt_le := Nat.sqrt_le_sqrt hpow_le
      omega
    have hmid := h_mid 1 (fun M ↦ 2 * (M / k) + N₀ + 2)
      (fun M ↦ Nat.sqrt ((M / k) ^ f.natDegree)) le_rfl hL hY_le
    have hres := tendsto_sum_Ico_divisors_filter_of_tendsto_middle_Ioc f hA_sum 2 (by omega)
      (fun M ↦ 2 * (M / k) + N₀ + 2) (fun M ↦ Nat.sqrt ((M / k) ^ f.natDegree))
      hL hpos' hα hH hmid
    have halg : (1 - 2 / (k : ℝ)) * (A * ((f.natDegree : ℝ) / 2)) =
        (1 - 2 / (k : ℝ)) * (((f.natDegree : ℝ) / 2) * A) := by ring
    rwa [halg] at hres

/-- **Unconditional proof of Erdős Problem 975 for all `f.natDegree ≤ 2`** via the master
middle-divisor discrepancy reduction (since the middle-divisor range `((C₁ + 1) * M, Y M]` is
empty whenever `f.natDegree ≤ 2` and `M ≥ 1`). -/
theorem erdos_975_of_natDegree_le_two (f : ℤ[X])
    (hf_deg : f.natDegree ≠ 0) (hf_le : f.natDegree ≤ 2) (hf_irr : Irreducible f)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ erdos975SumAux f x / (x * Real.log x)) atTop (𝓝 c) := by
  refine erdos_975_of_tendsto_middle_discrepancy f hf_deg hf_irr hf_pos ?_
  intro C₁ L Y hC₁ _ hY
  have heq : (fun M : ℕ ↦
      (∑ d ∈ Finset.Ioc ((C₁ + 1) * M) (Y M),
        (((((Finset.Ico (L M) (M + 1)).filter (fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℕ) : ℝ) -
          ((M + 1 - L M : ℕ) : ℝ) * (polyRootCount f d : ℝ) / (d : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) =ᶠ[atTop] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hY] with M hM hYM
    have hpow : (C₁ * M) ^ f.natDegree ≤ (C₁ * M) ^ 2 :=
      Nat.pow_le_pow_right (by nlinarith) hf_le
    have hsqrt : Nat.sqrt ((C₁ * M) ^ f.natDegree) ≤ C₁ * M := by
      have h := Nat.sqrt_le_sqrt hpow
      rwa [sq, Nat.sqrt_eq] at h
    have hYM_le : Y M ≤ (C₁ + 1) * M := by nlinarith
    have hempty : Finset.Ioc ((C₁ + 1) * M) (Y M) = ∅ :=
      Finset.Ioc_eq_empty_of_le hYM_le
    simp [hempty]
  rw [tendsto_congr' heq]
  exact tendsto_const_nhds

/-
### Section 5: Horner-Basis Algebraic Identities for Higher-Degree Order Ideals

In the full Horner basis `ξ₀ = 1, ξ₁ = η + c₂, ξ₂ = η² + c₂ η + c₁` of the cubic order
`ℤ[η]/(η³ + c₂ η² + c₁ η + c₀)`, the product `α β` of `α = a₀ ξ₀ + a₁ ξ₁ + a₂ ξ₂` and
`β = b₀ ξ₀ + b₁ ξ₁ + b₂ ξ₂` has coordinates `(A₀, A₁, A₂)` where:
* `A₂ = a₀ b₂ + a₂ b₀ + a₁ b₁ + c₂ (a₁ b₂ + a₂ b₁) + c₁ a₂ b₂`,
* `A₁ = a₀ b₁ + a₁ b₀ + c₂ a₁ b₁ - c₀ a₂ b₂`,
* `A₀ = a₀ b₀ - c₁ a₁ b₁ - c₀ (a₁ b₂ + a₂ b₁)`.

Eliminating `(a₀, b₀)` from the order-ideal factorization `α β = m (X - ξ₁)`
(i.e. `A₂ = 0, A₁ = -m, A₀ = m X`) yields exact divisor and norm identities in terms of
`s₂(α) = a₁² - a₀ a₂`, `s₁(α) = -a₀ a₁ - c₂ a₁² - c₁ a₁ a₂ - c₀ a₂²`,
`Δ = a₂ b₁ - a₁ b₂`, and the homogenized binary cubic form
`F(u, v) = u³ + c₂ u² v + c₁ u v² + c₀ v³`.
-/

/-- Fundamental Horner syzygy `a₂ s₁(α) - a₁ s₂(α) = -F(a₁, a₂)` independent of `a₀`. -/
theorem cubic_horner_s2_s1_identity (c₀ c₁ c₂ a₀ a₁ a₂ : ℤ) :
    let s₂ := a₁ ^ 2 - a₀ * a₂
    let s₁ := -a₀ * a₁ - c₂ * a₁ ^ 2 - c₁ * a₁ * a₂ - c₀ * a₂ ^ 2
    let F_a := a₁ ^ 3 + c₂ * a₁ ^ 2 * a₂ + c₁ * a₁ * a₂ ^ 2 + c₀ * a₂ ^ 3
    a₂ * s₁ - a₁ * s₂ = -F_a := by
  intro s₂ s₁ F_a
  ring

/-- Exact 4-variable divisor identity eliminating `(a₀, b₀)` from `A₂ = 0, A₁ = -m`:
`Δ s₂(α) - (m a₂² - F(a₁, a₂) b₂) = a₁ a₂ A₂ - a₂² (A₁ + m)`. -/
theorem cubic_horner_divisor_identity (c₀ c₁ c₂ a₀ a₁ a₂ b₀ b₁ b₂ m : ℤ) :
    let A₂ := a₀ * b₂ + a₂ * b₀ + a₁ * b₁ + c₂ * (a₁ * b₂ + a₂ * b₁) + c₁ * a₂ * b₂
    let A₁ := a₀ * b₁ + a₁ * b₀ + c₂ * a₁ * b₁ - c₀ * a₂ * b₂
    let s₂_a := a₁ ^ 2 - a₀ * a₂
    let Δ := a₂ * b₁ - a₁ * b₂
    let F_a := a₁ ^ 3 + c₂ * a₁ ^ 2 * a₂ + c₁ * a₁ * a₂ ^ 2 + c₀ * a₂ ^ 3
    Δ * s₂_a - (m * a₂ ^ 2 - F_a * b₂) = a₁ * a₂ * A₂ - a₂ ^ 2 * (A₁ + m) := by
  intro A₂ A₁ s₂_a Δ F_a
  ring

/-- Dual 4-variable divisor identity for `s₂(β) = b₁² - b₀ b₂`:
`(-Δ) s₂(β) - (m b₂² - F(b₁, b₂) a₂) = b₁ b₂ A₂ - b₂² (A₁ + m)`. -/
theorem cubic_horner_dual_divisor_identity (c₀ c₁ c₂ a₀ a₁ a₂ b₀ b₁ b₂ m : ℤ) :
    let A₂ := a₀ * b₂ + a₂ * b₀ + a₁ * b₁ + c₂ * (a₁ * b₂ + a₂ * b₁) + c₁ * a₂ * b₂
    let A₁ := a₀ * b₁ + a₁ * b₀ + c₂ * a₁ * b₁ - c₀ * a₂ * b₂
    let s₂_b := b₁ ^ 2 - b₀ * b₂
    let Δ := a₂ * b₁ - a₁ * b₂
    let F_b := b₁ ^ 3 + c₂ * b₁ ^ 2 * b₂ + c₁ * b₁ * b₂ ^ 2 + c₀ * b₂ ^ 3
    (-Δ) * s₂_b - (m * b₂ ^ 2 - F_b * a₂) = b₁ * b₂ * A₂ - b₂ ^ 2 * (A₁ + m) := by
  intro A₂ A₁ s₂_b Δ F_b
  ring

/-- Universal coefficient-free identity `a₂ b₂ A₀ - (a₂ b₁ + a₁ b₂) A₁ + a₁ b₁ A₂ = s₂(α) s₂(β)`,
giving `s₂(α) s₂(β) = m (a₂ b₂ X + a₂ b₁ + a₁ b₂)` when `A₂ = 0, A₁ = -m, A₀ = m X`. -/
theorem cubic_horner_product_s2_identity (c₀ c₁ c₂ a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    let A₂ := a₀ * b₂ + a₂ * b₀ + a₁ * b₁ + c₂ * (a₁ * b₂ + a₂ * b₁) + c₁ * a₂ * b₂
    let A₁ := a₀ * b₁ + a₁ * b₀ + c₂ * a₁ * b₁ - c₀ * a₂ * b₂
    let A₀ := a₀ * b₀ - c₁ * a₁ * b₁ - c₀ * (a₁ * b₂ + a₂ * b₁)
    let s₂_a := a₁ ^ 2 - a₀ * a₂
    let s₂_b := b₁ ^ 2 - b₀ * b₂
    a₂ * b₂ * A₀ - (a₂ * b₁ + a₁ * b₂) * A₁ + a₁ * b₁ * A₂ = s₂_a * s₂_b := by
  intro A₂ A₁ A₀ s₂_a s₂_b
  ring

/-- Exact norm factorization `F(s₁(α), s₂(α)) = -F(a₁, a₂) N(α)` in the full Horner basis. -/
theorem cubic_horner_norm_s1_s2_identity (c₀ c₁ c₂ a₀ a₁ a₂ : ℤ) :
    let s₂ := a₁ ^ 2 - a₀ * a₂
    let s₁ := -a₀ * a₁ - c₂ * a₁ ^ 2 - c₁ * a₁ * a₂ - c₀ * a₂ ^ 2
    let s₀ := a₀ ^ 2 + 2 * c₂ * a₀ * a₁ + c₁ * a₀ * a₂ + c₂ ^ 2 * a₁ ^ 2 +
      (c₀ + c₁ * c₂) * a₁ * a₂ + c₀ * c₂ * a₂ ^ 2
    let N_a := a₀ * s₀ - (c₁ * a₁ + c₀ * a₂) * s₁ - c₀ * a₁ * s₂
    let F_a := a₁ ^ 3 + c₂ * a₁ ^ 2 * a₂ + c₁ * a₁ * a₂ ^ 2 + c₀ * a₂ ^ 3
    let F_s := s₁ ^ 3 + c₂ * s₁ ^ 2 * s₂ + c₁ * s₁ * s₂ ^ 2 + c₀ * s₂ ^ 3
    F_s = -F_a * N_a := by
  intro s₂ s₁ s₀ N_a F_a F_s
  ring

/-- Exact linear-progression elimination identity for `X` (`A₀ + c₂ A₁ = m X`):
`F(a₁, a₂) (A₀ + c₂ A₁) + Δ N(α) = -A₁ (a₁ s₁(α) - a₂ s₀(α)) - A₂ (a₀² a₁ + c₂ a₀ a₁² - c₀ a₀ a₂² + c₁ a₁³ + 2 c₀ a₁² a₂)`. -/
theorem cubic_horner_n_identity (c₀ c₁ c₂ a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    let A₂ := a₀ * b₂ + a₂ * b₀ + a₁ * b₁ + c₂ * (a₁ * b₂ + a₂ * b₁) + c₁ * a₂ * b₂
    let A₁ := a₀ * b₁ + a₁ * b₀ + c₂ * a₁ * b₁ - c₀ * a₂ * b₂
    let A₀ := a₀ * b₀ - c₁ * a₁ * b₁ - c₀ * (a₁ * b₂ + a₂ * b₁)
    let s₂ := a₁ ^ 2 - a₀ * a₂
    let s₁ := -a₀ * a₁ - c₂ * a₁ ^ 2 - c₁ * a₁ * a₂ - c₀ * a₂ ^ 2
    let s₀ := a₀ ^ 2 + 2 * c₂ * a₀ * a₁ + c₁ * a₀ * a₂ + c₂ ^ 2 * a₁ ^ 2 +
      (c₀ + c₁ * c₂) * a₁ * a₂ + c₀ * c₂ * a₂ ^ 2
    let N_a := a₀ * s₀ - (c₁ * a₁ + c₀ * a₂) * s₁ - c₀ * a₁ * s₂
    let Δ := a₂ * b₁ - a₁ * b₂
    let F_a := a₁ ^ 3 + c₂ * a₁ ^ 2 * a₂ + c₁ * a₁ * a₂ ^ 2 + c₀ * a₂ ^ 3
    let R_a := a₀ ^ 2 * a₁ + c₂ * a₀ * a₁ ^ 2 - c₀ * a₀ * a₂ ^ 2 + c₁ * a₁ ^ 3 + 2 * c₀ * a₁ ^ 2 * a₂
    F_a * (A₀ + c₂ * A₁) + Δ * N_a = -A₁ * (a₁ * s₁ - a₂ * s₀) - A₂ * R_a := by
  intro A₂ A₁ A₀ s₂ s₁ s₀ N_a Δ F_a R_a
  ring

/-- Exact polynomial identity for `a₂³ N(α)` in terms of `(a₁, a₂, s₂)`:
`a₂³ N(α) = F(a₁, a₂)² - P₁ F(a₁, a₂) s₂ + P₂ s₂² - s₂³`. -/
theorem cubic_horner_a2_cubed_norm_identity (c₀ c₁ c₂ a₀ a₁ a₂ : ℤ) :
    let s₂ := a₁ ^ 2 - a₀ * a₂
    let s₁ := -a₀ * a₁ - c₂ * a₁ ^ 2 - c₁ * a₁ * a₂ - c₀ * a₂ ^ 2
    let s₀ := a₀ ^ 2 + 2 * c₂ * a₀ * a₁ + c₁ * a₀ * a₂ + c₂ ^ 2 * a₁ ^ 2 +
      (c₀ + c₁ * c₂) * a₁ * a₂ + c₀ * c₂ * a₂ ^ 2
    let N_a := a₀ * s₀ - (c₁ * a₁ + c₀ * a₂) * s₁ - c₀ * a₁ * s₂
    let F_a := a₁ ^ 3 + c₂ * a₁ ^ 2 * a₂ + c₁ * a₁ * a₂ ^ 2 + c₀ * a₂ ^ 3
    let P₁ := 3 * a₁ + c₂ * a₂
    let P₂ := 3 * a₁ ^ 2 + 2 * c₂ * a₁ * a₂ + c₁ * a₂ ^ 2
    a₂ ^ 3 * N_a = F_a ^ 2 - P₁ * F_a * s₂ + P₂ * s₂ ^ 2 - s₂ ^ 3 := by
  intro s₂ s₁ s₀ N_a F_a P₁ P₂
  ring

/-- Exact polynomial identity for `a₂³ (A₀ + c₂ A₁)` in terms of `(a₁, a₂, s₂, Δ, b₂)`:
`a₂³ (A₀ + c₂ A₁) - (-A₁ a₁ a₂² - F_a (Δ + P₁ b₂) + s₂ (P₂ - s₂) b₂) = a₂ (a₀ a₂ + a₁² + c₂ a₁ a₂) A₂`. -/
theorem cubic_horner_a2_cubed_n_identity (c₀ c₁ c₂ a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    let A₂ := a₀ * b₂ + a₂ * b₀ + a₁ * b₁ + c₂ * (a₁ * b₂ + a₂ * b₁) + c₁ * a₂ * b₂
    let A₁ := a₀ * b₁ + a₁ * b₀ + c₂ * a₁ * b₁ - c₀ * a₂ * b₂
    let A₀ := a₀ * b₀ - c₁ * a₁ * b₁ - c₀ * (a₁ * b₂ + a₂ * b₁)
    let s₂ := a₁ ^ 2 - a₀ * a₂
    let Δ := a₂ * b₁ - a₁ * b₂
    let F_a := a₁ ^ 3 + c₂ * a₁ ^ 2 * a₂ + c₁ * a₁ * a₂ ^ 2 + c₀ * a₂ ^ 3
    let P₁ := 3 * a₁ + c₂ * a₂
    let P₂ := 3 * a₁ ^ 2 + 2 * c₂ * a₁ * a₂ + c₁ * a₂ ^ 2
    a₂ ^ 3 * (A₀ + c₂ * A₁) - (-A₁ * a₁ * a₂ ^ 2 - F_a * (Δ + P₁ * b₂) + s₂ * (P₂ - s₂) * b₂) =
      a₂ * (a₀ * a₂ + a₁ ^ 2 + c₂ * a₁ * a₂) * A₂ := by
  intro A₂ A₁ A₀ s₂ Δ F_a P₁ P₂
  ring

/-- Exact `2 × 2` linear system for `(b₁, b₂)` in terms of `s(α) = (s₀, s₁, s₂)`:
`s₁ b₂ - s₂ b₁ = a₂ A₁ - a₁ A₂` and `b₁ s₁ - b₂ s₀ = a₂ (A₀ + c₂ A₁) - (a₀ + c₂ a₁) A₂`. -/
theorem cubic_horner_s_cross_b_identities (c₀ c₁ c₂ a₀ a₁ a₂ b₀ b₁ b₂ : ℤ) :
    let A₂ := a₀ * b₂ + a₂ * b₀ + a₁ * b₁ + c₂ * (a₁ * b₂ + a₂ * b₁) + c₁ * a₂ * b₂
    let A₁ := a₀ * b₁ + a₁ * b₀ + c₂ * a₁ * b₁ - c₀ * a₂ * b₂
    let A₀ := a₀ * b₀ - c₁ * a₁ * b₁ - c₀ * (a₁ * b₂ + a₂ * b₁)
    let s₂ := a₁ ^ 2 - a₀ * a₂
    let s₁ := -a₀ * a₁ - c₂ * a₁ ^ 2 - c₁ * a₁ * a₂ - c₀ * a₂ ^ 2
    let s₀ := a₀ ^ 2 + 2 * c₂ * a₀ * a₁ + c₁ * a₀ * a₂ + c₂ ^ 2 * a₁ ^ 2 +
      (c₀ + c₁ * c₂) * a₁ * a₂ + c₀ * c₂ * a₂ ^ 2
    (s₁ * b₂ - s₂ * b₁ = a₂ * A₁ - a₁ * A₂) ∧
      (b₁ * s₁ - b₂ * s₀ = a₂ * (A₀ + c₂ * A₁) - (a₀ + c₂ * a₁) * A₂) := by
  intro A₂ A₁ A₀ s₂ s₁ s₀
  constructor <;> ring

/-
### Section 6: Base-`n` Non-Vanishing and Finite Pigeonhole Polynomial Construction
-/

/-- **Base-`n` Non-Vanishing Lemma**:
If `a : Fin m → ℤ` has `|a i| < n` for all `i` and `∑ i : Fin m, a i * n ^ (i : ℕ) = 0`,
then `a i = 0` for all `i`. -/
theorem base_n_sum_eq_zero_of_abs_lt :
    ∀ (m : ℕ) (n : ℤ) (a : Fin m → ℤ),
      (∀ i : Fin m, |a i| < n) →
      (∑ i : Fin m, a i * n ^ (i : ℕ)) = 0 →
      ∀ i : Fin m, a i = 0
  | 0, _, _, _, _, i => Fin.elim0 i
  | m + 1, n, a, habs, hsum, i => by
      have hn_pos : 0 < n := lt_of_le_of_lt (abs_nonneg (a 0)) (habs 0)
      have hsplit : (∑ j : Fin (m + 1), a j * n ^ (j : ℕ)) =
          a 0 + n * ∑ j : Fin m, a j.succ * n ^ (j : ℕ) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ ↦ by ring)
      rw [hsplit] at hsum
      have hdvd : n ∣ a 0 := ⟨-(∑ j : Fin m, a j.succ * n ^ (j : ℕ)), by linarith⟩
      rcases hdvd with ⟨q, hq⟩
      have ha0 : a 0 = 0 := by
        by_contra hne
        have hq_ne : q ≠ 0 := by
          intro hq0; rw [hq0, mul_zero] at hq; exact hne hq
        have hq_pos : 1 ≤ |q| := Int.one_le_abs hq_ne
        have habs_eq : |a 0| = n * |q| := by
          rw [hq, abs_mul, abs_of_pos hn_pos]
        have hle : n ≤ |a 0| := by nlinarith
        linarith [habs 0]
      have htail : (∑ j : Fin m, a j.succ * n ^ (j : ℕ)) = 0 := by
        rw [ha0, zero_add] at hsum
        rcases mul_eq_zero.mp hsum with hn0 | htail0
        · omega
        · exact htail0
      have hrec := base_n_sum_eq_zero_of_abs_lt m n (fun j ↦ a j.succ)
        (fun j ↦ habs j.succ) htail
      refine Fin.cases ha0 (fun j ↦ hrec j) i

/-- **Finite Pigeonhole Construction of Short Divisible Polynomials**:
For any `m d B : ℕ` with `1 ≤ d` and `d < (B + 1) ^ m`, and any `n : ℤ`, there exists a nonzero
tuple `a : Fin m → ℤ` with `|a i| ≤ B` for all `i` such that
`(d : ℤ) ∣ ∑ i : Fin m, a i * n ^ (i : ℕ)`. -/
theorem exists_short_poly_dvd_of_card_lt (m d B : ℕ) (hd : 1 ≤ d) (hcard : d < (B + 1) ^ m)
    (n : ℤ) :
    ∃ a : Fin m → ℤ, (∃ i : Fin m, a i ≠ 0) ∧ (∀ i : Fin m, |a i| ≤ (B : ℤ)) ∧
      (d : ℤ) ∣ ∑ i : Fin m, a i * n ^ (i : ℕ) := by
  have : NeZero d := ⟨by omega⟩
  let φ : (Fin m → Fin (B + 1)) → ZMod d :=
    fun u ↦ ∑ i : Fin m, ((u i : ℕ) : ZMod d) * (n : ZMod d) ^ (i : ℕ)
  have hcard_zmod : Fintype.card (ZMod d) < Fintype.card (Fin m → Fin (B + 1)) := by
    simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin]
    exact hcard
  rcases Fintype.exists_ne_map_eq_of_card_lt φ hcard_zmod with ⟨u, v, huv_ne, huv_eq⟩
  let a : Fin m → ℤ := fun i ↦ ((u i : ℕ) : ℤ) - ((v i : ℕ) : ℤ)
  refine ⟨a, ?_, ?_, ?_⟩
  · have hex : ∃ i : Fin m, u i ≠ v i := by
      by_contra! hall
      exact huv_ne (funext hall)
    rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    dsimp [a]
    intro hzero
    apply hi
    ext
    omega
  · intro i
    dsimp [a]
    have hu : (u i : ℕ) ≤ B := Nat.lt_succ_iff.mp (u i).isLt
    have hv : (v i : ℕ) ≤ B := Nat.lt_succ_iff.mp (v i).isLt
    rw [abs_le]
    constructor <;> omega
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hdiff : (∑ i : Fin m, (((u i : ℕ) : ZMod d) - ((v i : ℕ) : ZMod d)) * (n : ZMod d) ^ (i : ℕ)) =
        φ u - φ v := by
      dsimp [φ]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ ↦ by ring)
    dsimp [a]
    push_cast
    rw [hdiff, huv_eq, sub_self]

/-- Combining `exists_short_poly_dvd_of_card_lt` and `base_n_sum_eq_zero_of_abs_lt`:
when `(B : ℤ) < n`, the short polynomial evaluation `∑ i : Fin m, a i * n ^ (i : ℕ)` is a
**nonzero** multiple of `d`. -/
theorem exists_short_poly_mul_eq_of_card_lt (m d B : ℕ) (hd : 1 ≤ d) (hcard : d < (B + 1) ^ m)
    (n : ℤ) (hBn : (B : ℤ) < n) :
    ∃ (a : Fin m → ℤ) (k : ℤ),
      (∃ i : Fin m, a i ≠ 0) ∧ (∀ i : Fin m, |a i| ≤ (B : ℤ)) ∧ k ≠ 0 ∧
      (∑ i : Fin m, a i * n ^ (i : ℕ)) = (d : ℤ) * k := by
  rcases exists_short_poly_dvd_of_card_lt m d B hd hcard n with ⟨a, hne, habs, k, hk⟩
  refine ⟨a, k, hne, habs, ?_, hk⟩
  intro hk0
  rw [hk0, mul_zero] at hk
  rcases hne with ⟨i, hi⟩
  exact hi (base_n_sum_eq_zero_of_abs_lt m n a (fun j ↦ lt_of_le_of_lt (habs j) hBn) hk i)

/-- **Universal Adjugate Factorization in a PowerBasis Algebra**:
For any `pb : PowerBasis R S` with `0 < pb.dim` and any `x : S`, the explicit adjugate element
`y = pb.basis.equivFun.symm (fun i ↦ (Algebra.leftMulMatrix pb.basis x).adjugate i ⟨0, hdim⟩)`
satisfies `x * y = algebraMap R S (Algebra.norm R x)`. -/
theorem mul_adjugate_powerBasis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (pb : PowerBasis R S) (hdim : 0 < pb.dim) (x : S) :
    let i₀ : Fin pb.dim := ⟨0, hdim⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let y : S := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
    x * y = algebraMap R S (Algebra.norm R x) := by
  intro i₀ M y
  have hb0 : pb.basis i₀ = 1 := by
    rw [pb.basis_eq_pow]
    simp [i₀]
  apply pb.basis.equivFun.injective
  ext i
  have h1 : pb.basis.equivFun (x * y) i = (M.mulVec (pb.basis.repr y)) i := by
    change (pb.basis.repr (x * y)) i = _
    rw [← Algebra.leftMulMatrix_mulVec_repr]
  have hy_repr : pb.basis.repr y = fun j ↦ M.adjugate j i₀ := by
    change pb.basis.equivFun (pb.basis.equivFun.symm _) = _
    exact pb.basis.equivFun.apply_symm_apply _
  rw [h1, hy_repr]
  have hmul : (M.mulVec (fun j ↦ M.adjugate j i₀)) i = (M * M.adjugate) i i₀ := rfl
  rw [hmul, Matrix.mul_adjugate, Algebra.norm_eq_matrix_det pb.basis]
  have hrhs : algebraMap R S M.det = M.det • pb.basis i₀ := by
    rw [hb0, Algebra.smul_def, mul_one]
  rw [hrhs, map_smul, Pi.smul_apply, Module.Basis.equivFun_self]
  simp [Matrix.one_apply, eq_comm]

/-- **Norm Divisibility in `AdjoinRoot P`**:
If `P : ℤ[X]` is monic of degree `g ≥ 1`, `(d : ℤ) ∣ P.eval N`, and
`(d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)`, then `(d : ℤ)` divides the algebraic norm
`Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ))`. -/
theorem dvd_norm_adjoinRoot_of_dvd_eval {P : ℤ[X]} (hmonic : P.Monic) (hdeg : 0 < P.natDegree)
    (d : ℕ) (hd : 1 ≤ d) (N : ℤ) (a : Fin P.natDegree → ℤ)
    (hP_dvd : (d : ℤ) ∣ P.eval N)
    (ha_dvd : (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) :
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    (d : ℤ) ∣ Algebra.norm ℤ x := by
  intro x
  have : NeZero d := ⟨by omega⟩
  let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  have hP_zmod : P.eval₂ φ (N : ZMod d) = 0 := by
    have hev : P.eval₂ φ (N : ZMod d) = φ (P.eval N) := by
      have h := (Polynomial.hom_eval₂ P (RingHom.id ℤ) φ N).symm
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at h
      exact h
    rw [hev]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval N) d).mpr hP_dvd
  let ψ : AdjoinRoot P →+* ZMod d := AdjoinRoot.lift φ (N : ZMod d) hP_zmod
  let pb := AdjoinRoot.powerBasis' hmonic
  have hdim : 0 < pb.dim := hdeg
  let i₀ : Fin pb.dim := ⟨0, hdim⟩
  let M := Algebra.leftMulMatrix pb.basis x
  let y : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
  have hmul : x * y = algebraMap ℤ (AdjoinRoot P) (Algebra.norm ℤ x) :=
    mul_adjugate_powerBasis pb hdim x
  have hψx : ψ x = 0 := by
    dsimp [x]
    rw [map_sum]
    have hsum_eq : (∑ x_1 : Fin P.natDegree, ψ (a x_1 • AdjoinRoot.root P ^ (x_1 : ℕ))) =
        ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) : ℤ) : ZMod d) := by
      push_cast
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [Algebra.smul_def, map_mul, map_pow]
      have hroot : ψ (AdjoinRoot.root P) = (N : ZMod d) := AdjoinRoot.lift_root hP_zmod
      have hof : ψ (algebraMap ℤ (AdjoinRoot P) (a i)) = (a i : ZMod d) :=
        AdjoinRoot.lift_of hP_zmod
      rw [hroot, hof]
    rw [hsum_eq]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr ha_dvd
  have hψ_norm : ((Algebra.norm ℤ x : ℤ) : ZMod d) = 0 := by
    have h1 := congr_arg ψ hmul
    rw [map_mul, hψx, zero_mul] at h1
    have hof : ψ (algebraMap ℤ (AdjoinRoot P) (Algebra.norm ℤ x)) =
        ((Algebra.norm ℤ x : ℤ) : ZMod d) := AdjoinRoot.lift_of hP_zmod
    exact hof.symm.trans h1.symm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hψ_norm

/-- **Domain Instance for `AdjoinRoot P` of an Irreducible Polynomial `P : ℤ[X]`**:
Since `ℤ[X]` is a unique factorization domain, any irreducible `P : ℤ[X]` is prime,
so `AdjoinRoot P = ℤ[X] ⧸ Ideal.span {P}` is an integral domain. -/
theorem isDomain_adjoinRoot_of_irreducible {P : ℤ[X]} (hirr : Irreducible P) :
    IsDomain (AdjoinRoot P) := by
  have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hIprime : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).mpr hprime
  exact (Ideal.Quotient.isDomain_iff_prime (Ideal.span {P})).mpr hIprime

/-- **Non-Vanishing of Norm in `AdjoinRoot P` for Monic `P` with Domain Quotient**:
If `P : ℤ[X]` is monic, `IsDomain (AdjoinRoot P)`, and `a : Fin P.natDegree → ℤ` is nonzero, then
`Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0`. -/
theorem norm_adjoinRoot_ne_zero_of_ne_zero {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (a : Fin P.natDegree → ℤ) (ha : a ≠ 0) :
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    Algebra.norm ℤ x ≠ 0 := by
  intro x
  rw [Algebra.norm_ne_zero_iff_of_basis (AdjoinRoot.powerBasis' hmonic).basis]
  have hx_eq : (AdjoinRoot.powerBasis' hmonic).basis.equivFun.symm a = x := by
    refine (Module.Basis.equivFun_symm_apply (AdjoinRoot.powerBasis' hmonic).basis a).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [(AdjoinRoot.powerBasis' hmonic).basis_eq_pow]
    rfl
  rw [← hx_eq]
  exact (map_ne_zero_iff (AdjoinRoot.powerBasis' hmonic).basis.equivFun.symm
    (AdjoinRoot.powerBasis' hmonic).basis.equivFun.symm.injective).mpr ha

/-- Absolute value is invariant under action of `ℤˣ`. -/
theorem abs_units_zsmul (u : ℤˣ) (x : ℤ) : |u • x| = |x| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- **Hadamard / Leibniz Determinant Bound over `ℤ`**:
For any `n × n` integer matrix `M` whose entries satisfy `|M i j| ≤ E`,
`|M.det| ≤ n! * E ^ n`. -/
theorem abs_det_le_of_abs_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (E : ℤ) (_hE : 0 ≤ E)
    (hM : ∀ i j, |M i j| ≤ E) :
    |M.det| ≤ (Nat.factorial n : ℤ) * E ^ n := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      |Equiv.Perm.sign p • ∏ i : Fin n, M (p i) i| ≤ E ^ n := by
    intro p _
    rw [abs_units_zsmul, Finset.abs_prod]
    have h1 : (∏ i : Fin n, |M (p i) i|) ≤ ∏ _i : Fin n, E :=
      Finset.prod_le_prod (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hM (p i) i)
    simpa [Finset.prod_const, Fintype.card_fin] using h1
  have hsum := Finset.sum_le_sum hterm
  simpa [Finset.sum_const, Fintype.card_perm, Fintype.card_fin] using hsum

/-- **Homogeneous Polynomial Norm Bound in `AdjoinRoot P`**:
For any monic polynomial `P : ℤ[X]`, there exists a constant `C_P ≥ 1` depending only on `P`
such that whenever `|a k| ≤ B` for all `k`,
`|Algebra.norm ℤ (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ))| ≤ C_P * B ^ P.natDegree`. -/
theorem exists_norm_adjoinRoot_bound {P : ℤ[X]} (hmonic : P.Monic) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (B : ℤ), 0 ≤ B → ∀ (a : Fin P.natDegree → ℤ),
      (∀ k, |a k| ≤ B) →
      |Algebra.norm ℤ (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ))| ≤
        (C_P : ℤ) * B ^ P.natDegree := by
  let pb := AdjoinRoot.powerBasis' hmonic
  let M_base : Fin P.natDegree → Matrix (Fin pb.dim) (Fin pb.dim) ℤ :=
    fun k ↦ Algebra.leftMulMatrix pb.basis ((AdjoinRoot.root P) ^ (k : ℕ))
  let C_entry : ℕ := ∑ k : Fin P.natDegree, ∑ i : Fin pb.dim, ∑ j : Fin pb.dim, (M_base k i j).natAbs + 1
  refine ⟨Nat.factorial P.natDegree * C_entry ^ P.natDegree, ?_, ?_⟩
  · have h1 : 1 ≤ Nat.factorial P.natDegree := Nat.factorial_pos P.natDegree
    have h2 : 1 ≤ C_entry ^ P.natDegree := Nat.one_le_pow P.natDegree C_entry (by positivity)
    exact Nat.mul_pos h1 h2
  · intro B hB a ha
    let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
    rw [Algebra.norm_eq_matrix_det pb.basis]
    have hE : 0 ≤ (C_entry : ℤ) * B := by positivity
    have hM : ∀ i j : Fin pb.dim, |(Algebra.leftMulMatrix pb.basis x) i j| ≤ (C_entry : ℤ) * B := by
      intro i j
      have hx : Algebra.leftMulMatrix pb.basis x = ∑ k : Fin P.natDegree, a k • M_base k := by
        dsimp [x, M_base]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [map_smul]
      have hij : (Algebra.leftMulMatrix pb.basis x) i j = ∑ k : Fin P.natDegree, a k * M_base k i j := by
        rw [hx, Matrix.sum_apply]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rfl
      rw [hij]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle1 : (∑ k : Fin P.natDegree, |a k * M_base k i j|) ≤
          ∑ k : Fin P.natDegree, B * |M_base k i j| := by
        refine Finset.sum_le_sum (fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha k) (abs_nonneg _)
      refine hle1.trans ?_
      rw [← Finset.mul_sum, mul_comm B]
      refine mul_le_mul_of_nonneg_right ?_ hB
      have hle2 : (∑ k : Fin P.natDegree, |M_base k i j|) ≤ (C_entry : ℤ) := by
        dsimp [C_entry]
        push_cast
        have hsub : (∑ k : Fin P.natDegree, |M_base k i j|) ≤
            ∑ k : Fin P.natDegree, ∑ i' : Fin pb.dim, ∑ j' : Fin pb.dim, |(M_base k i' j' : ℤ)| := by
          refine Finset.sum_le_sum (fun k _ ↦ ?_)
          have h1 : |M_base k i j| ≤ ∑ j' : Fin pb.dim, |M_base k i j'| :=
            Finset.single_le_sum (f := fun j' ↦ |M_base k i j'|)
              (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
          have h2 : (∑ j' : Fin pb.dim, |M_base k i j'|) ≤
              ∑ i' : Fin pb.dim, ∑ j' : Fin pb.dim, |M_base k i' j'| :=
            Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin pb.dim, |M_base k i' j'|)
              (fun i' _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ i)
          exact h1.trans h2
        refine hsub.trans ?_
        linarith
      exact hle2
    have hdet := abs_det_le_of_abs_le (Algebra.leftMulMatrix pb.basis x) ((C_entry : ℤ) * B) hE hM
    change |((Algebra.leftMulMatrix pb.basis) x).det| ≤
      (Nat.factorial P.natDegree : ℤ) * ((C_entry : ℤ) * B) ^ P.natDegree at hdet
    refine hdet.trans (le_of_eq ?_)
    push_cast
    ring

/-- **Integer `k`-th Root Interval**:
For any `d ≥ 1` and `k ≥ 1`, there exists `B ≥ 1` with `B ^ k ≤ d < (B + 1) ^ k`. -/
theorem exists_nat_pow_interval (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ B : ℕ, 1 ≤ B ∧ B ^ k ≤ d ∧ d < (B + 1) ^ k := by
  let S := (Finset.Icc 1 d).filter (fun b : ℕ ↦ b ^ k ≤ d)
  have h1_mem : 1 ∈ S := by
    simp [S, hd]
  let B := S.max' ⟨1, h1_mem⟩
  have hB_mem : B ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hB_mem
  refine ⟨B, hB_mem.1.1, hB_mem.2, ?_⟩
  by_contra! hle
  have hB1_le_d : B + 1 ≤ d := by
    have hpow : B + 1 ≤ (B + 1) ^ k := Nat.le_self_pow (by omega) (B + 1)
    omega
  have hB1_mem : B + 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hB1_le_d⟩, hle⟩
  have hB1_le_B : B + 1 ≤ B := Finset.le_max' S (B + 1) hB1_mem
  omega

/-- **Codimension-1 Resultant / Norm Cofactor Theorem**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`, there exists
`C_P ≥ 1` such that for any `d ≥ 1` and `N : ℤ` with `(d : ℤ) ∣ P.eval N`, there exist `B ≥ 1` with
`B ^ (g - 1) ≤ d < (B + 1) ^ (g - 1)`, a nonzero tuple `a : Fin (g - 1) → ℤ` with `|a i| ≤ B`,
and a cofactor `d' ≥ 1` with `d' ≤ C_P * B` such that
`(d : ℤ) ∣ ∑ i : Fin (g - 1), a i * N ^ (i : ℕ)` and
`(Algebra.norm ℤ (∑ i : Fin (g - 1), a i • (AdjoinRoot.root P) ^ (i : ℕ))).natAbs = d * d'`. -/
theorem exists_codim_one_norm_cofactor {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B : ℕ) (a : Fin (P.natDegree - 1) → ℤ) (d' : ℕ),
        1 ≤ B ∧ B ^ (P.natDegree - 1) ≤ d ∧ d < (B + 1) ^ (P.natDegree - 1) ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B : ℤ)) ∧
        1 ≤ d' ∧ d' ≤ C_P * B ∧
        (d : ℤ) ∣ ∑ i : Fin (P.natDegree - 1), a i * N ^ (i : ℕ) ∧
        (Algebra.norm ℤ (∑ i : Fin (P.natDegree - 1),
          a i • (AdjoinRoot.root P) ^ (i : ℕ))).natAbs = d * d' := by
  rcases exists_norm_adjoinRoot_bound hmonic with ⟨C_P, hCP_pos, hCP_bound⟩
  refine ⟨C_P, hCP_pos, fun d hd N hP_dvd ↦ ?_⟩
  rcases exists_nat_pow_interval d (P.natDegree - 1) hd (by omega) with ⟨B, hB_pos, hB_le, hd_lt⟩
  rcases exists_short_poly_dvd_of_card_lt (P.natDegree - 1) d B hd hd_lt N with
    ⟨a_sub, ha_sub_ne, ha_sub_le, ha_sub_dvd⟩
  let a : Fin P.natDegree → ℤ := fun i ↦
    if h : (i : ℕ) < P.natDegree - 1 then a_sub ⟨i, h⟩ else 0
  have ha_ne : a ≠ 0 := by
    rcases ha_sub_ne with ⟨⟨j, hj⟩, hj_ne⟩
    intro h0
    apply hj_ne
    have hij := congr_fun h0 ⟨j, by omega⟩
    simpa [a, hj] using hij
  have ha_le : ∀ i : Fin P.natDegree, |a i| ≤ (B : ℤ) := by
    intro i
    dsimp [a]
    split_ifs with h
    · exact ha_sub_le ⟨i, h⟩
    · simp
  have hsum_N : (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) =
      ∑ i : Fin (P.natDegree - 1), a_sub i * N ^ (i : ℕ) := by
    rw [← Fin.sum_congr' _ (by omega : (P.natDegree - 1) + 1 = P.natDegree),
      Fin.sum_univ_castSucc]
    simp [a]
  have hsum_root : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      ∑ i : Fin (P.natDegree - 1), a_sub i • (AdjoinRoot.root P) ^ (i : ℕ) := by
    rw [← Fin.sum_congr' _ (by omega : (P.natDegree - 1) + 1 = P.natDegree),
      Fin.sum_univ_castSucc]
    simp [a]
  have ha_dvd : (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) := by
    rw [hsum_N]
    exact ha_sub_dvd
  let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
  have hd_dvd_norm : (d : ℤ) ∣ Algebra.norm ℤ x :=
    dvd_norm_adjoinRoot_of_dvd_eval hmonic (by omega) d hd N a hP_dvd ha_dvd
  have hnorm_ne : Algebra.norm ℤ x ≠ 0 :=
    norm_adjoinRoot_ne_zero_of_ne_zero hmonic a ha_ne
  have hnorm_le : |Algebra.norm ℤ x| ≤ (C_P : ℤ) * (B : ℤ) ^ P.natDegree :=
    hCP_bound (B : ℤ) (by positivity) a ha_le
  have hd_dvd_natAbs : d ∣ (Algebra.norm ℤ x).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hd_dvd_norm
  rcases hd_dvd_natAbs with ⟨d', hd'⟩
  have hnatAbs_pos : 0 < (Algebra.norm ℤ x).natAbs := Int.natAbs_pos.mpr hnorm_ne
  have hd'_pos : 1 ≤ d' := by
    by_contra h
    have hd'0 : d' = 0 := by omega
    rw [hd'0, mul_zero] at hd'
    omega
  have hmul_le : d * d' ≤ C_P * B ^ P.natDegree := by
    have h1 : ((Algebra.norm ℤ x).natAbs : ℤ) ≤ (C_P : ℤ) * (B : ℤ) ^ P.natDegree := by
      simpa [Int.natCast_natAbs] using hnorm_le
    rw [hd'] at h1
    exact_mod_cast h1
  have hd'_le : d' ≤ C_P * B := by
    have hpow_eq : B ^ P.natDegree = B ^ (P.natDegree - 1) * B := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2 : d * d' ≤ d * (C_P * B) := by
      calc d * d' ≤ C_P * B ^ P.natDegree := hmul_le
        _ = C_P * (B ^ (P.natDegree - 1) * B) := by rw [hpow_eq]
        _ ≤ C_P * (d * B) := Nat.mul_le_mul_left C_P (Nat.mul_le_mul_right B hB_le)
        _ = d * (C_P * B) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  refine ⟨B, a_sub, d', hB_pos, hB_le, hd_lt, ha_sub_ne, ha_sub_le, hd'_pos, hd'_le,
    ha_sub_dvd, ?_⟩
  rw [← hsum_root]
  exact hd'

/-- **Monic Scaling of an Integer Polynomial**:
For `f : ℤ[X]` of degree `g` and leading coefficient `c = f.leadingCoeff`,
`monicScale f` is the monic polynomial `X ^ g + ∑_{i < g} f.coeff i * c ^ (g - 1 - i) * X ^ i`
satisfying `(monicScale f).eval (c * n) = c ^ (g - 1) * f.eval n`. -/
noncomputable def monicScale (f : ℤ[X]) : ℤ[X] :=
  X ^ f.natDegree +
    ∑ i ∈ Finset.range f.natDegree, C (f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i)) * X ^ i

theorem monicScale_monic (f : ℤ[X]) : (monicScale f).Monic := by
  dsimp [monicScale]
  refine Monic.add_of_left (monic_X_pow f.natDegree) ?_
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (by simp)]
  intro i hi
  rw [Finset.mem_range] at hi
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  rw [degree_X_pow]
  exact_mod_cast hi

theorem monicScale_natDegree (f : ℤ[X]) : (monicScale f).natDegree = f.natDegree := by
  have hdeg : (monicScale f).degree = (f.natDegree : WithBot ℕ) := by
    dsimp [monicScale]
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by simp)]
    intro i hi
    rw [Finset.mem_range] at hi
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    rw [degree_X_pow]
    exact_mod_cast hi
  exact natDegree_eq_of_degree_eq_some hdeg

theorem monicScale_eval₂ {R : Type*} [CommRing R] (φ : ℤ →+* R) (f : ℤ[X])
    (hg : 1 ≤ f.natDegree) (x : R) :
    (monicScale f).eval₂ φ (φ f.leadingCoeff * x) =
      φ (f.leadingCoeff ^ (f.natDegree - 1)) * f.eval₂ φ x := by
  dsimp [monicScale]
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  conv_rhs => rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, Polynomial.coeff_natDegree,
      ← pow_succ, Nat.sub_add_cancel hg]
  · refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, mul_pow, map_mul, map_pow, map_pow]
    have hpow : φ f.leadingCoeff ^ (f.natDegree - 1 - i) * φ f.leadingCoeff ^ i =
        φ f.leadingCoeff ^ (f.natDegree - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc (φ (f.coeff i) * φ f.leadingCoeff ^ (f.natDegree - 1 - i)) * (φ f.leadingCoeff ^ i * x ^ i)
      _ = (φ f.leadingCoeff ^ (f.natDegree - 1 - i) * φ f.leadingCoeff ^ i) * (φ (f.coeff i) * x ^ i) := by ring
      _ = φ f.leadingCoeff ^ (f.natDegree - 1) * (φ (f.coeff i) * x ^ i) := by rw [hpow]

theorem monicScale_eval (f : ℤ[X]) (hg : 1 ≤ f.natDegree) (n : ℤ) :
    (monicScale f).eval (f.leadingCoeff * n) =
      f.leadingCoeff ^ (f.natDegree - 1) * f.eval n := by
  simpa using monicScale_eval₂ (RingHom.id ℤ) f hg n

theorem isDomain_adjoinRoot_monicScale {f : ℤ[X]} (hirr : Irreducible f) (hg : 1 ≤ f.natDegree) :
    IsDomain (AdjoinRoot (monicScale f)) := by
  have : IsDomain (AdjoinRoot f) := isDomain_adjoinRoot_of_irreducible hirr
  let φ : ℤ →+* AdjoinRoot f := algebraMap ℤ (AdjoinRoot f)
  have hev0 : (monicScale f).eval₂ φ (φ f.leadingCoeff * AdjoinRoot.root f) = 0 := by
    rw [monicScale_eval₂ φ f hg (AdjoinRoot.root f)]
    have hroot : f.eval₂ φ (AdjoinRoot.root f) = 0 := AdjoinRoot.eval₂_root f
    rw [hroot, mul_zero]
  let ψ : AdjoinRoot (monicScale f) →+* AdjoinRoot f :=
    AdjoinRoot.lift φ (φ f.leadingCoeff * AdjoinRoot.root f) hev0
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let pb := AdjoinRoot.powerBasis' (monicScale_monic f)
    let a : Fin pb.dim → ℤ := pb.basis.equivFun x
    have hx_eq : x = ∑ i : Fin pb.dim, a i • (AdjoinRoot.root (monicScale f)) ^ (i : ℕ) := by
      have h1 := (pb.basis.equivFun.symm_apply_apply x).symm
      rw [Module.Basis.equivFun_symm_apply] at h1
      refine h1.trans (Finset.sum_congr rfl (fun i _ ↦ ?_))
      rw [pb.basis_eq_pow]
      rfl
    let Q : ℤ[X] := ∑ i : Fin pb.dim, C (a i * f.leadingCoeff ^ (i : ℕ)) * X ^ (i : ℕ)
    have hψ_mk : ψ x = AdjoinRoot.mk f Q := by
      rw [hx_eq, map_sum]
      dsimp [Q]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [Algebra.smul_def, map_mul, map_pow]
      have hof : ψ (algebraMap ℤ (AdjoinRoot (monicScale f)) (a i)) = φ (a i) :=
        AdjoinRoot.lift_of hev0
      have hroot : ψ (AdjoinRoot.root (monicScale f)) = φ f.leadingCoeff * AdjoinRoot.root f :=
        AdjoinRoot.lift_root hev0
      rw [hof, hroot, mul_pow, map_mul, map_pow, AdjoinRoot.mk_X]
      have hC : AdjoinRoot.mk f (C (a i * f.leadingCoeff ^ (i : ℕ))) =
          φ (a i) * φ f.leadingCoeff ^ (i : ℕ) := by
        rw [AdjoinRoot.mk_C, ← map_pow, ← map_mul]
        rfl
      rw [hC, mul_assoc]
    rw [hψ_mk, AdjoinRoot.mk_eq_zero] at hx
    have hQ0 : Q = 0 := by
      by_contra hQ_ne
      have hle := Polynomial.natDegree_le_of_dvd hx hQ_ne
      have hlt : Q.natDegree < f.natDegree := by
        have hdim : pb.dim = f.natDegree :=
          (AdjoinRoot.powerBasis'_dim (monicScale_monic f)).trans (monicScale_natDegree f)
        refine (natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨hg, fun i _ ↦ ?_⟩
        refine (natDegree_C_mul_X_pow_le _ _).trans_lt ?_
        exact hdim ▸ i.isLt
      omega
    have ha0 : a = 0 := by
      ext i
      have hcoeff : Q.coeff (i : ℕ) = a i * f.leadingCoeff ^ (i : ℕ) := by
        dsimp [Q]
        rw [finsetSum_coeff]
        simp only [coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hj.symm
          simp [hne]
        · intro hi_abs; exact False.elim (hi_abs (Finset.mem_univ i))
      rw [hQ0, coeff_zero] at hcoeff
      have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hirr.ne_zero
      have hpow_ne : f.leadingCoeff ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hlc_ne
      exact (mul_eq_zero.mp hcoeff.symm).resolve_right hpow_ne
    have h1 := (pb.basis.equivFun.symm_apply_apply x).symm
    change x = pb.basis.equivFun.symm a at h1
    rw [h1, ha0, map_zero]
  exact Function.Injective.isDomain ψ hψ_inj

/-- **Bounded Norm Cofactor Theorem (Minkowski-Free Full-Rank Pigeonhole)**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 1` with `IsDomain (AdjoinRoot P)`, there exists
an absolute constant `C_P ≥ 1` (depending only on `P`) such that for any `d ≥ 1` and `N : ℤ` with
`(d : ℤ) ∣ P.eval N`, there exist `B ≥ 1` with `B ^ g ≤ d < (B + 1) ^ g`, a nonzero tuple
`a : Fin g → ℤ` with `|a i| ≤ B`, and a bounded cofactor `1 ≤ d' ≤ C_P` such that
`(d : ℤ) ∣ ∑ i : Fin g, a i * N ^ (i : ℕ)` and
`(Algebra.norm ℤ (∑ i : Fin g, a i • (AdjoinRoot.root P) ^ (i : ℕ))).natAbs = d * d'`. -/
theorem exists_bounded_norm_cofactor {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 1 ≤ P.natDegree) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B : ℕ) (a : Fin P.natDegree → ℤ) (d' : ℕ),
        1 ≤ B ∧ B ^ P.natDegree ≤ d ∧ d < (B + 1) ^ P.natDegree ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B : ℤ)) ∧
        1 ≤ d' ∧ d' ≤ C_P ∧
        (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) ∧
        (Algebra.norm ℤ (∑ i : Fin P.natDegree,
          a i • (AdjoinRoot.root P) ^ (i : ℕ))).natAbs = d * d' := by
  rcases exists_norm_adjoinRoot_bound hmonic with ⟨C_P, hCP_pos, hCP_bound⟩
  refine ⟨C_P, hCP_pos, fun d hd N hP_dvd ↦ ?_⟩
  rcases exists_nat_pow_interval d P.natDegree hd hdeg with ⟨B, hB_pos, hB_le, hd_lt⟩
  rcases exists_short_poly_dvd_of_card_lt P.natDegree d B hd hd_lt N with
    ⟨a, ha_ne_ex, ha_le, ha_dvd⟩
  have ha_ne : a ≠ 0 := by
    rcases ha_ne_ex with ⟨i, hi⟩
    intro h0
    exact hi (congr_fun h0 i)
  let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
  have hd_dvd_norm : (d : ℤ) ∣ Algebra.norm ℤ x :=
    dvd_norm_adjoinRoot_of_dvd_eval hmonic hdeg d hd N a hP_dvd ha_dvd
  have hnorm_ne : Algebra.norm ℤ x ≠ 0 :=
    norm_adjoinRoot_ne_zero_of_ne_zero hmonic a ha_ne
  have hnorm_le : |Algebra.norm ℤ x| ≤ (C_P : ℤ) * (B : ℤ) ^ P.natDegree :=
    hCP_bound (B : ℤ) (by positivity) a ha_le
  have hd_dvd_natAbs : d ∣ (Algebra.norm ℤ x).natAbs :=
    Int.natAbs_dvd_natAbs.mpr hd_dvd_norm
  rcases hd_dvd_natAbs with ⟨d', hd'⟩
  have hnatAbs_pos : 0 < (Algebra.norm ℤ x).natAbs := Int.natAbs_pos.mpr hnorm_ne
  have hd'_pos : 1 ≤ d' := by
    by_contra h
    have hd'0 : d' = 0 := by omega
    rw [hd'0, mul_zero] at hd'
    omega
  have hmul_le : d * d' ≤ C_P * B ^ P.natDegree := by
    have h1 : ((Algebra.norm ℤ x).natAbs : ℤ) ≤ (C_P : ℤ) * (B : ℤ) ^ P.natDegree := by
      simpa [Int.natCast_natAbs] using hnorm_le
    rw [hd'] at h1
    exact_mod_cast h1
  have hd'_le : d' ≤ C_P := by
    have h2 : d * d' ≤ d * C_P := by
      calc d * d' ≤ C_P * B ^ P.natDegree := hmul_le
        _ ≤ C_P * d := Nat.mul_le_mul_left C_P hB_le
        _ = d * C_P := mul_comm C_P d
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  exact ⟨B, a, d', hB_pos, hB_le, hd_lt, ha_ne_ex, ha_le, hd'_pos, hd'_le, ha_dvd, hd'⟩

/-- **Multiplication Matrix of the Adjugate Element**:
In `AdjoinRoot P` (with `IsDomain (AdjoinRoot P)`), for any nonzero `x`, the multiplication matrix
of its adjugate element `y` equals the adjugate of the multiplication matrix of `x`. -/
theorem leftMulMatrix_adjugate_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 0 < P.natDegree) (x : AdjoinRoot P) (hx : x ≠ 0) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, hdeg⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let y : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
    Algebra.leftMulMatrix pb.basis y = M.adjugate := by
  intro pb i₀ M y
  have hdim : 0 < pb.dim := hdeg
  have hmul : x * y = (Algebra.norm ℤ x) • (1 : AdjoinRoot P) := by
    rw [Algebra.smul_def, mul_one]
    exact mul_adjugate_powerBasis pb hdim x
  have hM_mul : M * Algebra.leftMulMatrix pb.basis y = M * M.adjugate := by
    have h1 := congr_arg (Algebra.leftMulMatrix pb.basis) hmul
    rw [map_mul, map_smul, map_one, Algebra.norm_eq_matrix_det pb.basis] at h1
    change M * Algebra.leftMulMatrix pb.basis y = M.det • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℤ) at h1
    rw [h1, Matrix.mul_adjugate]
  have h_adj_mul : M.adjugate * (M * Algebra.leftMulMatrix pb.basis y) = M.adjugate * (M * M.adjugate) :=
    congr_arg (M.adjugate * ·) hM_mul
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul] at h_adj_mul
  have hdet_ne : M.det ≠ 0 := by
    rw [← Algebra.norm_eq_matrix_det pb.basis]
    exact (Algebra.norm_ne_zero_iff_of_basis pb.basis).mpr hx
  ext i j
  have hij := congr_fun (congr_fun h_adj_mul i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hdet_ne hij

/-- If row `i₀` of a matrix `A` is zero, then every column `j ≠ i₀` of `A.adjugate` is zero. -/
theorem adjugate_eq_zero_of_row_eq_zero {n : Type*} [DecidableEq n] [Fintype n]
    {R : Type*} [CommRing R] (A : Matrix n n R) (i₀ : n) (hrow : ∀ k, A i₀ k = 0)
    (i j : n) (hj : j ≠ i₀) :
    A.adjugate i j = 0 := by
  rw [Matrix.adjugate_apply]
  refine Matrix.det_eq_zero_of_row_eq_zero i₀ (fun k ↦ ?_)
  rw [Matrix.updateRow_ne hj.symm]
  exact hrow k

/-- **Rank-1 Adjugate Column Proportionality**:
If a `g × g` matrix `M` over a commutative ring `R` satisfies `∑ r, w r * M r k = 0` for all `k`
with `w 0 = 1`, then `M.adjugate i j = M.adjugate i 0 * w j` for all `i, j`. -/
theorem adjugate_col_eq_mul_of_sum_row_eq_zero {g : ℕ} (hg : 0 < g)
    {R : Type*} [CommRing R] (M : Matrix (Fin g) (Fin g) R) (w : Fin g → R)
    (hw0 : w ⟨0, hg⟩ = 1) (hsum : ∀ k : Fin g, (∑ r : Fin g, w r * M r k) = 0)
    (i j : Fin g) :
    M.adjugate i j = M.adjugate i ⟨0, hg⟩ * w j := by
  let i₀ : Fin g := ⟨0, hg⟩
  let U : Matrix (Fin g) (Fin g) R := (1 : Matrix (Fin g) (Fin g) R).updateRow i₀ w
  have hU_upper : U.IsUpperTriangular := by
    intro r c hrc
    have hr0 : r ≠ i₀ := by
      intro h; subst h; exact Nat.not_lt_zero c.1 hrc
    dsimp [U]
    rw [Matrix.updateRow_ne hr0]
    exact Matrix.one_apply_ne (ne_of_gt hrc)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one (fun r _ ↦ ?_)
    by_cases hr : r = i₀
    · subst hr; simp [U, i₀, hw0]
    · simp [U, Matrix.updateRow_ne hr]
  have hUM_row : ∀ k : Fin g, (U * M) i₀ k = 0 := by
    intro k
    rw [Matrix.mul_apply]
    simp only [U, Matrix.updateRow_self]
    exact hsum k
  have hM_adj : M.adjugate = (U * M).adjugate * U := by
    rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc, Matrix.adjugate_mul, hU_det,
      one_smul, Matrix.mul_one]
  have h_col : ∀ c : Fin g, M.adjugate i c = (U * M).adjugate i i₀ * w c := by
    intro c
    conv_lhs => rw [hM_adj]
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [U]
    · intro r _ hr
      rw [adjugate_eq_zero_of_row_eq_zero (U * M) i₀ hUM_row i r hr, zero_mul]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ i₀))
  rw [h_col j, h_col i₀, hw0, mul_one]

/-- **Universal Adjugate Divisibility in `AdjoinRoot P`**:
If `P : ℤ[X]` is monic with `IsDomain (AdjoinRoot P)`, `(d : ℤ) ∣ P.eval N`, and `x` is a nonzero
element of `AdjoinRoot P` in the ideal `(d, root P - N)`, then for ANY `z : AdjoinRoot P` in
`(d, root P - N)`, `d` divides every power-basis coordinate of `y * z` (where `y` is the adjugate
of `x`). -/
theorem dvd_repr_adjugate_mul_of_dvd_eval {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 0 < P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N : ℤ) (a : Fin P.natDegree → ℤ) (ha : a ≠ 0)
    (hP_dvd : (d : ℤ) ∣ P.eval N)
    (ha_dvd : (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, hdeg⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let y : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
    ∀ (z : AdjoinRoot P),
      (d : ℤ) ∣ (∑ j : Fin pb.dim, pb.basis.repr z j * N ^ (j : ℕ)) →
      ∀ i : Fin pb.dim, (d : ℤ) ∣ pb.basis.repr (y * z) i := by
  intro pb x i₀ M y z hz_dvd i
  have : NeZero d := ⟨by omega⟩
  let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  have hP_zmod : P.eval₂ φ (N : ZMod d) = 0 := by
    have hev : P.eval₂ φ (N : ZMod d) = φ (P.eval N) := by
      have h := (Polynomial.hom_eval₂ P (RingHom.id ℤ) φ N).symm
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at h
      exact h
    rw [hev]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval N) d).mpr hP_dvd
  let ψ : AdjoinRoot P →+* ZMod d := AdjoinRoot.lift φ (N : ZMod d) hP_zmod
  have hψ_basis : ∀ r : Fin pb.dim, ψ (pb.basis r) = (N : ZMod d) ^ (r : ℕ) := by
    intro r
    rw [pb.basis_eq_pow, map_pow]
    change (ψ (AdjoinRoot.root P)) ^ (r : ℕ) = _
    rw [AdjoinRoot.lift_root hP_zmod]
  have hψ_repr : ∀ w : AdjoinRoot P, ψ w = ∑ r : Fin pb.dim, (pb.basis.repr w r : ZMod d) * (N : ZMod d) ^ (r : ℕ) := by
    intro w
    conv_lhs => rw [← pb.basis.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    rw [Algebra.smul_def, map_mul, hψ_basis r]
    have hof : ψ (algebraMap ℤ (AdjoinRoot P) (pb.basis.repr w r)) = (pb.basis.repr w r : ZMod d) :=
      AdjoinRoot.lift_of hP_zmod
    rw [hof]
  have hψx : ψ x = 0 := by
    dsimp [x]
    rw [map_sum]
    have hsum_eq : (∑ r : Fin P.natDegree, ψ (a r • AdjoinRoot.root P ^ (r : ℕ))) =
        ((∑ r : Fin P.natDegree, a r * N ^ (r : ℕ) : ℤ) : ZMod d) := by
      push_cast
      refine Finset.sum_congr rfl (fun r _ ↦ ?_)
      rw [Algebra.smul_def, map_mul, map_pow]
      have hroot : ψ (AdjoinRoot.root P) = (N : ZMod d) := AdjoinRoot.lift_root hP_zmod
      have hof : ψ (algebraMap ℤ (AdjoinRoot P) (a r)) = (a r : ZMod d) :=
        AdjoinRoot.lift_of hP_zmod
      rw [hroot, hof]
    rw [hsum_eq]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr ha_dvd
  have hsum_row : ∀ k : Fin pb.dim, (∑ r : Fin pb.dim, (N : ZMod d) ^ (r : ℕ) * (M r k : ZMod d)) = 0 := by
    intro k
    have hMk : ∀ r : Fin pb.dim, M r k = pb.basis.repr (x * pb.basis k) r := by
      intro r
      dsimp [M]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    have h2 := hψ_repr (x * pb.basis k)
    rw [map_mul, hψx, zero_mul] at h2
    refine (Finset.sum_congr rfl (fun r _ ↦ ?_)).trans h2.symm
    rw [hMk r, mul_comm]
  have hadj_col : ∀ j : Fin pb.dim, (M.adjugate i j : ZMod d) = (M.adjugate i i₀ : ZMod d) * (N : ZMod d) ^ (j : ℕ) := by
    intro j
    let M_zmod : Matrix (Fin pb.dim) (Fin pb.dim) (ZMod d) := M.map φ
    have hmap_adj : (M.adjugate i j : ZMod d) = M_zmod.adjugate i j :=
      congr_fun (congr_fun (RingHom.map_adjugate φ M) i) j
    have hmap_adj0 : (M.adjugate i i₀ : ZMod d) = M_zmod.adjugate i i₀ :=
      congr_fun (congr_fun (RingHom.map_adjugate φ M) i) i₀
    have hcol := adjugate_col_eq_mul_of_sum_row_eq_zero hdeg M_zmod (fun r ↦ (N : ZMod d) ^ (r : ℕ))
      (by simp) hsum_row i j
    rw [hmap_adj, hmap_adj0]
    exact hcol
  have hx_ne : x ≠ 0 := by
    have hnorm := norm_adjoinRoot_ne_zero_of_ne_zero hmonic a ha
    exact (Algebra.norm_ne_zero_iff_of_basis pb.basis).mp hnorm
  have hMy : Algebra.leftMulMatrix pb.basis y = M.adjugate :=
    leftMulMatrix_adjugate_eq hmonic hdeg x hx_ne
  have hyz_repr : pb.basis.repr (y * z) i = ∑ j : Fin pb.dim, M.adjugate i j * pb.basis.repr z j := by
    rw [← Algebra.leftMulMatrix_mulVec_repr pb.basis y z, hMy]
    rfl
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hyz_repr]
  push_cast
  have hcalc : (∑ j : Fin pb.dim, (M.adjugate i j : ZMod d) * (pb.basis.repr z j : ZMod d)) =
      (M.adjugate i i₀ : ZMod d) * ((∑ j : Fin pb.dim, pb.basis.repr z j * N ^ (j : ℕ) : ℤ) : ZMod d) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [hadj_col j]
    ring
  rw [hcalc, (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hz_dvd, mul_zero]

/-- **Hadamard / Leibniz Cofactor Bound over `ℤ`**:
For any `g × g` integer matrix `M` whose entries satisfy `|M i j| ≤ E`, every entry of its
adjugate matrix satisfies `|M.adjugate i j| ≤ g! * E ^ (g - 1)`. -/
theorem abs_adjugate_le_of_abs_le {g : ℕ} (M : Matrix (Fin g) (Fin g) ℤ) (E : ℤ) (_hE : 0 ≤ E)
    (hM : ∀ i j, |M i j| ≤ E) (i j : Fin g) :
    |M.adjugate i j| ≤ (Nat.factorial g : ℤ) * E ^ (g - 1) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact Fin.elim0 i
  · rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin g))),
        |Equiv.Perm.sign p • ∏ k : Fin g, (M.updateRow j (Pi.single i 1)) (p k) k| ≤ E ^ (g - 1) := by
      intro p _
      rw [abs_units_zsmul, Finset.abs_prod]
      let k₀ : Fin g := p.symm j
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hk₀ : |(M.updateRow j (Pi.single i 1)) (p k₀) k₀| ≤ 1 := by
        simp only [k₀, Equiv.apply_symm_apply, Matrix.updateRow_self]
        by_cases h : p.symm j = i
        · rw [h, Pi.single_eq_same]; simp
        · rw [Pi.single_eq_of_ne h]; simp
      have hrest : (∏ k ∈ Finset.univ.erase k₀, |(M.updateRow j (Pi.single i 1)) (p k) k|) ≤
          ∏ _k ∈ Finset.univ.erase k₀, E := by
        refine Finset.prod_le_prod (fun k _ ↦ abs_nonneg _) (fun k hk ↦ ?_)
        have hne : p k ≠ j := by
          intro h; apply (Finset.mem_erase.mp hk).1
          calc k = p.symm (p k) := (Equiv.symm_apply_apply p k).symm
            _ = k₀ := by rw [h]
        rw [Matrix.updateRow_ne hne]
        exact hM (p k) k
      have hcard : (Finset.univ.erase k₀).card = g - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      have hrest' : (∏ k ∈ Finset.univ.erase k₀, |(M.updateRow j (Pi.single i 1)) (p k) k|) ≤ E ^ (g - 1) := by
        simpa [Finset.prod_const, hcard] using hrest
      have hnonneg : 0 ≤ ∏ k ∈ Finset.univ.erase k₀, |(M.updateRow j (Pi.single i 1)) (p k) k| :=
        Finset.prod_nonneg (fun _ _ ↦ abs_nonneg _)
      calc |(M.updateRow j (Pi.single i 1)) (p k₀) k₀| *
            ∏ k ∈ Finset.univ.erase k₀, |(M.updateRow j (Pi.single i 1)) (p k) k|
        _ ≤ 1 * ∏ k ∈ Finset.univ.erase k₀, |(M.updateRow j (Pi.single i 1)) (p k) k| :=
          mul_le_mul_of_nonneg_right hk₀ hnonneg
        _ ≤ E ^ (g - 1) := by linarith
    have hsum := Finset.sum_le_sum hterm
    simpa [Finset.sum_const, Fintype.card_perm, Fintype.card_fin] using hsum

/-- **Column-`j` Adjugate Multiplication Identity in a `PowerBasis` Algebra**:
Multiplying `x : S` by the element whose coordinate vector is column `j` of `M.adjugate`
gives `(Algebra.norm R x) • pb.basis j`. -/
theorem mul_adjugate_powerBasis_col {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (pb : PowerBasis R S) (j : Fin pb.dim) (x : S) :
    let M := Algebra.leftMulMatrix pb.basis x
    let y_j : S := pb.basis.equivFun.symm (fun i ↦ M.adjugate i j)
    x * y_j = (Algebra.norm R x) • pb.basis j := by
  intro M y_j
  apply pb.basis.equivFun.injective
  ext i
  have h1 : pb.basis.equivFun (x * y_j) i = (M.mulVec (pb.basis.repr y_j)) i := by
    change (pb.basis.repr (x * y_j)) i = _
    rw [← Algebra.leftMulMatrix_mulVec_repr]
  have hy_repr : pb.basis.repr y_j = fun k ↦ M.adjugate k j := by
    change pb.basis.equivFun (pb.basis.equivFun.symm _) = _
    exact pb.basis.equivFun.apply_symm_apply _
  rw [h1, hy_repr]
  have hmul : (M.mulVec (fun k ↦ M.adjugate k j)) i = (M * M.adjugate) i j := rfl
  rw [hmul, Matrix.mul_adjugate, Algebra.norm_eq_matrix_det pb.basis,
    map_smul, Pi.smul_apply, Module.Basis.equivFun_self]
  simp [Matrix.one_apply, eq_comm]
  rfl

/-- **Explicit Column Divisibility of `M.adjugate` in `AdjoinRoot P`**:
If `P : ℤ[X]` is monic, `(d : ℤ) ∣ P.eval N`, and `(d : ℤ) ∣ ∑ i, a i * N ^ i`, then
`(d : ℤ) ∣ (M.adjugate i j - M.adjugate i 0 * N ^ j)` for all `i, j`. -/
theorem dvd_adjugate_sub_mul_pow_of_dvd_eval {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 0 < P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N : ℤ) (a : Fin P.natDegree → ℤ)
    (hP_dvd : (d : ℤ) ∣ P.eval N)
    (ha_dvd : (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, hdeg⟩
    let M := Algebra.leftMulMatrix pb.basis x
    ∀ (i j : Fin pb.dim), (d : ℤ) ∣ (M.adjugate i j - M.adjugate i i₀ * N ^ (j : ℕ)) := by
  intro pb x i₀ M i j
  have : NeZero d := ⟨by omega⟩
  let φ : ℤ →+* ZMod d := Int.castRingHom (ZMod d)
  have hP_zmod : P.eval₂ φ (N : ZMod d) = 0 := by
    have hev : P.eval₂ φ (N : ZMod d) = φ (P.eval N) := by
      have h := (Polynomial.hom_eval₂ P (RingHom.id ℤ) φ N).symm
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at h
      exact h
    rw [hev]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval N) d).mpr hP_dvd
  let ψ : AdjoinRoot P →+* ZMod d := AdjoinRoot.lift φ (N : ZMod d) hP_zmod
  have hψ_basis : ∀ r : Fin pb.dim, ψ (pb.basis r) = (N : ZMod d) ^ (r : ℕ) := by
    intro r
    rw [pb.basis_eq_pow, map_pow]
    change (ψ (AdjoinRoot.root P)) ^ (r : ℕ) = _
    rw [AdjoinRoot.lift_root hP_zmod]
  have hψ_repr : ∀ w : AdjoinRoot P, ψ w = ∑ r : Fin pb.dim, (pb.basis.repr w r : ZMod d) * (N : ZMod d) ^ (r : ℕ) := by
    intro w
    conv_lhs => rw [← pb.basis.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    rw [Algebra.smul_def, map_mul, hψ_basis r]
    have hof : ψ (algebraMap ℤ (AdjoinRoot P) (pb.basis.repr w r)) = (pb.basis.repr w r : ZMod d) :=
      AdjoinRoot.lift_of hP_zmod
    rw [hof]
  have hψx : ψ x = 0 := by
    dsimp [x]
    rw [map_sum]
    have hsum_eq : (∑ r : Fin P.natDegree, ψ (a r • AdjoinRoot.root P ^ (r : ℕ))) =
        ((∑ r : Fin P.natDegree, a r * N ^ (r : ℕ) : ℤ) : ZMod d) := by
      push_cast
      refine Finset.sum_congr rfl (fun r _ ↦ ?_)
      rw [Algebra.smul_def, map_mul, map_pow]
      have hroot : ψ (AdjoinRoot.root P) = (N : ZMod d) := AdjoinRoot.lift_root hP_zmod
      have hof : ψ (algebraMap ℤ (AdjoinRoot P) (a r)) = (a r : ZMod d) :=
        AdjoinRoot.lift_of hP_zmod
      rw [hroot, hof]
    rw [hsum_eq]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr ha_dvd
  have hsum_row : ∀ k : Fin pb.dim, (∑ r : Fin pb.dim, (N : ZMod d) ^ (r : ℕ) * (M r k : ZMod d)) = 0 := by
    intro k
    have hMk : ∀ r : Fin pb.dim, M r k = pb.basis.repr (x * pb.basis k) r := by
      intro r
      dsimp [M]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    have h2 := hψ_repr (x * pb.basis k)
    rw [map_mul, hψx, zero_mul] at h2
    refine (Finset.sum_congr rfl (fun r _ ↦ ?_)).trans h2.symm
    rw [hMk r, mul_comm]
  let M_zmod : Matrix (Fin pb.dim) (Fin pb.dim) (ZMod d) := M.map φ
  have hmap_adj : (M.adjugate i j : ZMod d) = M_zmod.adjugate i j :=
    congr_fun (congr_fun (RingHom.map_adjugate φ M) i) j
  have hmap_adj0 : (M.adjugate i i₀ : ZMod d) = M_zmod.adjugate i i₀ :=
    congr_fun (congr_fun (RingHom.map_adjugate φ M) i) i₀
  have hcol := adjugate_col_eq_mul_of_sum_row_eq_zero hdeg M_zmod (fun r ↦ (N : ZMod d) ^ (r : ℕ))
    (by simp) hsum_row i j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hmap_adj, hmap_adj0]
  exact sub_eq_zero.mpr hcol

/-- **Homogeneous Polynomial Adjugate Bound in `AdjoinRoot P`**:
For any monic polynomial `P : ℤ[X]`, there exists a constant `C_adj ≥ 1` depending only on `P`
such that whenever `|a k| ≤ B` for all `k`, every entry of `(Algebra.leftMulMatrix pb.basis x).adjugate`
is bounded in absolute value by `C_adj * B ^ (P.natDegree - 1)`. -/
theorem exists_adjugate_adjoinRoot_bound {P : ℤ[X]} (hmonic : P.Monic) :
    let pb := AdjoinRoot.powerBasis' hmonic
    ∃ C_adj : ℕ, 1 ≤ C_adj ∧ ∀ (B : ℤ), 0 ≤ B → ∀ (a : Fin P.natDegree → ℤ),
      (∀ k, |a k| ≤ B) →
      let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let M := Algebra.leftMulMatrix pb.basis x
      ∀ i j : Fin pb.dim, |M.adjugate i j| ≤ (C_adj : ℤ) * B ^ (P.natDegree - 1) := by
  intro pb
  let M_base : Fin P.natDegree → Matrix (Fin pb.dim) (Fin pb.dim) ℤ :=
    fun k ↦ Algebra.leftMulMatrix pb.basis ((AdjoinRoot.root P) ^ (k : ℕ))
  let C_entry : ℕ := ∑ k : Fin P.natDegree, ∑ i : Fin pb.dim, ∑ j : Fin pb.dim, (M_base k i j).natAbs + 1
  refine ⟨Nat.factorial P.natDegree * C_entry ^ (P.natDegree - 1), ?_, ?_⟩
  · have h1 : 1 ≤ Nat.factorial P.natDegree := Nat.factorial_pos P.natDegree
    have h2 : 1 ≤ C_entry ^ (P.natDegree - 1) := Nat.one_le_pow _ C_entry (by positivity)
    exact Nat.mul_pos h1 h2
  · intro B hB a ha x M i j
    have hE : 0 ≤ (C_entry : ℤ) * B := by positivity
    have hM : ∀ r c : Fin pb.dim, |M r c| ≤ (C_entry : ℤ) * B := by
      intro r c
      have hx : M = ∑ k : Fin P.natDegree, a k • M_base k := by
        dsimp [M, x, M_base]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [map_smul]
      have hrc : M r c = ∑ k : Fin P.natDegree, a k * M_base k r c := by
        rw [hx, Matrix.sum_apply]
        refine Finset.sum_congr rfl (fun k _ ↦ rfl)
      rw [hrc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle1 : (∑ k : Fin P.natDegree, |a k * M_base k r c|) ≤
          ∑ k : Fin P.natDegree, B * |M_base k r c| := by
        refine Finset.sum_le_sum (fun k _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha k) (abs_nonneg _)
      refine hle1.trans ?_
      rw [← Finset.mul_sum, mul_comm B]
      refine mul_le_mul_of_nonneg_right ?_ hB
      dsimp [C_entry]
      push_cast
      have hsub : (∑ k : Fin P.natDegree, |M_base k r c|) ≤
          ∑ k : Fin P.natDegree, ∑ i' : Fin pb.dim, ∑ j' : Fin pb.dim, |(M_base k i' j' : ℤ)| := by
        refine Finset.sum_le_sum (fun k _ ↦ ?_)
        have h1 : |M_base k r c| ≤ ∑ j' : Fin pb.dim, |M_base k r j'| :=
          Finset.single_le_sum (f := fun j' ↦ |M_base k r j'|)
            (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ c)
        have h2 : (∑ j' : Fin pb.dim, |M_base k r j'|) ≤
            ∑ i' : Fin pb.dim, ∑ j' : Fin pb.dim, |M_base k i' j'| :=
          Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin pb.dim, |M_base k i' j'|)
            (fun i' _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (Finset.mem_univ r)
        exact h1.trans h2
      linarith
    have hadj := abs_adjugate_le_of_abs_le M ((C_entry : ℤ) * B) hE hM i j
    change |M.adjugate i j| ≤
      (Nat.factorial P.natDegree : ℤ) * ((C_entry : ℤ) * B) ^ (P.natDegree - 1) at hadj
    refine hadj.trans (le_of_eq ?_)
    push_cast
    ring

/-- **Bilinear Order-Ideal Factorization in `AdjoinRoot P` for General Degree `g ≥ 2`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`, there exists
an absolute constant `C_P ≥ 1` (depending only on `P`) such that for any `d ≥ 1` and `N : ℤ` with
`(d : ℤ) ∣ P.eval N`, there exist `B ≥ 1` with `B ^ g ≤ d < (B + 1) ^ g`, a nonzero tuple
`a : Fin g → ℤ` with `|a i| ≤ B`, a dual tuple `b : Fin g → ℤ` with
`B * |b i| ≤ C_P * (1 + |N|)`, and a bounded nonzero integer `r : ℤ` (`1 ≤ r.natAbs ≤ C_P`)
such that:
* `Algebra.norm ℤ (∑ i, a i • root P ^ i) = d * r`, and
* `(∑ i, a i • root P ^ i) * (∑ i, b i • root P ^ i) = r • (root P - N)`. -/
theorem exists_bilinear_root_factorization {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B : ℕ) (a b : Fin P.natDegree → ℤ) (r : ℤ),
        1 ≤ B ∧ B ^ P.natDegree ≤ d ∧ d < (B + 1) ^ P.natDegree ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B : ℤ)) ∧
        (∀ i, (B : ℤ) * |b i| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        1 ≤ r.natAbs ∧ r.natAbs ≤ C_P ∧
        (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) ∧
        Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r ∧
        (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
          r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
  rcases exists_bounded_norm_cofactor hmonic (by omega) with ⟨C_norm, hC_norm_pos, hC_norm⟩
  rcases exists_adjugate_adjoinRoot_bound hmonic with ⟨C_adj, hC_adj_pos, hC_adj⟩
  refine ⟨C_norm + C_adj, by omega, fun d hd N hP_dvd ↦ ?_⟩
  rcases hC_norm d hd N hP_dvd with
    ⟨B, a, d', hB_pos, hB_le, hd_lt, ha_ne, ha_le, hd'_pos, hd'_le, ha_dvd, hnorm_abs⟩
  let pb := AdjoinRoot.powerBasis' hmonic
  let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
  have hd_dvd_norm : (d : ℤ) ∣ Algebra.norm ℤ x :=
    dvd_norm_adjoinRoot_of_dvd_eval hmonic (by omega) d hd N a hP_dvd ha_dvd
  rcases hd_dvd_norm with ⟨r, hr_eq⟩
  have hr_abs : r.natAbs = d' := by
    have h1 : (Algebra.norm ℤ x).natAbs = d * r.natAbs := by
      rw [hr_eq, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hnorm_abs] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1.symm
  have hdim : pb.dim = P.natDegree := rfl
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let i₁ : Fin pb.dim := ⟨1, by omega⟩
  let M := Algebra.leftMulMatrix pb.basis x
  have hd_dvd_col := dvd_adjugate_sub_mul_pow_of_dvd_eval hmonic (by omega) d hd N a hP_dvd ha_dvd
  have hcol1 : ∀ i : Fin P.natDegree, (d : ℤ) ∣ (M.adjugate i i₁ - M.adjugate i i₀ * N) := by
    intro i
    have h1 : (d : ℤ) ∣ (M.adjugate i i₁ - M.adjugate i i₀ * N ^ (1 : ℕ)) := hd_dvd_col i i₁
    rwa [pow_one] at h1
  let b : Fin P.natDegree → ℤ := fun i ↦ (M.adjugate i i₁ - M.adjugate i i₀ * N) / (d : ℤ)
  have hdb : ∀ i : Fin P.natDegree, (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N := by
    intro i
    exact Int.mul_ediv_cancel' (hcol1 i)
  have hb_bound : ∀ i : Fin P.natDegree, (B : ℤ) * |b i| ≤ ((C_norm + C_adj : ℕ) : ℤ) * (1 + |N|) := by
    intro i
    have hadj1 : |M.adjugate i i₁| ≤ (C_adj : ℤ) * (B : ℤ) ^ (P.natDegree - 1) :=
      hC_adj (B : ℤ) (by positivity) a ha_le i i₁
    have hadj0 : |M.adjugate i i₀| ≤ (C_adj : ℤ) * (B : ℤ) ^ (P.natDegree - 1) :=
      hC_adj (B : ℤ) (by positivity) a ha_le i i₀
    have hdb_abs : (d : ℤ) * |b i| ≤ (C_adj : ℤ) * (B : ℤ) ^ (P.natDegree - 1) * (1 + |N|) := by
      have h1 : |(d : ℤ) * b i| = (d : ℤ) * |b i| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      rw [← h1, hdb i]
      calc |M.adjugate i i₁ - M.adjugate i i₀ * N|
        _ ≤ |M.adjugate i i₁| + |M.adjugate i i₀ * N| := abs_sub _ _
        _ = |M.adjugate i i₁| + |M.adjugate i i₀| * |N| := by rw [abs_mul]
        _ ≤ (C_adj : ℤ) * (B : ℤ) ^ (P.natDegree - 1) +
            ((C_adj : ℤ) * (B : ℤ) ^ (P.natDegree - 1)) * |N| := by
          gcongr
        _ = (C_adj : ℤ) * (B : ℤ) ^ (P.natDegree - 1) * (1 + |N|) := by ring
    have hB_pow : (B : ℤ) ^ (P.natDegree - 1) * ((B : ℤ) * |b i|) ≤
        (B : ℤ) ^ (P.natDegree - 1) * ((C_adj : ℤ) * (1 + |N|)) := by
      have hpow_eq : (B : ℤ) ^ P.natDegree = (B : ℤ) ^ (P.natDegree - 1) * (B : ℤ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hB_le' : (B : ℤ) ^ P.natDegree ≤ (d : ℤ) := by exact_mod_cast hB_le
      calc (B : ℤ) ^ (P.natDegree - 1) * ((B : ℤ) * |b i|)
        _ = (B : ℤ) ^ P.natDegree * |b i| := by rw [hpow_eq, mul_assoc]
        _ ≤ (d : ℤ) * |b i| := mul_le_mul_of_nonneg_right hB_le' (abs_nonneg _)
        _ ≤ (C_adj : ℤ) * (B : ℤ) ^ (P.natDegree - 1) * (1 + |N|) := hdb_abs
        _ = (B : ℤ) ^ (P.natDegree - 1) * ((C_adj : ℤ) * (1 + |N|)) := by ring
    have hB_pow_pos : (0 : ℤ) < (B : ℤ) ^ (P.natDegree - 1) := by positivity
    have hle_Cadj : (B : ℤ) * |b i| ≤ (C_adj : ℤ) * (1 + |N|) :=
      le_of_mul_le_mul_left hB_pow hB_pow_pos
    refine hle_Cadj.trans ?_
    have : (C_adj : ℤ) ≤ ((C_norm + C_adj : ℕ) : ℤ) := by omega
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hmul_eq : x * (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
    let y₁ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₁)
    let y₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
    let β : AdjoinRoot P := ∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)
    have hy1_sum : y₁ = ∑ i : Fin P.natDegree, (M.adjugate i i₁) • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₁)).trans ?_
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    have hy0_sum : y₀ = ∑ i : Fin P.natDegree, (M.adjugate i i₀) • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₀)).trans ?_
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    have hdβ : (d : ℤ) • β = y₁ - N • y₀ := by
      dsimp [β]
      rw [hy1_sum, hy0_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, ← sub_smul,
        hdb i, mul_comm N (M.adjugate i i₀)]
    have hx_dβ : (d : ℤ) • (x * β) = (d : ℤ) • (r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) := by
      rw [← mul_smul_comm, hdβ, mul_sub, mul_smul_comm]
      have hy1 := mul_adjugate_powerBasis_col pb i₁ x
      have hy0 := mul_adjugate_powerBasis_col pb i₀ x
      change x * y₁ = (Algebra.norm ℤ x) • pb.basis i₁ at hy1
      change x * y₀ = (Algebra.norm ℤ x) • pb.basis i₀ at hy0
      rw [hy1, hy0, hr_eq]
      have hb1 : pb.basis i₁ = AdjoinRoot.root P := by
        rw [pb.basis_eq_pow]; simp [i₁]; rfl
      have hb0 : pb.basis i₀ = 1 := by
        rw [pb.basis_eq_pow]; simp [i₀]
      rw [hb1, hb0]
      simp only [Algebra.smul_def, map_mul, mul_sub]
      ring
    apply pb.basis.equivFun.injective
    ext i
    have hi := congr_fun (congr_arg pb.basis.equivFun hx_dβ) i
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hd_ne hi
  refine ⟨B, a, b, r, hB_pos, hB_le, hd_lt, ha_ne, ha_le, hb_bound, ?_, ?_, ha_dvd, hr_eq, hmul_eq⟩
  · omega
  · omega

/-- **Uniqueness of `(d, N, r)` from the Bilinear Factorization Pair `(a, b)`**:
Because `r` is the `θ¹`-coordinate of `(∑ aᵢ θⁱ)(∑ bᵢ θⁱ)`, `-r N` is its `θ⁰`-coordinate,
and `d r = N(∑ aᵢ θⁱ)`, the map `(d, N) ↦ (a, b)` is injective. -/
theorem unique_d_N_of_bilinear_root_factorization {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (a b : Fin P.natDegree → ℤ)
    (d₁ d₂ : ℕ) (N₁ N₂ r₁ r₂ : ℤ) (hr₁ : r₁ ≠ 0)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₂ : ℤ) * r₂)
    (hmul₁ : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r₁ • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N₁))
    (hmul₂ : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r₂ • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N₂)) :
    d₁ = d₂ ∧ N₁ = N₂ ∧ r₁ = r₂ := by
  let pb := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = P.natDegree := rfl
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let i₁ : Fin pb.dim := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hb0 : pb.basis i₀ = 1 := by rw [pb.basis_eq_pow]; simp [i₀]
  have hb1 : pb.basis i₁ = AdjoinRoot.root P := by rw [pb.basis_eq_pow]; simp [i₁]; rfl
  have heq : r₁ • (pb.basis i₁ - N₁ • pb.basis i₀) = r₂ • (pb.basis i₁ - N₂ • pb.basis i₀) := by
    rw [hb1, hb0, Algebra.smul_def N₁, mul_one, Algebra.smul_def N₂, mul_one]
    exact hmul₁.symm.trans hmul₂
  have hc1 := congr_fun (congr_arg pb.basis.equivFun heq) i₁
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Module.Basis.equivFun_self,
    if_true, if_neg hi₀₁, smul_eq_mul, mul_one, mul_zero, sub_zero] at hc1
  have hc0 := congr_fun (congr_arg pb.basis.equivFun heq) i₀
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Module.Basis.equivFun_self,
    if_true, if_neg hi₀₁.symm, smul_eq_mul, mul_one, zero_sub] at hc0
  subst hc1
  have hN : N₁ = N₂ := neg_inj.mp (mul_left_cancel₀ hr₁ hc0)
  have hd_int : (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₁ := hnorm₁.symm.trans hnorm₂
  have hd : d₁ = d₂ := by exact_mod_cast mul_right_cancel₀ hr₁ hd_int
  exact ⟨hd, hN, rfl⟩

/-- **Short Codimension-One Multiplier in `AdjoinRoot P`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`, there exists
a constant `C_P ≥ 1` such that for every `d ≥ 1` and `N : ℤ` with `(d : ℤ) ∣ P.eval N`, in addition
to the short element `x = ∑ aᵢ θⁱ` (`|aᵢ| ≤ B₁ ≤ d^{1/g}`, `N(x) = d r`, `1 ≤ |r| ≤ C_P`) and the
codimension-1 short element `γ = ∑_{j=0}^{g-2} uⱼ θʲ` (`|uⱼ| ≤ B₂ ≤ d^{1/(g-1)}`), there exists a
nonzero multiplier `δ = ∑ vᵢ θⁱ` such that:
1. `x * δ = r • γ ∈ span{1, ..., θ^{g-2}}` (so `(x * δ)_{g-1} = 0`),
2. `B₁ * |vᵢ| ≤ C_P * B₂` for all `i`, and
3. `|vᵢ|^{g-1} ≤ C_P * B₁` for all `i` (so for `g ≥ 3` and `d ≤ M^{g/2}`, `|vᵢ| ≪ M^{1/(2(g-1))}`,
   and the total number of integer vectors `v ∈ ℤ^g` is `O(M^{g/(2(g-1))}) ≤ O(M^{3/4}) = o(M)`). -/
theorem exists_short_codim_one_multiplier {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B₁ B₂ : ℕ) (a v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ) (r : ℤ),
        1 ≤ B₁ ∧ B₁ ^ P.natDegree ≤ d ∧ d < (B₁ + 1) ^ P.natDegree ∧
        1 ≤ B₂ ∧ B₂ ^ (P.natDegree - 1) ≤ d ∧ d < (B₂ + 1) ^ (P.natDegree - 1) ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B₁ : ℤ)) ∧
        (∃ j, u j ≠ 0) ∧ (∀ j, |u j| ≤ (B₂ : ℤ)) ∧
        (∃ i, v i ≠ 0) ∧
        (∀ i, (B₁ : ℤ) * |v i| ≤ (C_P : ℤ) * (B₂ : ℤ)) ∧
        (∀ i, |v i| ^ (P.natDegree - 1) ≤ (C_P : ℤ) * (B₁ : ℤ)) ∧
        1 ≤ r.natAbs ∧ r.natAbs ≤ C_P ∧
        (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) ∧
        (d : ℤ) ∣ ∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ) ∧
        Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r ∧
        (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
          r • (∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)) := by
  obtain ⟨C₁, hC₁_pos, h_full⟩ := exists_bounded_norm_cofactor hmonic (by omega)
  obtain ⟨C₂, hC₂_pos, h_codim⟩ := exists_codim_one_norm_cofactor hmonic hdeg
  obtain ⟨C₃, hC₃_pos, h_adj⟩ := exists_adjugate_adjoinRoot_bound hmonic
  let C_mid : ℕ := P.natDegree * C₃ + C₁
  let C_tot : ℕ := C_mid ^ (P.natDegree - 1) * 2 ^ (P.natDegree * (P.natDegree - 1))
  refine ⟨C_tot, ?_, fun d hd N hPN ↦ ?_⟩
  · have hC_mid_pos : 1 ≤ C_mid := Nat.add_pos_right _ hC₁_pos
    exact Nat.mul_pos (Nat.one_le_pow _ _ hC_mid_pos) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨B₁, a, r', hB₁_pos, hB₁_le, hd_lt₁, ha_ne, ha_le, hr'_pos, hr'_le, ha_dvd, hr'_eq⟩ :=
    h_full d hd N hPN
  obtain ⟨B₂, u, d₂', hB₂_pos, hB₂_le, hd_lt₂, hu_ne, hu_le, hd₂'_pos, hd₂'_le, hu_dvd, hd₂'_eq⟩ :=
    h_codim d hd N hPN
  let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
  let γ : AdjoinRoot P := ∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)
  let pb := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = P.natDegree := rfl
  have hdim' : (AdjoinRoot.powerBasis' hmonic).dim = P.natDegree := rfl
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let M := Algebra.leftMulMatrix pb.basis x
  have hcol_dvd : ∀ (i j : Fin pb.dim), (d : ℤ) ∣ (M.adjugate i j - M.adjugate i i₀ * N ^ (j : ℕ)) :=
    dvd_adjugate_sub_mul_pow_of_dvd_eval hmonic (by omega) d hd N a hPN ha_dvd
  let S : Fin P.natDegree → ℤ := fun i ↦ ∑ j : Fin (P.natDegree - 1), u j * M.adjugate i ⟨(j : ℕ), by omega⟩
  have h_dvd_S : ∀ i : Fin P.natDegree, (d : ℤ) ∣ S i := by
    intro i
    have h_split : S i = (∑ j : Fin (P.natDegree - 1),
        u j * (M.adjugate i ⟨(j : ℕ), by omega⟩ - M.adjugate i i₀ * N ^ (j : ℕ))) +
        M.adjugate i i₀ * (∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) := by
      dsimp [S]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [h_split]
    refine dvd_add ?_ (dvd_mul_of_dvd_right hu_dvd _)
    refine Finset.dvd_sum (fun j _ ↦ dvd_mul_of_dvd_right ?_ _)
    exact hcol_dvd i ⟨(j : ℕ), by omega⟩
  let v : Fin P.natDegree → ℤ := fun i ↦ S i / (d : ℤ)
  have hdv : ∀ i : Fin P.natDegree, (d : ℤ) * v i = S i :=
    fun i ↦ Int.mul_ediv_cancel' (h_dvd_S i)
  have hadj_le : ∀ (i : Fin P.natDegree) (j : Fin pb.dim),
      |M.adjugate i j| ≤ (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) :=
    fun i j ↦ h_adj (B₁ : ℤ) (by positivity) a ha_le i j
  have hS_le : ∀ i : Fin P.natDegree,
      |S i| ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := by
    intro i
    dsimp [S]
    calc |∑ j : Fin (P.natDegree - 1), u j * M.adjugate i ⟨(j : ℕ), by omega⟩|
        ≤ ∑ j : Fin (P.natDegree - 1), |u j * M.adjugate i ⟨(j : ℕ), by omega⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (P.natDegree - 1), (B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1)) := by
          refine Finset.sum_le_sum (fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul (hu_le j) (hadj_le i _) (abs_nonneg _) (by positivity)
      _ = ((P.natDegree - 1 : ℕ) : ℤ) * ((B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1))) := by
          simp [Finset.sum_const]
      _ ≤ (P.natDegree : ℤ) * ((B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le P.natDegree 1
      _ = (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := by ring
  have hv_bound_mid : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |v i| ≤ (C_mid : ℤ) * (B₂ : ℤ) := by
    intro i
    have hd_ge_pow : (B₁ : ℤ) ^ P.natDegree ≤ (d : ℤ) := by exact_mod_cast hB₁_le
    have hpow_split : (B₁ : ℤ) ^ P.natDegree = (B₁ : ℤ) ^ (P.natDegree - 1) * (B₁ : ℤ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h1 : (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |v i|) ≤
        (B₁ : ℤ) ^ (P.natDegree - 1) * ((P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ)) := by
      calc (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |v i|)
          = (B₁ : ℤ) ^ P.natDegree * |v i| := by rw [hpow_split]; ring
        _ ≤ (d : ℤ) * |v i| := mul_le_mul_of_nonneg_right hd_ge_pow (abs_nonneg _)
        _ = |(d : ℤ) * v i| := by symm; rw [abs_mul, abs_of_nonneg (by positivity)]
        _ = |S i| := by rw [hdv i]
        _ ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := hS_le i
        _ = (B₁ : ℤ) ^ (P.natDegree - 1) * ((P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ)) := by ring
    have hB₁_pow_pos : 0 < (B₁ : ℤ) ^ (P.natDegree - 1) := by positivity
    have h2 : (B₁ : ℤ) * |v i| ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ) :=
      le_of_mul_le_mul_left h1 hB₁_pow_pos
    calc (B₁ : ℤ) * |v i|
        ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ) := h2
      _ ≤ (C_mid : ℤ) * (B₂ : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_mid]; linarith
  have hC_mid_le_tot : (C_mid : ℤ) ≤ (C_tot : ℤ) := by
    have h1 : C_mid ≤ C_mid ^ (P.natDegree - 1) := Nat.le_self_pow (by omega) C_mid
    have h2 : C_mid ^ (P.natDegree - 1) ≤ C_tot :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast le_trans h1 h2
  have hv_bound₁ : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |v i| ≤ (C_tot : ℤ) * (B₂ : ℤ) :=
    fun i ↦ le_trans (hv_bound_mid i) (mul_le_mul_of_nonneg_right hC_mid_le_tot (by positivity))
  have hv_bound₂ : ∀ i : Fin P.natDegree, |v i| ^ (P.natDegree - 1) ≤ (C_tot : ℤ) * (B₁ : ℤ) := by
    intro i
    have h_pow_ineq : (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1) ≤
        (C_mid : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) ^ (P.natDegree - 1) := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hv_bound_mid i) (P.natDegree - 1)
    have hB₂_le_B₁ : (B₂ : ℤ) ^ (P.natDegree - 1) ≤
        (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) ^ P.natDegree := by
      have h2B₁ : B₁ + 1 ≤ 2 * B₁ := by omega
      have hd_le : d ≤ (2 * B₁) ^ P.natDegree :=
        le_trans (le_of_lt hd_lt₁) (Nat.pow_le_pow_left h2B₁ P.natDegree)
      have hB₂_d : B₂ ^ (P.natDegree - 1) ≤ (2 * B₁) ^ P.natDegree := le_trans hB₂_le hd_le
      rw [Nat.mul_pow] at hB₂_d
      exact_mod_cast hB₂_d
    have h_comb : (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1) ≤
        (B₁ : ℤ) ^ (P.natDegree - 1) *
          ((C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ)) := by
      calc (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1)
          ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) ^ (P.natDegree - 1) := h_pow_ineq
        _ ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * ((2 ^ P.natDegree : ℤ) * (B₁ : ℤ) ^ P.natDegree) :=
            mul_le_mul_of_nonneg_left hB₂_le_B₁ (by positivity)
        _ = (B₁ : ℤ) ^ (P.natDegree - 1) *
              ((C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ)) := by
            have hpow_split : (B₁ : ℤ) ^ P.natDegree = (B₁ : ℤ) ^ (P.natDegree - 1) * (B₁ : ℤ) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow_split]; ring
    have hB₁_pow_pos : 0 < (B₁ : ℤ) ^ (P.natDegree - 1) := by positivity
    have h_cancel : |v i| ^ (P.natDegree - 1) ≤
        (C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) :=
      le_of_mul_le_mul_left h_comb hB₁_pow_pos
    calc |v i| ^ (P.natDegree - 1)
        ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) := h_cancel
      _ ≤ (C_tot : ℤ) * (B₁ : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_tot]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow2 : 2 ^ P.natDegree ≤ 2 ^ (P.natDegree * (P.natDegree - 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          exact_mod_cast hpow2
  let r : ℤ := Algebra.norm ℤ x / (d : ℤ)
  have hr_eq : Algebra.norm ℤ x = (d : ℤ) * r := by
    have hdvd : (d : ℤ) ∣ Algebra.norm ℤ x := by
      rcases Int.natAbs_eq (Algebra.norm ℤ x) with h | h
      · rw [h, hr'_eq]; exact dvd_mul_right (d : ℤ) (r' : ℤ)
      · rw [h, hr'_eq]; exact dvd_neg.mpr (dvd_mul_right (d : ℤ) (r' : ℤ))
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hr_abs : r.natAbs = r' := by
    have h1 : (Algebra.norm ℤ x).natAbs = d * r.natAbs := by
      rw [hr_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : d * r.natAbs = d * r' := h1.symm.trans hr'_eq
    exact Nat.eq_of_mul_eq_mul_left hd h2
  let δ : AdjoinRoot P := ∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)
  let y_col : Fin (P.natDegree - 1) → AdjoinRoot P :=
    fun j ↦ pb.basis.equivFun.symm (fun i ↦ M.adjugate i ⟨(j : ℕ), by omega⟩)
  have hdδ : (d : ℤ) • δ = ∑ j : Fin (P.natDegree - 1), u j • y_col j := by
    have hy_sum : ∀ j : Fin (P.natDegree - 1),
        y_col j = ∑ i : Fin P.natDegree, M.adjugate i ⟨(j : ℕ), by omega⟩ • (AdjoinRoot.root P) ^ (i : ℕ) := by
      intro j
      refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i ⟨(j : ℕ), by omega⟩)).trans ?_
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    dsimp [δ]
    rw [Finset.smul_sum]
    have h1 : (∑ i : Fin P.natDegree, (d : ℤ) • v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
        ∑ i : Fin P.natDegree, ∑ j : Fin (P.natDegree - 1),
          (u j * M.adjugate i ⟨(j : ℕ), by omega⟩) • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [← smul_assoc, smul_eq_mul, hdv i]
      dsimp [S]
      rw [Finset.sum_smul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [hy_sum j, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [← smul_assoc, smul_eq_mul]
  have hmul_eq : x * δ = r • γ := by
    have hx_dδ : (d : ℤ) • (x * δ) = (d : ℤ) • (r • γ) := by
      rw [← mul_smul_comm, hdδ, Finset.mul_sum]
      have h_rhs : (d : ℤ) • (r • γ) = ∑ j : Fin (P.natDegree - 1), u j • (x * y_col j) := by
        dsimp [γ]
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        have hyj := mul_adjugate_powerBasis_col pb ⟨(j : ℕ), by omega⟩ x
        change x * y_col j = (Algebra.norm ℤ x) • pb.basis ⟨(j : ℕ), by omega⟩ at hyj
        have hbj : pb.basis ⟨(j : ℕ), by omega⟩ = (AdjoinRoot.root P) ^ (j : ℕ) := by
          rw [pb.basis_eq_pow]; rfl
        rw [hyj, hbj, hr_eq, ← smul_assoc, ← smul_assoc, ← smul_assoc]
        congr 1; ring
      rw [h_rhs]
      refine Finset.sum_congr rfl (fun j _ ↦ mul_smul_comm (u j) x (y_col j))
    apply pb.basis.equivFun.injective
    ext i
    have hi := congr_fun (congr_arg pb.basis.equivFun hx_dδ) i
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hd_ne hi
  have hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0 := by
    by_contra! hv_zero
    have hδ_zero : δ = 0 := by
      dsimp [δ]; simp [hv_zero]
    have hrγ_zero : r • γ = 0 := by
      rw [← hmul_eq, hδ_zero, mul_zero]
    have hr_ne : r ≠ 0 := by omega
    have hγ_zero : γ = 0 := by
      apply pb.basis.equivFun.injective
      ext k
      have hk := congr_fun (congr_arg pb.basis.equivFun hrγ_zero) k
      rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
      have hk0 : pb.basis.equivFun γ k = 0 := mul_left_cancel₀ hr_ne (hk.trans (mul_zero r).symm)
      rw [hk0, map_zero, Pi.zero_apply]
    have hnorm_γ : (Algebra.norm ℤ γ).natAbs = 0 := by
      have : Nonempty (Fin pb.dim) := ⟨i₀⟩
      rw [hγ_zero, Algebra.norm_eq_matrix_det pb.basis, map_zero, Matrix.det_zero, Int.natAbs_zero]
    have hnorm_pos : 1 ≤ (Algebra.norm ℤ γ).natAbs := by
      rw [hd₂'_eq]
      exact Nat.mul_pos hd hd₂'_pos
    omega
  have hr'_le_tot : r' ≤ C_tot := by
    have h1 : r' ≤ C_mid := by dsimp [C_mid]; omega
    exact le_trans h1 (by exact_mod_cast hC_mid_le_tot)
  refine ⟨B₁, B₂, a, v, u, r, hB₁_pos, hB₁_le, hd_lt₁, hB₂_pos, hB₂_le, hd_lt₂,
    ha_ne, ha_le, hu_ne, hu_le, hv_ne, hv_bound₁, hv_bound₂, ?_, ?_, ha_dvd, hu_dvd, hr_eq, hmul_eq⟩
  · omega
  · omega

/-- **Complete Order-Ideal Bilinear & Syzygy System in `AdjoinRoot P`**:
Unifies the bilinear root factorization `x * β = r • (θ - N)` and the short codimension-1
multiplier `x * δ = r • γ`, together with the uniform rank-1 outer product bound
`|a i * b j| ≤ C_P * (1 + |N|)` and the `x`-free cross-syzygy `(θ - N) * δ = γ * β` in `AdjoinRoot P`. -/
theorem exists_complete_order_ideal_system {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B₁ B₂ : ℕ) (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ) (r : ℤ),
        1 ≤ B₁ ∧ B₁ ^ P.natDegree ≤ d ∧ d < (B₁ + 1) ^ P.natDegree ∧
        1 ≤ B₂ ∧ B₂ ^ (P.natDegree - 1) ≤ d ∧ d < (B₂ + 1) ^ (P.natDegree - 1) ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B₁ : ℤ)) ∧
        (∀ i, (B₁ : ℤ) * |b i| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∀ i j, |a i * b j| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∃ j, u j ≠ 0) ∧ (∀ j, |u j| ≤ (B₂ : ℤ)) ∧
        (∃ i, v i ≠ 0) ∧
        (∀ i, (B₁ : ℤ) * |v i| ≤ (C_P : ℤ) * (B₂ : ℤ)) ∧
        (∀ i, |v i| ^ (P.natDegree - 1) ≤ (C_P : ℤ) * (B₁ : ℤ)) ∧
        1 ≤ r.natAbs ∧ r.natAbs ≤ C_P ∧
        (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) ∧
        (d : ℤ) ∣ ∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ) ∧
        Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r ∧
        (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
          r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) ∧
        (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
          r • (∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)) ∧
        (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) *
          (∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
          (∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)) *
            (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) := by
  obtain ⟨C₂, hC₂_pos, h_codim⟩ := exists_codim_one_norm_cofactor hmonic hdeg
  obtain ⟨C₃, hC₃_pos, h_adj⟩ := exists_adjugate_adjoinRoot_bound hmonic
  obtain ⟨C_bi, hC_bi_pos, h_bi⟩ := exists_bilinear_root_factorization hmonic hdeg
  let C_mid : ℕ := P.natDegree * C₃ + C_bi
  let C_tot : ℕ := C_mid ^ (P.natDegree - 1) * 2 ^ (P.natDegree * (P.natDegree - 1))
  refine ⟨C_tot, ?_, fun d hd N hPN ↦ ?_⟩
  · have hC_mid_pos : 1 ≤ C_mid := Nat.add_pos_right _ hC_bi_pos
    exact Nat.mul_pos (Nat.one_le_pow _ _ hC_mid_pos) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨B₁, a, b, r, hB₁_pos, hB₁_le, hd_lt₁, ha_ne, ha_le, hb_le, hr_pos, hr_le,
    ha_dvd, hr_eq, hmul_β⟩ := h_bi d hd N hPN
  obtain ⟨B₂, u, d₂', hB₂_pos, hB₂_le, hd_lt₂, hu_ne, hu_le, hd₂'_pos, hd₂'_le, hu_dvd, hd₂'_eq⟩ :=
    h_codim d hd N hPN
  let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
  let β : AdjoinRoot P := ∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)
  let γ : AdjoinRoot P := ∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)
  let pb := AdjoinRoot.powerBasis' hmonic
  have hdim : pb.dim = P.natDegree := rfl
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let M := Algebra.leftMulMatrix pb.basis x
  have hcol_dvd : ∀ (i j : Fin pb.dim), (d : ℤ) ∣ (M.adjugate i j - M.adjugate i i₀ * N ^ (j : ℕ)) :=
    dvd_adjugate_sub_mul_pow_of_dvd_eval hmonic (by omega) d hd N a hPN ha_dvd
  let S : Fin P.natDegree → ℤ := fun i ↦ ∑ j : Fin (P.natDegree - 1), u j * M.adjugate i ⟨(j : ℕ), by omega⟩
  have h_dvd_S : ∀ i : Fin P.natDegree, (d : ℤ) ∣ S i := by
    intro i
    have h_split : S i = (∑ j : Fin (P.natDegree - 1),
        u j * (M.adjugate i ⟨(j : ℕ), by omega⟩ - M.adjugate i i₀ * N ^ (j : ℕ))) +
        M.adjugate i i₀ * (∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) := by
      dsimp [S]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [h_split]
    refine dvd_add ?_ (dvd_mul_of_dvd_right hu_dvd _)
    refine Finset.dvd_sum (fun j _ ↦ dvd_mul_of_dvd_right ?_ _)
    exact hcol_dvd i ⟨(j : ℕ), by omega⟩
  let v : Fin P.natDegree → ℤ := fun i ↦ S i / (d : ℤ)
  have hdv : ∀ i : Fin P.natDegree, (d : ℤ) * v i = S i :=
    fun i ↦ Int.mul_ediv_cancel' (h_dvd_S i)
  have hadj_le : ∀ (i : Fin P.natDegree) (j : Fin pb.dim),
      |M.adjugate i j| ≤ (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) :=
    fun i j ↦ h_adj (B₁ : ℤ) (by positivity) a ha_le i j
  have hS_le : ∀ i : Fin P.natDegree,
      |S i| ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := by
    intro i
    dsimp [S]
    calc |∑ j : Fin (P.natDegree - 1), u j * M.adjugate i ⟨(j : ℕ), by omega⟩|
        ≤ ∑ j : Fin (P.natDegree - 1), |u j * M.adjugate i ⟨(j : ℕ), by omega⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (P.natDegree - 1), (B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1)) := by
          refine Finset.sum_le_sum (fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul (hu_le j) (hadj_le i _) (abs_nonneg _) (by positivity)
      _ = ((P.natDegree - 1 : ℕ) : ℤ) * ((B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1))) := by
          simp [Finset.sum_const]
      _ ≤ (P.natDegree : ℤ) * ((B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le P.natDegree 1
      _ = (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := by ring
  have hv_bound_mid : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |v i| ≤ (C_mid : ℤ) * (B₂ : ℤ) := by
    intro i
    have hd_ge_pow : (B₁ : ℤ) ^ P.natDegree ≤ (d : ℤ) := by exact_mod_cast hB₁_le
    have hpow_split : (B₁ : ℤ) ^ P.natDegree = (B₁ : ℤ) ^ (P.natDegree - 1) * (B₁ : ℤ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h1 : (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |v i|) ≤
        (B₁ : ℤ) ^ (P.natDegree - 1) * ((P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ)) := by
      calc (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |v i|)
          = (B₁ : ℤ) ^ P.natDegree * |v i| := by rw [hpow_split]; ring
        _ ≤ (d : ℤ) * |v i| := mul_le_mul_of_nonneg_right hd_ge_pow (abs_nonneg _)
        _ = |(d : ℤ) * v i| := by symm; rw [abs_mul, abs_of_nonneg (by positivity)]
        _ = |S i| := by rw [hdv i]
        _ ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := hS_le i
        _ = (B₁ : ℤ) ^ (P.natDegree - 1) * ((P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ)) := by ring
    have hB₁_pow_pos : 0 < (B₁ : ℤ) ^ (P.natDegree - 1) := by positivity
    have h2 : (B₁ : ℤ) * |v i| ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ) :=
      le_of_mul_le_mul_left h1 hB₁_pow_pos
    calc (B₁ : ℤ) * |v i|
        ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ) := h2
      _ ≤ (C_mid : ℤ) * (B₂ : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_mid]; linarith
  have hC_mid_le_tot : (C_mid : ℤ) ≤ (C_tot : ℤ) := by
    have h1 : C_mid ^ 1 ≤ C_mid ^ (P.natDegree - 1) :=
      Nat.pow_le_pow_right (Nat.add_pos_right _ hC_bi_pos) (by omega)
    rw [pow_one] at h1
    have h2 : C_mid ^ (P.natDegree - 1) ≤ C_tot :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast le_trans h1 h2
  have hC_bi_le_tot : (C_bi : ℤ) ≤ (C_tot : ℤ) := by
    have h1 : (C_bi : ℤ) ≤ (C_mid : ℤ) := by dsimp [C_mid]; omega
    exact le_trans h1 hC_mid_le_tot
  have hv_bound₁ : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |v i| ≤ (C_tot : ℤ) * (B₂ : ℤ) :=
    fun i ↦ le_trans (hv_bound_mid i) (mul_le_mul_of_nonneg_right hC_mid_le_tot (by positivity))
  have hv_bound₂ : ∀ i : Fin P.natDegree, |v i| ^ (P.natDegree - 1) ≤ (C_tot : ℤ) * (B₁ : ℤ) := by
    intro i
    have h_pow_ineq : (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1) ≤
        (C_mid : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) ^ (P.natDegree - 1) := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hv_bound_mid i) (P.natDegree - 1)
    have hB₂_le_B₁ : (B₂ : ℤ) ^ (P.natDegree - 1) ≤
        (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) ^ P.natDegree := by
      have h2B₁ : B₁ + 1 ≤ 2 * B₁ := by omega
      have hd_le : d ≤ (2 * B₁) ^ P.natDegree :=
        le_trans (le_of_lt hd_lt₁) (Nat.pow_le_pow_left h2B₁ P.natDegree)
      have hB₂_d : B₂ ^ (P.natDegree - 1) ≤ (2 * B₁) ^ P.natDegree := le_trans hB₂_le hd_le
      rw [Nat.mul_pow] at hB₂_d
      exact_mod_cast hB₂_d
    have h_comb : (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1) ≤
        (B₁ : ℤ) ^ (P.natDegree - 1) *
          ((C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ)) := by
      calc (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1)
          ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) ^ (P.natDegree - 1) := h_pow_ineq
        _ ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * ((2 ^ P.natDegree : ℤ) * (B₁ : ℤ) ^ P.natDegree) :=
            mul_le_mul_of_nonneg_left hB₂_le_B₁ (by positivity)
        _ = (B₁ : ℤ) ^ (P.natDegree - 1) *
              ((C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ)) := by
            have hpow_split : (B₁ : ℤ) ^ P.natDegree = (B₁ : ℤ) ^ (P.natDegree - 1) * (B₁ : ℤ) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow_split]; ring
    have hB₁_pow_pos : 0 < (B₁ : ℤ) ^ (P.natDegree - 1) := by positivity
    have h_cancel : |v i| ^ (P.natDegree - 1) ≤
        (C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) :=
      le_of_mul_le_mul_left h_comb hB₁_pow_pos
    calc |v i| ^ (P.natDegree - 1)
        ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) := h_cancel
      _ ≤ (C_tot : ℤ) * (B₁ : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_tot]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow2 : 2 ^ P.natDegree ≤ 2 ^ (P.natDegree * (P.natDegree - 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          exact_mod_cast hpow2
  have hb_bound_tot : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |b i| ≤ (C_tot : ℤ) * (1 + |N|) :=
    fun i ↦ le_trans (hb_le i) (mul_le_mul_of_nonneg_right hC_bi_le_tot (by positivity))
  have hab_bound : ∀ i j : Fin P.natDegree, |a i * b j| ≤ (C_tot : ℤ) * (1 + |N|) := by
    intro i j
    have hB₁_zpos : (0 : ℤ) < (B₁ : ℤ) := by positivity
    have h_mul : (B₁ : ℤ) * |a i * b j| ≤ (B₁ : ℤ) * ((C_tot : ℤ) * (1 + |N|)) := by
      rw [abs_mul, ← mul_assoc, mul_comm (B₁ : ℤ) |a i|, mul_assoc]
      exact mul_le_mul (ha_le i) (hb_bound_tot j) (by positivity) (by positivity)
    exact le_of_mul_le_mul_left h_mul hB₁_zpos
  let δ : AdjoinRoot P := ∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)
  let y_col : Fin (P.natDegree - 1) → AdjoinRoot P :=
    fun j ↦ pb.basis.equivFun.symm (fun i ↦ M.adjugate i ⟨(j : ℕ), by omega⟩)
  have hdδ : (d : ℤ) • δ = ∑ j : Fin (P.natDegree - 1), u j • y_col j := by
    have hy_sum : ∀ j : Fin (P.natDegree - 1),
        y_col j = ∑ i : Fin P.natDegree, M.adjugate i ⟨(j : ℕ), by omega⟩ • (AdjoinRoot.root P) ^ (i : ℕ) := by
      intro j
      refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i ⟨(j : ℕ), by omega⟩)).trans ?_
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    dsimp [δ]
    rw [Finset.smul_sum]
    have h1 : (∑ i : Fin P.natDegree, (d : ℤ) • v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
        ∑ i : Fin P.natDegree, ∑ j : Fin (P.natDegree - 1),
          (u j * M.adjugate i ⟨(j : ℕ), by omega⟩) • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [← smul_assoc, smul_eq_mul, hdv i]
      dsimp [S]
      rw [Finset.sum_smul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [hy_sum j, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [← smul_assoc, smul_eq_mul]
  have hmul_δ : x * δ = r • γ := by
    have hx_dδ : (d : ℤ) • (x * δ) = (d : ℤ) • (r • γ) := by
      rw [← mul_smul_comm, hdδ, Finset.mul_sum]
      have h_rhs : (d : ℤ) • (r • γ) = ∑ j : Fin (P.natDegree - 1), u j • (x * y_col j) := by
        dsimp [γ]
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        have hyj := mul_adjugate_powerBasis_col pb ⟨(j : ℕ), by omega⟩ x
        change x * y_col j = (Algebra.norm ℤ x) • pb.basis ⟨(j : ℕ), by omega⟩ at hyj
        have hbj : pb.basis ⟨(j : ℕ), by omega⟩ = (AdjoinRoot.root P) ^ (j : ℕ) := by
          rw [pb.basis_eq_pow]; rfl
        rw [hyj, hbj, hr_eq, ← smul_assoc, ← smul_assoc, ← smul_assoc]
        congr 1; ring
      rw [h_rhs]
      refine Finset.sum_congr rfl (fun j _ ↦ mul_smul_comm (u j) x (y_col j))
    apply pb.basis.equivFun.injective
    ext i
    have hi := congr_fun (congr_arg pb.basis.equivFun hx_dδ) i
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hd_ne hi
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h1 : Algebra.norm ℤ x = 0 := by
      have : Nonempty (Fin pb.dim) := ⟨i₀⟩
      rw [hx0, Algebra.norm_eq_matrix_det pb.basis, map_zero, Matrix.det_zero]
    have h2 : (d : ℤ) * r ≠ 0 := mul_ne_zero (by omega) (by omega)
    exact h2 (hr_eq.symm.trans h1)
  have h_cross : (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) * δ = γ * β := by
    apply mul_left_cancel₀ hx_ne
    calc x * ((AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) * δ)
        = (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) * (x * δ) := by ring
      _ = (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) * (r • γ) := by rw [hmul_δ]
      _ = γ * (r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) := by
          rw [mul_smul_comm, mul_comm, mul_smul_comm]
      _ = γ * (x * β) := by rw [hmul_β]
      _ = x * (γ * β) := by ring
  have hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0 := by
    by_contra! hv_zero
    have hδ_zero : δ = 0 := by
      dsimp [δ]; simp [hv_zero]
    have hrγ_zero : r • γ = 0 := by
      rw [← hmul_δ, hδ_zero, mul_zero]
    have hr_ne : r ≠ 0 := by omega
    have hγ_zero : γ = 0 := by
      apply pb.basis.equivFun.injective
      ext k
      have hk := congr_fun (congr_arg pb.basis.equivFun hrγ_zero) k
      rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
      have hk0 : pb.basis.equivFun γ k = 0 := mul_left_cancel₀ hr_ne (hk.trans (mul_zero r).symm)
      rw [hk0, map_zero, Pi.zero_apply]
    have hnorm_γ : (Algebra.norm ℤ γ).natAbs = 0 := by
      have : Nonempty (Fin pb.dim) := ⟨i₀⟩
      rw [hγ_zero, Algebra.norm_eq_matrix_det pb.basis, map_zero, Matrix.det_zero, Int.natAbs_zero]
    have hnorm_pos : 1 ≤ (Algebra.norm ℤ γ).natAbs := by
      rw [hd₂'_eq]
      exact Nat.mul_pos hd hd₂'_pos
    omega
  refine ⟨B₁, B₂, a, b, v, u, r, hB₁_pos, hB₁_le, hd_lt₁, hB₂_pos, hB₂_le, hd_lt₂,
    ha_ne, ha_le, hb_bound_tot, hab_bound, hu_ne, hu_le, hv_ne, hv_bound₁, hv_bound₂,
    hr_pos, ?_, ha_dvd, hu_dvd, hr_eq, hmul_β, hmul_δ, h_cross⟩
  exact le_trans hr_le (by exact_mod_cast hC_bi_le_tot)

/-- **Exact Polynomial Cofactor Identity for Adjugate Columns in `AdjoinRoot P`**:
For any nonzero `x ∈ AdjoinRoot P` (`P` monic of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`),
letting `M = Algebra.leftMulMatrix pb.basis x`, the polynomial lifts `Y₀(X)` and `Y₁(X)` of the
first two columns of `M.adjugate` satisfy the exact polynomial identity in `ℤ[X]`:
`Y₁(X) = X * Y₀(X) - C (M.adjugate i_last i₀) * P`,
and hence for every `N : ℤ`:
`(∑ i, (M.adjugate i i₁ - M.adjugate i i₀ * N) * N ^ i) = - M.adjugate i_last i₀ * P.eval N`. -/
theorem adjugate_col_one_eval_sub_mul_eval {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (x : AdjoinRoot P) (hx : x ≠ 0) (N : ℤ) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    (∑ i : Fin P.natDegree, (M.adjugate i i₁ - M.adjugate i i₀ * N) * N ^ (i : ℕ)) =
      - M.adjugate i_last i₀ * P.eval N := by
  intro pb i₀ i₁ i_last M
  have hdim : pb.dim = P.natDegree := rfl
  let y₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
  let y₁ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₁)
  have hy₀_mul : x * y₀ = (Algebra.norm ℤ x) • (1 : AdjoinRoot P) := by
    rw [Algebra.smul_def, mul_one]
    exact mul_adjugate_powerBasis pb (by change 0 < P.natDegree; omega) x
  have hy₁_mul : x * y₁ = (Algebra.norm ℤ x) • AdjoinRoot.root P := by
    have h1 := mul_adjugate_powerBasis_col pb i₁ x
    have hb1 : pb.basis i₁ = AdjoinRoot.root P := by
      rw [pb.basis_eq_pow]; simp [i₁]; rfl
    rwa [hb1] at h1
  have hy₁_eq : y₁ = AdjoinRoot.root P * y₀ := by
    apply mul_left_cancel₀ hx
    calc x * y₁ = (Algebra.norm ℤ x) • AdjoinRoot.root P := hy₁_mul
      _ = AdjoinRoot.root P * ((Algebra.norm ℤ x) • (1 : AdjoinRoot P)) := by
          rw [mul_smul_comm, mul_one]
      _ = AdjoinRoot.root P * (x * y₀) := by rw [hy₀_mul]
      _ = x * (AdjoinRoot.root P * y₀) := by ring
  let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
  let Y₁ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₁) * X ^ (i : ℕ)
  have hy₀_sum : y₀ = ∑ i : Fin P.natDegree, (M.adjugate i i₀) • (AdjoinRoot.root P) ^ (i : ℕ) := by
    refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₀)).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hy₁_sum : y₁ = ∑ i : Fin P.natDegree, (M.adjugate i i₁) • (AdjoinRoot.root P) ^ (i : ℕ) := by
    refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₁)).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hmk_Y₀ : AdjoinRoot.mk P Y₀ = y₀ := by
    dsimp [Y₀]
    rw [hy₀_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_Y₁ : AdjoinRoot.mk P Y₁ = y₁ := by
    dsimp [Y₁]
    rw [hy₁_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  let Q_diff : ℤ[X] := Y₁ - (X * Y₀ - C (M.adjugate i_last i₀) * P)
  have hmk_Q : AdjoinRoot.mk P Q_diff = 0 := by
    dsimp [Q_diff]
    rw [map_sub, map_sub, map_mul, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_self, mul_zero,
      sub_zero, hmk_Y₁, hmk_Y₀, hy₁_eq, sub_self]
  have hdvd_Q : P ∣ Q_diff := AdjoinRoot.mk_eq_zero.mp hmk_Q
  have hcoeff_Y₀ : ∀ k : ℕ, Y₀.coeff k =
      if hk : k < P.natDegree then M.adjugate ⟨k, hk⟩ i₀ else 0 := by
    intro k
    dsimp [Y₀]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp; rfl
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Y₁ : ∀ k : ℕ, Y₁.coeff k =
      if hk : k < P.natDegree then M.adjugate ⟨k, hk⟩ i₁ else 0 := by
    intro k
    dsimp [Y₁]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp; rfl
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hQ_zero : Q_diff = 0 := by
    by_contra hQ_ne
    have hdeg_le : P.natDegree ≤ Q_diff.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_Q hQ_ne
    have h_coeff_ge : ∀ k : ℕ, P.natDegree ≤ k → Q_diff.coeff k = 0 := by
      intro k hk
      dsimp [Q_diff]
      rw [coeff_sub, coeff_sub, coeff_C_mul, hcoeff_Y₁ k, dif_neg (by omega)]
      have hX_Y₀ : (X * Y₀).coeff k = Y₀.coeff (k - 1) := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
        conv_lhs => rw [hk1, coeff_X_mul]
      rcases eq_or_lt_of_le hk with hk_eq | hlt
      · subst hk_eq
        have hk_pred : P.natDegree - 1 < P.natDegree := by omega
        rw [hX_Y₀, hcoeff_Y₀ (P.natDegree - 1), dif_pos hk_pred, Polynomial.coeff_natDegree,
          hmonic.leadingCoeff, mul_one]
        change (0 : ℤ) - (M.adjugate i_last i₀ - M.adjugate i_last i₀) = 0
        ring
      · have hk_pred : ¬ (k - 1 < P.natDegree) := by omega
        rw [hX_Y₀, hcoeff_Y₀ (k - 1), dif_neg hk_pred,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        ring
    have hlead : Q_diff.leadingCoeff = 0 := by
      rw [← Polynomial.coeff_natDegree]
      exact h_coeff_ge Q_diff.natDegree hdeg_le
    exact hQ_ne (Polynomial.leadingCoeff_eq_zero.mp hlead)
  have hev_Q : Q_diff.eval N = 0 := by rw [hQ_zero, eval_zero]
  dsimp [Q_diff] at hev_Q
  simp only [eval_sub, eval_mul, eval_X, eval_C] at hev_Q
  have hev_Y₀ : Y₀.eval N = ∑ i : Fin P.natDegree, M.adjugate i i₀ * N ^ (i : ℕ) := by
    dsimp [Y₀]; simp [eval_finsetSum]
  have hev_Y₁ : Y₁.eval N = ∑ i : Fin P.natDegree, M.adjugate i i₁ * N ^ (i : ℕ) := by
    dsimp [Y₁]; simp [eval_finsetSum]
  have h_sum_split : (∑ i : Fin P.natDegree, (M.adjugate i i₁ - M.adjugate i i₀ * N) * N ^ (i : ℕ)) =
      Y₁.eval N - N * Y₀.eval N := by
    rw [hev_Y₁, hev_Y₀, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [h_sum_split]
  linarith

/-- **Complementary Divisor Evaluation Identity for Bilinear Root Factorizations**:
Whenever `x = ∑ i, a i • θ^i` and `β = ∑ i, b i • θ^i` in `AdjoinRoot P` satisfy
`(d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N` for all `i` and `(d : ℤ) ∣ P.eval N`,
the evaluation of `B(X) = ∑ i, b i X^i` at `X = N` is an exact multiple of the complementary
divisor `d' = P.eval N / d`:
`∑ i : Fin P.natDegree, b i * N ^ (i : ℕ) = - M.adjugate i_last i₀ * (P.eval N / (d : ℤ))`. -/
theorem dual_poly_eval_eq_neg_adjugate_mul_div {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N : ℤ) (hPN : (d : ℤ) ∣ P.eval N)
    (x : AdjoinRoot P) (hx : x ≠ 0) (b : Fin P.natDegree → ℤ)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
      - M.adjugate i_last i₀ * (P.eval N / (d : ℤ)) := by
  intro pb i₀ i_last M
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hd_ne
  have h_lhs : (d : ℤ) * (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
      ∑ i : Fin P.natDegree, (M.adjugate i i₁ - M.adjugate i i₀ * N) * N ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [← mul_assoc, hdb i]
  rw [h_lhs, adjugate_col_one_eval_sub_mul_eval hmonic hdeg x hx N]
  have hd_div : (d : ℤ) * (P.eval N / (d : ℤ)) = P.eval N := Int.mul_ediv_cancel' hPN
  calc - M.adjugate i_last i₀ * P.eval N
      = - M.adjugate i_last i₀ * ((d : ℤ) * (P.eval N / (d : ℤ))) := by rw [hd_div]
    _ = (d : ℤ) * (- M.adjugate i_last i₀ * (P.eval N / (d : ℤ))) := by ring

/-- **Non-Vanishing of the Leading Adjugate Coordinate `s_{g-1}(a)` for Large Divisors**:
Whenever `b` is nonzero with `|b i| < N` for all `i` (which holds automatically whenever
`B > 2 * C_P` and `N ≥ 1`), the evaluation `∑ i, b i * N ^ i` is nonzero by base-`N` uniqueness,
and hence the leading adjugate entry `M.adjugate i_last i₀` is guaranteed to be nonzero! -/
theorem dual_poly_eval_ne_zero_and_adjugate_ne_zero {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N : ℤ)
    (hPN : (d : ℤ) ∣ P.eval N) (x : AdjoinRoot P) (hx : x ≠ 0) (b : Fin P.natDegree → ℤ)
    (hb_ne : ∃ i, b i ≠ 0) (hb_lt : ∀ i, |b i| < N)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) ≠ 0 ∧
      M.adjugate i_last i₀ ≠ 0 ∧
      P.eval N / (d : ℤ) ≠ 0 := by
  intro pb i₀ i_last M
  have hev_ne : (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) ≠ 0 := by
    intro hzero
    rcases hb_ne with ⟨i, hi⟩
    exact hi (base_n_sum_eq_zero_of_abs_lt P.natDegree N b hb_lt hzero i)
  have heq := dual_poly_eval_eq_neg_adjugate_mul_div hmonic hdeg d hd N hPN x hx b hdb
  change (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
    - M.adjugate i_last i₀ * (P.eval N / (d : ℤ)) at heq
  have hprod_ne : - M.adjugate i_last i₀ * (P.eval N / (d : ℤ)) ≠ 0 := heq ▸ hev_ne
  refine ⟨hev_ne, ?_, ?_⟩
  · intro hadj0
    apply hprod_ne
    rw [hadj0, neg_zero, zero_mul]
  · exact right_ne_zero_of_mul hprod_ne

/-- **Balanced Base-`n` Digit Uniqueness**:
If two integer tuples `a, a' : Fin m → ℤ` satisfy `|a i - a' i| < n` for all `i` (in particular,
if `2 * |a i| < n` and `2 * |a' i| < n`) and have the same base-`n` evaluation
`∑ i, a i * n ^ i = ∑ i, a' i * n ^ i`, then `a = a'`.
Consequently, for `N > 2 * B₁`, the short algebraic element `x = ∑ aᵢ θⁱ` is uniquely determined
by the single integer `A(N) = m_a * d`, and for `B₁ > 4 * C_P`, the dual element `β = ∑ bᵢ θⁱ`
is uniquely determined by the single integer `B(N) = - s_{g-1}(a) * (P(N) / d)`. -/
theorem unique_coeffs_of_eval_eq_of_abs_sub_lt (m : ℕ) (n : ℤ) (a a' : Fin m → ℤ)
    (hdiff : ∀ i : Fin m, |a i - a' i| < n)
    (heval : (∑ i : Fin m, a i * n ^ (i : ℕ)) = ∑ i : Fin m, a' i * n ^ (i : ℕ)) :
    a = a' := by
  ext i
  have hsum : (∑ j : Fin m, (a j - a' j) * n ^ (j : ℕ)) = 0 := by
    have h1 : (∑ j : Fin m, (a j - a' j) * n ^ (j : ℕ)) =
        (∑ j : Fin m, a j * n ^ (j : ℕ)) - ∑ j : Fin m, a' j * n ^ (j : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [h1, heval, sub_self]
  have hzero := base_n_sum_eq_zero_of_abs_lt m n (fun j ↦ a j - a' j) hdiff hsum i
  linarith

/-- **Leading-Row Adjugate Recurrence (`s_{g-2}(a)` vs `s_{g-1}(a)`)**:
For any nonzero `x ∈ AdjoinRoot P` (`P` monic of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`),
the `(g - 1, 1)` entry of `M.adjugate` is given in terms of the `0`-th column of `M.adjugate` by:
`M.adjugate i_last i₁ = M.adjugate i_penult i₀ - M.adjugate i_last i₀ * P.coeff (P.natDegree - 1)`. -/
theorem adjugate_last_col_one_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (x : AdjoinRoot P) (hx : x ≠ 0) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    M.adjugate i_last i₁ =
      M.adjugate i_penult i₀ - M.adjugate i_last i₀ * P.coeff (P.natDegree - 1) := by
  intro pb i₀ i₁ i_penult i_last M
  have hdim : pb.dim = P.natDegree := rfl
  let y₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
  let y₁ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₁)
  have hy₀_mul : x * y₀ = (Algebra.norm ℤ x) • (1 : AdjoinRoot P) := by
    rw [Algebra.smul_def, mul_one]
    exact mul_adjugate_powerBasis pb (by change 0 < P.natDegree; omega) x
  have hy₁_mul : x * y₁ = (Algebra.norm ℤ x) • AdjoinRoot.root P := by
    have h1 := mul_adjugate_powerBasis_col pb i₁ x
    have hb1 : pb.basis i₁ = AdjoinRoot.root P := by
      rw [pb.basis_eq_pow]; simp [i₁]; rfl
    rwa [hb1] at h1
  have hy₁_eq : y₁ = AdjoinRoot.root P * y₀ := by
    apply mul_left_cancel₀ hx
    calc x * y₁ = (Algebra.norm ℤ x) • AdjoinRoot.root P := hy₁_mul
      _ = AdjoinRoot.root P * ((Algebra.norm ℤ x) • (1 : AdjoinRoot P)) := by
          rw [mul_smul_comm, mul_one]
      _ = AdjoinRoot.root P * (x * y₀) := by rw [hy₀_mul]
      _ = x * (AdjoinRoot.root P * y₀) := by ring
  let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
  let Y₁ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₁) * X ^ (i : ℕ)
  have hy₀_sum : y₀ = ∑ i : Fin P.natDegree, (M.adjugate i i₀) • (AdjoinRoot.root P) ^ (i : ℕ) := by
    refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₀)).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hy₁_sum : y₁ = ∑ i : Fin P.natDegree, (M.adjugate i i₁) • (AdjoinRoot.root P) ^ (i : ℕ) := by
    refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₁)).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hmk_Y₀ : AdjoinRoot.mk P Y₀ = y₀ := by
    dsimp [Y₀]
    rw [hy₀_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_Y₁ : AdjoinRoot.mk P Y₁ = y₁ := by
    dsimp [Y₁]
    rw [hy₁_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  let Q_diff : ℤ[X] := Y₁ - (X * Y₀ - C (M.adjugate i_last i₀) * P)
  have hmk_Q : AdjoinRoot.mk P Q_diff = 0 := by
    dsimp [Q_diff]
    rw [map_sub, map_sub, map_mul, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_self, mul_zero,
      sub_zero, hmk_Y₁, hmk_Y₀, hy₁_eq, sub_self]
  have hdvd_Q : P ∣ Q_diff := AdjoinRoot.mk_eq_zero.mp hmk_Q
  have hcoeff_Y₀ : ∀ k : ℕ, Y₀.coeff k =
      if hk : k < P.natDegree then M.adjugate ⟨k, hk⟩ i₀ else 0 := by
    intro k
    dsimp [Y₀]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp; rfl
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Y₁ : ∀ k : ℕ, Y₁.coeff k =
      if hk : k < P.natDegree then M.adjugate ⟨k, hk⟩ i₁ else 0 := by
    intro k
    dsimp [Y₁]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp; rfl
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hQ_zero : Q_diff = 0 := by
    by_contra hQ_ne
    have hdeg_le : P.natDegree ≤ Q_diff.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_Q hQ_ne
    have h_coeff_ge : ∀ k : ℕ, P.natDegree ≤ k → Q_diff.coeff k = 0 := by
      intro k hk
      dsimp [Q_diff]
      rw [coeff_sub, coeff_sub, coeff_C_mul, hcoeff_Y₁ k, dif_neg (by omega)]
      have hX_Y₀ : (X * Y₀).coeff k = Y₀.coeff (k - 1) := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
        conv_lhs => rw [hk1, coeff_X_mul]
      rcases eq_or_lt_of_le hk with hk_eq | hlt
      · subst hk_eq
        have hk_pred : P.natDegree - 1 < P.natDegree := by omega
        rw [hX_Y₀, hcoeff_Y₀ (P.natDegree - 1), dif_pos hk_pred, Polynomial.coeff_natDegree,
          hmonic.leadingCoeff, mul_one]
        change (0 : ℤ) - (M.adjugate i_last i₀ - M.adjugate i_last i₀) = 0
        ring
      · have hk_pred : ¬ (k - 1 < P.natDegree) := by omega
        rw [hX_Y₀, hcoeff_Y₀ (k - 1), dif_neg hk_pred,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        ring
    have hlead : Q_diff.leadingCoeff = 0 := by
      rw [← Polynomial.coeff_natDegree]
      exact h_coeff_ge Q_diff.natDegree hdeg_le
    exact hQ_ne (Polynomial.leadingCoeff_eq_zero.mp hlead)
  have hcoeff_last : Q_diff.coeff (P.natDegree - 1) = 0 := by
    rw [hQ_zero, coeff_zero]
  dsimp [Q_diff] at hcoeff_last
  have hk_last : P.natDegree - 1 < P.natDegree := by omega
  have hk_penult : P.natDegree - 2 < P.natDegree := by omega
  have hX_last : (X * Y₀).coeff (P.natDegree - 1) = Y₀.coeff (P.natDegree - 2) := by
    have hk1 : P.natDegree - 1 = (P.natDegree - 2) + 1 := by omega
    conv_lhs => rw [hk1, coeff_X_mul]
  rw [coeff_sub, coeff_sub, coeff_C_mul, hcoeff_Y₁ (P.natDegree - 1), dif_pos hk_last,
    hX_last, hcoeff_Y₀ (P.natDegree - 2), dif_pos hk_penult] at hcoeff_last
  change M.adjugate i_last i₁ -
    (M.adjugate i_penult i₀ - M.adjugate i_last i₀ * P.coeff (P.natDegree - 1)) = 0 at hcoeff_last
  linarith

/-- **Direct Formula for the Leading Dual Coordinate `d * b_{g-1}`**:
In any bilinear root factorization `(d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N`,
the leading dual coordinate `b_{g-1}` satisfies:
`(d : ℤ) * b i_last = M.adjugate i_penult i₀ - M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1))`. -/
theorem dual_last_coord_mul_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (N : ℤ) (x : AdjoinRoot P) (hx : x ≠ 0)
    (b : Fin P.natDegree → ℤ)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    (d : ℤ) * b ⟨P.natDegree - 1, by omega⟩ =
      M.adjugate i_penult i₀ - M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) := by
  intro pb i₀ i_penult i_last M
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have h1 := hdb ⟨P.natDegree - 1, by omega⟩
  change (d : ℤ) * b ⟨P.natDegree - 1, by omega⟩ =
    M.adjugate i_last i₁ - M.adjugate i_last i₀ * N at h1
  have h2 := adjugate_last_col_one_eq hmonic hdeg x hx
  change M.adjugate i_last i₁ =
    M.adjugate i_penult i₀ - M.adjugate i_last i₀ * P.coeff (P.natDegree - 1) at h2
  rw [h1, h2]
  ring

/-- **Scaled Leading Dual Identity in Terms of `x` Alone**:
If `r * (d : ℤ) = |Algebra.norm ℤ x|` and `(d : ℤ) * b i_last = M.adjugate i_penult i₀ - M.adjugate i_last i₀ * (N + P_{g-1})`,
then multiplying by `r` eliminates `d` in favor of `|Algebra.norm ℤ x|`:
`r * M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) =
  r * M.adjugate i_penult i₀ - |Algebra.norm ℤ x| * b i_last`. -/
theorem r_mul_adjugate_last_mul_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (N : ℤ) (r : ℤ) (x : AdjoinRoot P) (hx : x ≠ 0)
    (b : Fin P.natDegree → ℤ)
    (hr_norm : r * (d : ℤ) = |Algebra.norm ℤ x|)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    r * M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) =
      r * M.adjugate i_penult i₀ - |Algebra.norm ℤ x| * b ⟨P.natDegree - 1, by omega⟩ := by
  intro pb i₀ i_penult i_last M
  have hlast := dual_last_coord_mul_eq hmonic hdeg d N x hx b hdb
  change (d : ℤ) * b ⟨P.natDegree - 1, by omega⟩ =
    M.adjugate i_penult i₀ - M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) at hlast
  calc r * M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1))
      = r * M.adjugate i_penult i₀ - r * ((d : ℤ) * b ⟨P.natDegree - 1, by omega⟩) := by
        rw [hlast]; ring
    _ = r * M.adjugate i_penult i₀ - (r * (d : ℤ)) * b ⟨P.natDegree - 1, by omega⟩ := by ring
    _ = r * M.adjugate i_penult i₀ - |Algebra.norm ℤ x| * b ⟨P.natDegree - 1, by omega⟩ := by
        rw [hr_norm]

/-- **Uniqueness of `(d, N)` from `(x, r, b_{g-1})`**:
Once `x : AdjoinRoot P` (with `M.adjugate i_last i₀ ≠ 0`), `r ≥ 1`, and the single leading
dual coordinate `b_{g-1}` are fixed, both the divisor `d` and the integer `N` are uniquely
determined. -/
theorem unique_d_N_of_x_r_b_last {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d₁ d₂ : ℕ) (N₁ N₂ : ℤ) (r : ℤ) (hr : 1 ≤ r)
    (x : AdjoinRoot P) (hx : x ≠ 0)
    (b₁ b₂ : Fin P.natDegree → ℤ)
    (hadj_ne :
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      M.adjugate i_last i₀ ≠ 0)
    (hr_norm₁ : r * (d₁ : ℤ) = |Algebra.norm ℤ x|)
    (hr_norm₂ : r * (d₂ : ℤ) = |Algebra.norm ℤ x|)
    (hdb₁ : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d₁ : ℤ) * b₁ i = M.adjugate i i₁ - M.adjugate i i₀ * N₁)
    (hdb₂ : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d₂ : ℤ) * b₂ i = M.adjugate i i₁ - M.adjugate i i₀ * N₂)
    (hb_last : b₁ ⟨P.natDegree - 1, by omega⟩ = b₂ ⟨P.natDegree - 1, by omega⟩) :
    d₁ = d₂ ∧ N₁ = N₂ := by
  have hd_eq : d₁ = d₂ := by
    have hmul : r * (d₁ : ℤ) = r * (d₂ : ℤ) := hr_norm₁.trans hr_norm₂.symm
    have hr_ne : r ≠ 0 := by omega
    exact Int.ofNat.inj (mul_left_cancel₀ hr_ne hmul)
  refine ⟨hd_eq, ?_⟩
  let pb := AdjoinRoot.powerBasis' hmonic
  let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
  let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
  let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
  let M := Algebra.leftMulMatrix pb.basis x
  have h1 := r_mul_adjugate_last_mul_eq hmonic hdeg d₁ N₁ r x hx b₁ hr_norm₁ hdb₁
  change r * M.adjugate i_last i₀ * (N₁ + P.coeff (P.natDegree - 1)) =
    r * M.adjugate i_penult i₀ - |Algebra.norm ℤ x| * b₁ ⟨P.natDegree - 1, by omega⟩ at h1
  have h2 := r_mul_adjugate_last_mul_eq hmonic hdeg d₂ N₂ r x hx b₂ hr_norm₂ hdb₂
  change r * M.adjugate i_last i₀ * (N₂ + P.coeff (P.natDegree - 1)) =
    r * M.adjugate i_penult i₀ - |Algebra.norm ℤ x| * b₂ ⟨P.natDegree - 1, by omega⟩ at h2
  rw [hb_last] at h1
  have h3 : (r * M.adjugate i_last i₀) * (N₁ + P.coeff (P.natDegree - 1)) =
      (r * M.adjugate i_last i₀) * (N₂ + P.coeff (P.natDegree - 1)) := h1.trans h2.symm
  have hr_ne : r ≠ 0 := by omega
  have hadj_ne' : M.adjugate i_last i₀ ≠ 0 := hadj_ne
  have hprod_ne : r * M.adjugate i_last i₀ ≠ 0 := mul_ne_zero hr_ne hadj_ne'
  have hN_add : N₁ + P.coeff (P.natDegree - 1) = N₂ + P.coeff (P.natDegree - 1) :=
    mul_left_cancel₀ hprod_ne h3
  linarith

/-- **Non-Vanishing of the Leading Dual Coordinate `b_{g-1}` in the Sub-Critical Regime**:
Whenever `M.adjugate i_last i₀ ≠ 0` and `|M.adjugate i_penult i₀| < |N + P.coeff (P.natDegree - 1)|`,
the leading dual coordinate `b_{g-1}` cannot be zero. -/
theorem dual_last_coord_ne_zero_of_adjugate_lt {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (d : ℕ) (N : ℤ)
    (x : AdjoinRoot P) (hx : x ≠ 0) (b : Fin P.natDegree → ℤ)
    (hadj_ne :
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      M.adjugate i_last i₀ ≠ 0)
    (hadj_lt :
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      |M.adjugate i_penult i₀| < |N + P.coeff (P.natDegree - 1)|)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    b ⟨P.natDegree - 1, by omega⟩ ≠ 0 := by
  intro hb_zero
  let pb := AdjoinRoot.powerBasis' hmonic
  let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
  let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
  let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
  let M := Algebra.leftMulMatrix pb.basis x
  have hlast := dual_last_coord_mul_eq hmonic hdeg d N x hx b hdb
  change (d : ℤ) * b ⟨P.natDegree - 1, by omega⟩ =
    M.adjugate i_penult i₀ - M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) at hlast
  rw [hb_zero, mul_zero] at hlast
  have heq : M.adjugate i_penult i₀ = M.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) := by
    linarith
  have habs : |M.adjugate i_penult i₀| = |M.adjugate i_last i₀| * |N + P.coeff (P.natDegree - 1)| := by
    rw [heq, abs_mul]
  have hadj_pos : 1 ≤ |M.adjugate i_last i₀| := Int.one_le_abs hadj_ne
  have hN_nonneg : 0 ≤ |N + P.coeff (P.natDegree - 1)| := abs_nonneg _
  have hge : |N + P.coeff (P.natDegree - 1)| ≤ |M.adjugate i_penult i₀| := by
    calc |N + P.coeff (P.natDegree - 1)|
        = 1 * |N + P.coeff (P.natDegree - 1)| := by ring
      _ ≤ |M.adjugate i_last i₀| * |N + P.coeff (P.natDegree - 1)| :=
          mul_le_mul_of_nonneg_right hadj_pos hN_nonneg
      _ = |M.adjugate i_penult i₀| := habs.symm
  have hlt' : |M.adjugate i_penult i₀| < |N + P.coeff (P.natDegree - 1)| := hadj_lt
  linarith

/-- **Matrix-Vector Form of the Bilinear Root Factorization `x * β = r • (θ - N)`**:
In the power basis `1, θ, ..., θ^{g-1}` of `AdjoinRoot P`, the coordinate vector `b` of `β`
satisfies:
- Row `0`: `(M.mulVec b) 0 = - (r * N)`,
- Row `1`: `(M.mulVec b) 1 = r`,
- Row `k` (`2 ≤ k`): `(M.mulVec b) k = 0`.
In particular, rows `1, ..., g - 1` of `M.mulVec b` are completely independent of `d` and `N`. -/
theorem bilinear_root_factorization_mulVec_eq {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ) (a b : Fin P.natDegree → ℤ)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let M := Algebra.leftMulMatrix pb.basis x
    (M.mulVec b) ⟨0, by change 0 < P.natDegree; omega⟩ = - (r * N) ∧
    (M.mulVec b) ⟨1, by change 1 < P.natDegree; omega⟩ = r ∧
    (∀ k : Fin pb.dim, 2 ≤ (k : ℕ) → (M.mulVec b) k = 0) := by
  intro pb x M
  let β : AdjoinRoot P := ∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)
  have hβ_eq : β = pb.basis.equivFun.symm b := by
    symm
    refine (Module.Basis.equivFun_symm_apply pb.basis b).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hβ_repr : (fun i : Fin pb.dim ↦ pb.basis.repr β i) = b := by
    ext k
    change pb.basis.equivFun β k = b k
    rw [hβ_eq]
    exact congr_fun (LinearEquiv.apply_symm_apply pb.basis.equivFun b) k
  have hmulVec_eq : ∀ k : Fin pb.dim,
      (M.mulVec b) k = pb.basis.equivFun (r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) k := by
    intro k
    have h1 := congr_fun (Algebra.leftMulMatrix_mulVec_repr pb.basis x β) k
    change (M.mulVec (fun i ↦ pb.basis.repr β i)) k = pb.basis.equivFun (x * β) k at h1
    rw [hβ_repr, hmul] at h1
    exact h1
  let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have hroot_eq : AdjoinRoot.root P = pb.basis i₁ := by
    rw [pb.basis_eq_pow]; simp [i₁]; rfl
  have hN_eq : algebraMap ℤ (AdjoinRoot P) N = N • pb.basis i₀ := by
    rw [pb.basis_eq_pow]
    simp [i₀, Algebra.smul_def]
  have hrhs_repr : ∀ k : Fin pb.dim,
      pb.basis.equivFun (r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) k =
        r * ((if i₁ = k then 1 else 0) - N * (if i₀ = k then 1 else 0)) := by
    intro k
    rw [hroot_eq, hN_eq, map_smul, map_sub, map_smul, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, pb.basis.equivFun_self, pb.basis.equivFun_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmulVec_eq i₀, hrhs_repr i₀]
    have h10 : i₁ ≠ i₀ := by
      intro h
      have : (1 : ℕ) = 0 := congr_arg Fin.val h
      omega
    rw [if_neg h10, if_pos rfl]
    ring
  · rw [hmulVec_eq i₁, hrhs_repr i₁]
    have h01 : i₀ ≠ i₁ := by
      intro h
      have : (0 : ℕ) = 1 := congr_arg Fin.val h
      omega
    rw [if_pos rfl, if_neg h01]
    ring
  · intro k hk
    rw [hmulVec_eq k, hrhs_repr k]
    have hk1 : i₁ ≠ k := by
      intro h
      have : 1 = (k : ℕ) := congr_arg Fin.val h
      omega
    have hk0 : i₀ ≠ k := by
      intro h
      have : 0 = (k : ℕ) := congr_arg Fin.val h
      omega
    rw [if_neg hk1, if_neg hk0]
    ring

/-- **Matrix-Vector Form of the Codimension-1 Multiplier `x * δ = r • γ`**:
In the power basis `1, θ, ..., θ^{g-1}` of `AdjoinRoot P`, the coordinate vector `v` of `δ`
satisfies:
- Row `j` (`j < g - 1`): `(M.mulVec v) j = r * u j`,
- Row `g - 1`: `(M.mulVec v) (g - 1) = 0`. -/
theorem codim_one_multiplier_mulVec_eq {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (r : ℤ) (a v : Fin P.natDegree → ℤ)
    (u : Fin (P.natDegree - 1) → ℤ)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ))) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let M := Algebra.leftMulMatrix pb.basis x
    (∀ j : Fin (P.natDegree - 1),
      (M.mulVec v) ⟨(j : ℕ), by change (j : ℕ) < P.natDegree; omega⟩ = r * u j) ∧
    (M.mulVec v) ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩ = 0 := by
  intro pb x M
  let δ : AdjoinRoot P := ∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)
  let γ : AdjoinRoot P := ∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)
  have hδ_eq : δ = pb.basis.equivFun.symm v := by
    symm
    refine (Module.Basis.equivFun_symm_apply pb.basis v).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hδ_repr : (fun i : Fin pb.dim ↦ pb.basis.repr δ i) = v := by
    ext k
    change pb.basis.equivFun δ k = v k
    rw [hδ_eq]
    exact congr_fun (LinearEquiv.apply_symm_apply pb.basis.equivFun v) k
  let u_ext : Fin pb.dim → ℤ := fun k ↦
    if hk : (k : ℕ) < P.natDegree - 1 then u ⟨(k : ℕ), hk⟩ else 0
  have hγ_repr : ∀ k : Fin pb.dim, pb.basis.equivFun γ k = u_ext k := by
    intro k
    have hγ_basis : γ = ∑ j : Fin (P.natDegree - 1),
        u j • pb.basis ⟨(j : ℕ), by change (j : ℕ) < P.natDegree; omega⟩ := by
      dsimp [γ]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    rw [hγ_basis, map_sum, Finset.sum_apply]
    have h_term : ∀ j : Fin (P.natDegree - 1),
        pb.basis.equivFun (u j • pb.basis ⟨(j : ℕ), by change (j : ℕ) < P.natDegree; omega⟩) k =
          if (j : ℕ) = (k : ℕ) then u j else 0 := by
      intro j
      rw [map_smul, Pi.smul_apply, smul_eq_mul, pb.basis.equivFun_self]
      by_cases hjk : (j : ℕ) = (k : ℕ)
      · have hfin : (⟨(j : ℕ), by change (j : ℕ) < P.natDegree; omega⟩ : Fin pb.dim) = k :=
          Fin.ext hjk
        rw [if_pos hfin, if_pos hjk, mul_one]
      · have hfin : (⟨(j : ℕ), by change (j : ℕ) < P.natDegree; omega⟩ : Fin pb.dim) ≠ k :=
          fun h ↦ hjk (congr_arg Fin.val h)
        rw [if_neg hfin, if_neg hjk, mul_zero]
    simp_rw [h_term]
    dsimp [u_ext]
    by_cases hk : (k : ℕ) < P.natDegree - 1
    · rw [dif_pos hk]
      have h_eq : (∑ j : Fin (P.natDegree - 1), if (j : ℕ) = (k : ℕ) then u j else 0) =
          ∑ j : Fin (P.natDegree - 1), if j = ⟨(k : ℕ), hk⟩ then u j else 0 := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        by_cases hjk : (j : ℕ) = (k : ℕ)
        · have hj : j = ⟨(k : ℕ), hk⟩ := Fin.ext hjk
          rw [if_pos hjk, if_pos hj]
        · have hj : j ≠ ⟨(k : ℕ), hk⟩ := fun h ↦ hjk (congr_arg Fin.val h)
          rw [if_neg hjk, if_neg hj]
      rw [h_eq, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    · rw [dif_neg hk]
      refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hjk : (j : ℕ) ≠ (k : ℕ) := by omega
      rw [if_neg hjk]
  have hmulVec_eq : ∀ k : Fin pb.dim, (M.mulVec v) k = r * u_ext k := by
    intro k
    have h1 := congr_fun (Algebra.leftMulMatrix_mulVec_repr pb.basis x δ) k
    change (M.mulVec (fun i ↦ pb.basis.repr δ i)) k = pb.basis.equivFun (x * δ) k at h1
    rw [hδ_repr, hmul, map_smul, Pi.smul_apply, hγ_repr k, smul_eq_mul] at h1
    exact h1
  refine ⟨fun j ↦ ?_, ?_⟩
  · let k_j : Fin pb.dim := ⟨(j : ℕ), by change (j : ℕ) < P.natDegree; omega⟩
    have h1 := hmulVec_eq k_j
    have h2 : u_ext k_j = u j := dif_pos j.isLt
    exact h1.trans (congr_arg (r * ·) h2)
  · let k_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    have h1 := hmulVec_eq k_last
    have hnot : ¬ (P.natDegree - 1 < P.natDegree - 1) := Nat.lt_irrefl _
    have h2 : u_ext k_last = 0 := dif_neg hnot
    rw [h2, mul_zero] at h1
    exact h1

/-- **Complete Adjugate Column-1 Recurrence for All Rows `i`**:
For any `x ≠ 0` in `AdjoinRoot P` (with `P` monic of degree `g ≥ 2`) and every row `i : Fin g`,
the `(i, 1)` entry of `M.adjugate` is given in terms of column `0` of `M.adjugate` by:
`M.adjugate i 1 = (if 1 ≤ i then M.adjugate (i - 1) 0 else 0) - M.adjugate (g - 1) 0 * P.coeff i`. -/
theorem adjugate_col_one_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (x : AdjoinRoot P) (hx : x ≠ 0) (i : Fin P.natDegree) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁ =
      (if hi : 1 ≤ (i : ℕ) then
        M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀
      else 0) - M.adjugate i_last i₀ * P.coeff (i : ℕ) := by
  intro pb i₀ i₁ i_last M
  have hdim : pb.dim = P.natDegree := rfl
  let y₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun k ↦ M.adjugate k i₀)
  let y₁ : AdjoinRoot P := pb.basis.equivFun.symm (fun k ↦ M.adjugate k i₁)
  have hy₀_mul : x * y₀ = (Algebra.norm ℤ x) • (1 : AdjoinRoot P) := by
    rw [Algebra.smul_def, mul_one]
    exact mul_adjugate_powerBasis pb (by change 0 < P.natDegree; omega) x
  have hy₁_mul : x * y₁ = (Algebra.norm ℤ x) • AdjoinRoot.root P := by
    have h1 := mul_adjugate_powerBasis_col pb i₁ x
    have hb1 : pb.basis i₁ = AdjoinRoot.root P := by
      rw [pb.basis_eq_pow]; simp [i₁]; rfl
    rwa [hb1] at h1
  have hy₁_eq : y₁ = AdjoinRoot.root P * y₀ := by
    apply mul_left_cancel₀ hx
    calc x * y₁ = (Algebra.norm ℤ x) • AdjoinRoot.root P := hy₁_mul
      _ = AdjoinRoot.root P * ((Algebra.norm ℤ x) • (1 : AdjoinRoot P)) := by
          rw [mul_smul_comm, mul_one]
      _ = AdjoinRoot.root P * (x * y₀) := by rw [hy₀_mul]
      _ = x * (AdjoinRoot.root P * y₀) := by ring
  let Y₀ : ℤ[X] := ∑ k : Fin P.natDegree, C (M.adjugate k i₀) * X ^ (k : ℕ)
  let Y₁ : ℤ[X] := ∑ k : Fin P.natDegree, C (M.adjugate k i₁) * X ^ (k : ℕ)
  have hy₀_sum : y₀ = ∑ k : Fin P.natDegree, (M.adjugate k i₀) • (AdjoinRoot.root P) ^ (k : ℕ) := by
    refine (Module.Basis.equivFun_symm_apply pb.basis (fun k ↦ M.adjugate k i₀)).trans ?_
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hy₁_sum : y₁ = ∑ k : Fin P.natDegree, (M.adjugate k i₁) • (AdjoinRoot.root P) ^ (k : ℕ) := by
    refine (Module.Basis.equivFun_symm_apply pb.basis (fun k ↦ M.adjugate k i₁)).trans ?_
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hmk_Y₀ : AdjoinRoot.mk P Y₀ = y₀ := by
    dsimp [Y₀]
    rw [hy₀_sum, map_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_Y₁ : AdjoinRoot.mk P Y₁ = y₁ := by
    dsimp [Y₁]
    rw [hy₁_sum, map_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  let Q_diff : ℤ[X] := Y₁ - (X * Y₀ - C (M.adjugate i_last i₀) * P)
  have hmk_Q : AdjoinRoot.mk P Q_diff = 0 := by
    dsimp [Q_diff]
    rw [map_sub, map_sub, map_mul, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_self, mul_zero,
      sub_zero, hmk_Y₁, hmk_Y₀, hy₁_eq, sub_self]
  have hdvd_Q : P ∣ Q_diff := AdjoinRoot.mk_eq_zero.mp hmk_Q
  have hcoeff_Y₀ : ∀ k : ℕ, Y₀.coeff k =
      if hk : k < P.natDegree then M.adjugate ⟨k, hk⟩ i₀ else 0 := by
    intro k
    dsimp [Y₀]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp; rfl
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Y₁ : ∀ k : ℕ, Y₁.coeff k =
      if hk : k < P.natDegree then M.adjugate ⟨k, hk⟩ i₁ else 0 := by
    intro k
    dsimp [Y₁]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp; rfl
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hQ_zero : Q_diff = 0 := by
    by_contra hQ_ne
    have hdeg_le : P.natDegree ≤ Q_diff.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_Q hQ_ne
    have h_coeff_ge : ∀ k : ℕ, P.natDegree ≤ k → Q_diff.coeff k = 0 := by
      intro k hk
      dsimp [Q_diff]
      rw [coeff_sub, coeff_sub, coeff_C_mul, hcoeff_Y₁ k, dif_neg (by omega)]
      have hX_Y₀ : (X * Y₀).coeff k = Y₀.coeff (k - 1) := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
        conv_lhs => rw [hk1, coeff_X_mul]
      rcases eq_or_lt_of_le hk with hk_eq | hlt
      · subst hk_eq
        have hk_pred : P.natDegree - 1 < P.natDegree := by omega
        rw [hX_Y₀, hcoeff_Y₀ (P.natDegree - 1), dif_pos hk_pred, Polynomial.coeff_natDegree,
          hmonic.leadingCoeff, mul_one]
        change (0 : ℤ) - (M.adjugate i_last i₀ - M.adjugate i_last i₀) = 0
        ring
      · have hk_pred : ¬ (k - 1 < P.natDegree) := by omega
        rw [hX_Y₀, hcoeff_Y₀ (k - 1), dif_neg hk_pred,
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        ring
    have hlead : Q_diff.leadingCoeff = 0 := by
      rw [← Polynomial.coeff_natDegree]
      exact h_coeff_ge Q_diff.natDegree hdeg_le
    exact hQ_ne (Polynomial.leadingCoeff_eq_zero.mp hlead)
  have hcoeff_i : Q_diff.coeff (i : ℕ) = 0 := by
    rw [hQ_zero, coeff_zero]
  dsimp [Q_diff] at hcoeff_i
  rw [coeff_sub, coeff_sub, coeff_C_mul, hcoeff_Y₁ (i : ℕ), dif_pos i.isLt] at hcoeff_i
  by_cases hi : 1 ≤ (i : ℕ)
  · rw [dif_pos hi]
    have hX_i : (X * Y₀).coeff (i : ℕ) = Y₀.coeff ((i : ℕ) - 1) := by
      have hi1 : (i : ℕ) = ((i : ℕ) - 1) + 1 := (Nat.sub_add_cancel hi).symm
      conv_lhs => rw [hi1, coeff_X_mul]
    have hi_pred : (i : ℕ) - 1 < P.natDegree := by omega
    rw [hX_i, hcoeff_Y₀ ((i : ℕ) - 1), dif_pos hi_pred] at hcoeff_i
    change M.adjugate ⟨(i : ℕ), _⟩ i₁ -
      (M.adjugate ⟨(i : ℕ) - 1, _⟩ i₀ - M.adjugate i_last i₀ * P.coeff (i : ℕ)) = 0 at hcoeff_i
    linarith
  · rw [dif_neg hi]
    have hi0 : (i : ℕ) = 0 := by omega
    have hX_0 : (X * Y₀).coeff (i : ℕ) = 0 := by
      rw [hi0, coeff_X_mul_zero]
    rw [hX_0] at hcoeff_i
    change M.adjugate ⟨(i : ℕ), _⟩ i₁ -
      (0 - M.adjugate i_last i₀ * P.coeff (i : ℕ)) = 0 at hcoeff_i
    linarith

/-- **Complete Dual Coordinate Recurrence for All Rows `i`**:
In any bilinear root factorization `(d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N`,
every coordinate `b i` satisfies:
`(d : ℤ) * b i = (if 1 ≤ i then M.adjugate (i - 1) 0 else 0) - M.adjugate (g - 1) 0 * P.coeff i - M.adjugate i 0 * N`. -/
theorem dual_coord_mul_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (N : ℤ) (x : AdjoinRoot P) (hx : x ≠ 0)
    (b : Fin P.natDegree → ℤ)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N)
    (i : Fin P.natDegree) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    (d : ℤ) * b i =
      (if hi : 1 ≤ (i : ℕ) then
        M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀
      else 0) - M.adjugate i_last i₀ * P.coeff (i : ℕ) -
      M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀ * N := by
  intro pb i₀ i_last M
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have h1 := hdb i
  change (d : ℤ) * b i =
    M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁ -
    M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀ * N at h1
  have h2 := adjugate_col_one_eq hmonic hdeg x hx i
  change M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁ =
    (if hi : 1 ≤ (i : ℕ) then
      M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀
    else 0) - M.adjugate i_last i₀ * P.coeff (i : ℕ) at h2
  rw [h1, h2]

/-- **Dual Adjugate Formula for the Primal Coordinates `a i`**:
In any bilinear root factorization `x * β = r • (θ - N)` with `β ≠ 0`, multiplying by the adjugate
of `β` yields for every coordinate `i : Fin P.natDegree`:
`(Algebra.norm ℤ β) * a i = r * (M_β.adjugate i 1 - M_β.adjugate i 0 * N)`. -/
theorem norm_beta_mul_primal_coord_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ) (a b : Fin P.natDegree → ℤ)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N))
    (i : Fin P.natDegree) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let M_β := Algebra.leftMulMatrix pb.basis β
    (Algebra.norm ℤ β) * a i = r * (M_β.adjugate i i₁ - M_β.adjugate i i₀ * N) := by
  intro pb β i₀ i₁ M_β
  let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
  let z₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun k ↦ M_β.adjugate k i₀)
  let z₁ : AdjoinRoot P := pb.basis.equivFun.symm (fun k ↦ M_β.adjugate k i₁)
  have hz₀_mul : β * z₀ = (Algebra.norm ℤ β) • pb.basis i₀ :=
    mul_adjugate_powerBasis_col pb i₀ β
  have hz₁_mul : β * z₁ = (Algebra.norm ℤ β) • pb.basis i₁ :=
    mul_adjugate_powerBasis_col pb i₁ β
  have hb₀ : pb.basis i₀ = 1 := by
    rw [pb.basis_eq_pow]; simp [i₀]
  have hb₁ : pb.basis i₁ = AdjoinRoot.root P := by
    rw [pb.basis_eq_pow]; simp [i₁]; rfl
  have hN_one : N • (1 : AdjoinRoot P) = algebraMap ℤ (AdjoinRoot P) N := by
    rw [Algebra.smul_def, mul_one]
  have h_eq : (Algebra.norm ℤ β) • x = r • (z₁ - N • z₀) := by
    apply mul_left_cancel₀ hβ
    calc β * ((Algebra.norm ℤ β) • x)
        = (Algebra.norm ℤ β) • (x * β) := by rw [mul_smul_comm, mul_comm]
      _ = (Algebra.norm ℤ β) • (r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) := by
          rw [hmul]
      _ = r • ((Algebra.norm ℤ β) • AdjoinRoot.root P -
            N • ((Algebra.norm ℤ β) • (1 : AdjoinRoot P))) := by
          rw [← hN_one, smul_comm (Algebra.norm ℤ β) r _, smul_sub,
            smul_comm (Algebra.norm ℤ β) N (1 : AdjoinRoot P)]
      _ = r • (β * z₁ - N • (β * z₀)) := by
          rw [← hb₁, ← hz₁_mul, ← hb₀, ← hz₀_mul]
      _ = β * (r • (z₁ - N • z₀)) := by
          rw [← mul_smul_comm, ← mul_sub, ← mul_smul_comm]
  have hx_eq : x = pb.basis.equivFun.symm a := by
    symm
    refine (Module.Basis.equivFun_symm_apply pb.basis a).trans ?_
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  let i_pb : Fin pb.dim := ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩
  have hi := congr_fun (congr_arg pb.basis.equivFun h_eq) i_pb
  rw [map_smul, map_smul, map_sub, map_smul, Pi.smul_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hi
  have ha_i : pb.basis.equivFun x i_pb = a i := by
    rw [hx_eq]
    exact congr_fun (LinearEquiv.apply_symm_apply pb.basis.equivFun a) i
  have hz₁_i : pb.basis.equivFun z₁ i_pb = M_β.adjugate i i₁ :=
    congr_fun (LinearEquiv.apply_symm_apply pb.basis.equivFun (fun k ↦ M_β.adjugate k i₁)) i_pb
  have hz₀_i : pb.basis.equivFun z₀ i_pb = M_β.adjugate i i₀ :=
    congr_fun (LinearEquiv.apply_symm_apply pb.basis.equivFun (fun k ↦ M_β.adjugate k i₀)) i_pb
  rw [ha_i, hz₁_i, hz₀_i] at hi
  linarith

/-- **Dual Polynomial Evaluation Identity**:
In any bilinear root factorization `x * β = r • (θ - N)` with `β ≠ 0`, the primal polynomial
evaluation `∑ i, a i * N ^ i` satisfies:
`(Algebra.norm ℤ β) * (∑ i, a i * N ^ i) = - r * M_β.adjugate (g - 1) 0 * P.eval N`. -/
theorem norm_beta_mul_primal_poly_eval_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ) (a b : Fin P.natDegree → ℤ)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M_β := Algebra.leftMulMatrix pb.basis β
    (Algebra.norm ℤ β) * (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) =
      - r * M_β.adjugate i_last i₀ * P.eval N := by
  intro pb β i₀ i_last M_β
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have hcoord : ∀ i : Fin P.natDegree,
      (Algebra.norm ℤ β) * a i = r * (M_β.adjugate i i₁ - M_β.adjugate i i₀ * N) :=
    fun i ↦ norm_beta_mul_primal_coord_eq hmonic hdeg N r a b hβ hmul i
  have hadj_eval := adjugate_col_one_eval_sub_mul_eval hmonic hdeg β hβ N
  change (∑ i : Fin P.natDegree, (M_β.adjugate i i₁ - M_β.adjugate i i₀ * N) * N ^ (i : ℕ)) =
    - M_β.adjugate i_last i₀ * P.eval N at hadj_eval
  calc (Algebra.norm ℤ β) * (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ))
      = ∑ i : Fin P.natDegree, ((Algebra.norm ℤ β) * a i) * N ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ ↦ by ring)
    _ = ∑ i : Fin P.natDegree, r * ((M_β.adjugate i i₁ - M_β.adjugate i i₀ * N) * N ^ (i : ℕ)) := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [hcoord i]; ring
    _ = r * (∑ i : Fin P.natDegree, (M_β.adjugate i i₁ - M_β.adjugate i i₀ * N) * N ^ (i : ℕ)) := by
        rw [← Finset.mul_sum]
    _ = r * (- M_β.adjugate i_last i₀ * P.eval N) := by rw [hadj_eval]
    _ = - r * M_β.adjugate i_last i₀ * P.eval N := by ring

/-- **Direct Formula for the Leading Primal Coordinate `(Algebra.norm ℤ β) * a_{g-1}`**:
In any bilinear root factorization `x * β = r • (θ - N)` with `β ≠ 0`, the leading primal
coordinate `a_{g-1}` satisfies:
`(Algebra.norm ℤ β) * a i_last =
  r * M_β.adjugate i_penult i₀ - r * M_β.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1))`. -/
theorem norm_beta_mul_primal_last_coord_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ) (a b : Fin P.natDegree → ℤ)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M_β := Algebra.leftMulMatrix pb.basis β
    (Algebra.norm ℤ β) * a ⟨P.natDegree - 1, by omega⟩ =
      r * M_β.adjugate i_penult i₀ -
        r * M_β.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) := by
  intro pb β i₀ i_penult i_last M_β
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have h1 := norm_beta_mul_primal_coord_eq hmonic hdeg N r a b hβ hmul ⟨P.natDegree - 1, by omega⟩
  change (Algebra.norm ℤ β) * a ⟨P.natDegree - 1, by omega⟩ =
    r * (M_β.adjugate i_last i₁ - M_β.adjugate i_last i₀ * N) at h1
  have h2 := adjugate_last_col_one_eq hmonic hdeg β hβ
  change M_β.adjugate i_last i₁ =
    M_β.adjugate i_penult i₀ - M_β.adjugate i_last i₀ * P.coeff (P.natDegree - 1) at h2
  rw [h1, h2]
  ring

/-- **Dual Uniqueness of `(d, N, a)` from `(b, r, a_{g-1})`**:
Once the dual coordinate vector `b` (with `β ≠ 0` and `M_β.adjugate i_last i₀ ≠ 0`), the
cofactor `r ≠ 0`, and the single leading primal coordinate `a_{g-1}` are fixed, the integer `N`,
the full primal vector `a`, and the divisor `d` are all uniquely determined. -/
theorem unique_d_N_a_of_b_r_a_last {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d₁ d₂ : ℕ) (N₁ N₂ r : ℤ) (hr : r ≠ 0)
    (a₁ a₂ b : Fin P.natDegree → ℤ)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hadj_ne :
      let pb := AdjoinRoot.powerBasis' hmonic
      let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
      let M_β := Algebra.leftMulMatrix pb.basis β
      M_β.adjugate i_last i₀ ≠ 0)
    (hmul₁ : (∑ i : Fin P.natDegree, a₁ i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N₁))
    (hmul₂ : (∑ i : Fin P.natDegree, a₂ i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N₂))
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a₁ i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a₂ i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₂ : ℤ) * r)
    (ha_last : a₁ ⟨P.natDegree - 1, by omega⟩ = a₂ ⟨P.natDegree - 1, by omega⟩) :
    N₁ = N₂ ∧ a₁ = a₂ ∧ d₁ = d₂ := by
  let pb := AdjoinRoot.powerBasis' hmonic
  let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
  let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
  let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
  let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
  let M_β := Algebra.leftMulMatrix pb.basis β
  have h1 := norm_beta_mul_primal_last_coord_eq hmonic hdeg N₁ r a₁ b hβ hmul₁
  change (Algebra.norm ℤ β) * a₁ ⟨P.natDegree - 1, by omega⟩ =
    r * M_β.adjugate i_penult i₀ -
      r * M_β.adjugate i_last i₀ * (N₁ + P.coeff (P.natDegree - 1)) at h1
  have h2 := norm_beta_mul_primal_last_coord_eq hmonic hdeg N₂ r a₂ b hβ hmul₂
  change (Algebra.norm ℤ β) * a₂ ⟨P.natDegree - 1, by omega⟩ =
    r * M_β.adjugate i_penult i₀ -
      r * M_β.adjugate i_last i₀ * (N₂ + P.coeff (P.natDegree - 1)) at h2
  rw [ha_last] at h1
  have h3 : (r * M_β.adjugate i_last i₀) * (N₁ + P.coeff (P.natDegree - 1)) =
      (r * M_β.adjugate i_last i₀) * (N₂ + P.coeff (P.natDegree - 1)) := by
    linarith
  have hadj_ne' : M_β.adjugate i_last i₀ ≠ 0 := hadj_ne
  have hprod_ne : r * M_β.adjugate i_last i₀ ≠ 0 := mul_ne_zero hr hadj_ne'
  have hN_add : N₁ + P.coeff (P.natDegree - 1) = N₂ + P.coeff (P.natDegree - 1) :=
    mul_left_cancel₀ hprod_ne h3
  have hN_eq : N₁ = N₂ := by linarith
  subst hN_eq
  have hx_eq : (∑ i : Fin P.natDegree, a₁ i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      (∑ i : Fin P.natDegree, a₂ i • (AdjoinRoot.root P) ^ (i : ℕ)) :=
    mul_right_cancel₀ hβ (hmul₁.trans hmul₂.symm)
  have ha_eq : a₁ = a₂ := by
    have hsymm₁ : pb.basis.equivFun.symm a₁ = ∑ i : Fin P.natDegree, a₁ i • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine (Module.Basis.equivFun_symm_apply pb.basis a₁).trans ?_
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    have hsymm₂ : pb.basis.equivFun.symm a₂ = ∑ i : Fin P.natDegree, a₂ i • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine (Module.Basis.equivFun_symm_apply pb.basis a₂).trans ?_
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    exact pb.basis.equivFun.symm.injective (hsymm₁.trans (hx_eq.trans hsymm₂.symm))
  subst ha_eq
  have hd_eq : d₁ = d₂ := by
    have hmul_d : (d₁ : ℤ) * r = (d₂ : ℤ) * r := hnorm₁.symm.trans hnorm₂
    exact Int.ofNat.inj (mul_right_cancel₀ hr hmul_d)
  exact ⟨rfl, rfl, hd_eq⟩

/-- **Non-Vanishing of Primal Evaluation and Leading Dual Adjugate Entry**:
Whenever `1 ≤ N`, `a ≠ 0` has `|a i| < N` for all `i`, and `β ≠ 0` satisfies
`x * β = r • (θ - N)`, the primal evaluation `∑ i, a i * N ^ i`, the leading adjugate entry
`M_β.adjugate (g - 1) 0` of `β`, and `P.eval N` are all nonzero. -/
theorem primal_poly_eval_ne_zero_and_dual_adjugate_ne_zero {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ)
    (ha_ne : ∃ i, a i ≠ 0) (ha_lt : ∀ i, |a i| < N)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M_β := Algebra.leftMulMatrix pb.basis β
    (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) ≠ 0 ∧
      M_β.adjugate i_last i₀ ≠ 0 ∧ P.eval N ≠ 0 := by
  intro pb β i₀ i_last M_β
  have ha_eval_ne : (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) ≠ 0 := by
    intro hzero
    rcases ha_ne with ⟨i, hi⟩
    exact hi (base_n_sum_eq_zero_of_abs_lt P.natDegree N a ha_lt hzero i)
  have hnorm_β_ne : Algebra.norm ℤ β ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis pb.basis).mpr hβ
  have heval_eq := norm_beta_mul_primal_poly_eval_eq hmonic hdeg N r a b hβ hmul
  change (Algebra.norm ℤ β) * (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) =
    - r * M_β.adjugate i_last i₀ * P.eval N at heval_eq
  have hlhs_ne : (Algebra.norm ℤ β) * (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) ≠ 0 :=
    mul_ne_zero hnorm_β_ne ha_eval_ne
  refine ⟨ha_eval_ne, ?_, ?_⟩
  · intro hadj_zero
    rw [hadj_zero, mul_zero, zero_mul] at heval_eq
    exact hlhs_ne heval_eq
  · intro hP_zero
    rw [hP_zero, mul_zero] at heval_eq
    exact hlhs_ne heval_eq

/-- **Non-Vanishing of the Leading Primal Coordinate `a_{g-1}` in the Dual Sub-Critical Regime**:
Whenever `β ≠ 0`, `r ≠ 0`, `M_β.adjugate i_last i₀ ≠ 0`, and
`|M_β.adjugate i_penult i₀| < |N + P.coeff (P.natDegree - 1)|`, the leading primal coordinate
`a_{g-1}` cannot be zero. -/
theorem primal_last_coord_ne_zero_of_dual_adjugate_lt {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (N r : ℤ) (hr : r ≠ 0)
    (a b : Fin P.natDegree → ℤ)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hadj_ne :
      let pb := AdjoinRoot.powerBasis' hmonic
      let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
      let M_β := Algebra.leftMulMatrix pb.basis β
      M_β.adjugate i_last i₀ ≠ 0)
    (hadj_lt :
      let pb := AdjoinRoot.powerBasis' hmonic
      let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
      let M_β := Algebra.leftMulMatrix pb.basis β
      |M_β.adjugate i_penult i₀| < |N + P.coeff (P.natDegree - 1)|)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) :
    a ⟨P.natDegree - 1, by omega⟩ ≠ 0 := by
  intro ha_zero
  let pb := AdjoinRoot.powerBasis' hmonic
  let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
  let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
  let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
  let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
  let M_β := Algebra.leftMulMatrix pb.basis β
  have hlast := norm_beta_mul_primal_last_coord_eq hmonic hdeg N r a b hβ hmul
  change (Algebra.norm ℤ β) * a ⟨P.natDegree - 1, by omega⟩ =
    r * M_β.adjugate i_penult i₀ -
      r * M_β.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) at hlast
  rw [ha_zero, mul_zero] at hlast
  have h_mul_r : r * M_β.adjugate i_penult i₀ =
      r * (M_β.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1))) := by
    linarith
  have heq : M_β.adjugate i_penult i₀ =
      M_β.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) :=
    mul_left_cancel₀ hr h_mul_r
  have habs : |M_β.adjugate i_penult i₀| =
      |M_β.adjugate i_last i₀| * |N + P.coeff (P.natDegree - 1)| := by
    rw [heq, abs_mul]
  have hadj_pos : 1 ≤ |M_β.adjugate i_last i₀| := Int.one_le_abs hadj_ne
  have hN_nonneg : 0 ≤ |N + P.coeff (P.natDegree - 1)| := abs_nonneg _
  have hge : |N + P.coeff (P.natDegree - 1)| ≤ |M_β.adjugate i_penult i₀| := by
    calc |N + P.coeff (P.natDegree - 1)|
        = 1 * |N + P.coeff (P.natDegree - 1)| := by ring
      _ ≤ |M_β.adjugate i_last i₀| * |N + P.coeff (P.natDegree - 1)| :=
          mul_le_mul_of_nonneg_right hadj_pos hN_nonneg
      _ = |M_β.adjugate i_penult i₀| := habs.symm
  have hlt' : |M_β.adjugate i_penult i₀| < |N + P.coeff (P.natDegree - 1)| := hadj_lt
  linarith

/-- **`N`-Free Primal-Dual Cross-Elimination Identity**:
In any bilinear root factorization `x * β = r • (θ - N)` with `x ≠ 0` and `β ≠ 0`, eliminating
`N + P_{g-1}` between the primal and dual leading-coordinate equations yields the `N`-free and
`d`-free syzygy:
`M_β.adjugate i_last i₀ * (Algebra.norm ℤ x) * b i_last -
  M_x.adjugate i_last i₀ * (Algebra.norm ℤ β) * a i_last =
  r * (M_x.adjugate i_penult i₀ * M_β.adjugate i_last i₀ -
    M_x.adjugate i_last i₀ * M_β.adjugate i_penult i₀)`. -/
theorem primal_dual_last_coord_cross_eq {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ)
    (hx : (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M_x := Algebra.leftMulMatrix pb.basis x
    let M_β := Algebra.leftMulMatrix pb.basis β
    M_β.adjugate i_last i₀ * (Algebra.norm ℤ x) * b ⟨P.natDegree - 1, by omega⟩ -
      M_x.adjugate i_last i₀ * (Algebra.norm ℤ β) * a ⟨P.natDegree - 1, by omega⟩ =
      r * (M_x.adjugate i_penult i₀ * M_β.adjugate i_last i₀ -
        M_x.adjugate i_last i₀ * M_β.adjugate i_penult i₀) := by
  intro pb x β i₀ i_penult i_last M_x M_β
  have hmul_comm : (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
    rw [mul_comm, hmul]
  have h1 := norm_beta_mul_primal_last_coord_eq hmonic hdeg N r a b hβ hmul
  change (Algebra.norm ℤ β) * a ⟨P.natDegree - 1, by omega⟩ =
    r * M_β.adjugate i_penult i₀ -
      r * M_β.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) at h1
  have h2 := norm_beta_mul_primal_last_coord_eq hmonic hdeg N r b a hx hmul_comm
  change (Algebra.norm ℤ x) * b ⟨P.natDegree - 1, by omega⟩ =
    r * M_x.adjugate i_penult i₀ -
      r * M_x.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) at h2
  linear_combination M_β.adjugate i_last i₀ * h2 - M_x.adjugate i_last i₀ * h1

/-- **`N`-Free Adjugate Minor Identity for Dual Coordinates `b i, b j`**:
Eliminating `N` between rows `i` and `j` of `(d : ℤ) * b k = M.adjugate k 1 - M.adjugate k 0 * N`
yields for all `i, j : Fin P.natDegree`:
`(d : ℤ) * (M.adjugate j 0 * b i - M.adjugate i 0 * b j) =
  M.adjugate i 1 * M.adjugate j 0 - M.adjugate i 0 * M.adjugate j 1`. -/
theorem dual_coord_cross_minor_eq {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (N : ℤ) (x : AdjoinRoot P)
    (b : Fin P.natDegree → ℤ)
    (hdb : ∀ k : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b k = M.adjugate k i₁ - M.adjugate k i₀ * N)
    (i j : Fin P.natDegree) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    (d : ℤ) * (M.adjugate j i₀ * b i - M.adjugate i i₀ * b j) =
      M.adjugate i i₁ * M.adjugate j i₀ - M.adjugate i i₀ * M.adjugate j i₁ := by
  intro pb i₀ i₁ M
  have hi := hdb i
  change (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N at hi
  have hj := hdb j
  change (d : ℤ) * b j = M.adjugate j i₁ - M.adjugate j i₀ * N at hj
  linear_combination M.adjugate j i₀ * hi - M.adjugate i i₀ * hj

/-- **`N`-Free Adjugate Minor Identity for Primal Coordinates `a i, a j`**:
In any bilinear root factorization `x * β = r • (θ - N)` with `β ≠ 0`, eliminating `N` between
rows `i` and `j` of `(Algebra.norm ℤ β) * a k = r * (M_β.adjugate k 1 - M_β.adjugate k 0 * N)`
yields for all `i, j : Fin P.natDegree`:
`(Algebra.norm ℤ β) * (M_β.adjugate j 0 * a i - M_β.adjugate i 0 * a j) =
  r * (M_β.adjugate i 1 * M_β.adjugate j 0 - M_β.adjugate i 0 * M_β.adjugate j 1)`. -/
theorem primal_coord_cross_minor_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ) (a b : Fin P.natDegree → ℤ)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N))
    (i j : Fin P.natDegree) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let M_β := Algebra.leftMulMatrix pb.basis β
    (Algebra.norm ℤ β) * (M_β.adjugate j i₀ * a i - M_β.adjugate i i₀ * a j) =
      r * (M_β.adjugate i i₁ * M_β.adjugate j i₀ - M_β.adjugate i i₀ * M_β.adjugate j i₁) := by
  intro pb β i₀ i₁ M_β
  have hi := norm_beta_mul_primal_coord_eq hmonic hdeg N r a b hβ hmul i
  change (Algebra.norm ℤ β) * a i = r * (M_β.adjugate i i₁ - M_β.adjugate i i₀ * N) at hi
  have hj := norm_beta_mul_primal_coord_eq hmonic hdeg N r a b hβ hmul j
  change (Algebra.norm ℤ β) * a j = r * (M_β.adjugate j i₁ - M_β.adjugate j i₀ * N) at hj
  linear_combination M_β.adjugate j i₀ * hi - M_β.adjugate i i₀ * hj

/-- **Polynomial Quotient Identity for `A(X) * B(X) - r * (X - N) = P(X) * Q_{AB}(X)`**:
Lifting the bilinear root factorization `x * β = r • (θ - N)` from `AdjoinRoot P` to `ℤ[X]`
produces a quotient polynomial `Q_{AB} : ℤ[X]` such that:
1. `A * B - C r * (X - C N) = P * Q_{AB}` in `ℤ[X]`,
2. `(∑ i, a i * N ^ i) * (∑ i, b i * N ^ i) = P.eval N * Q_{AB}.eval N`,
3. `Q_{AB}.eval N = - ((∑ i, a i * N ^ i) / d) * M_x.adjugate (g - 1) 0`. -/
theorem exists_poly_quotient_bilinear_root_factorization {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (d : ℕ) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ)
    (hx : (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hPN_ne : P.eval N ≠ 0)
    (hPN_dvd : (d : ℤ) ∣ P.eval N)
    (ha_dvd : (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ))
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N))
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M_x := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M_x.adjugate i i₁ - M_x.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M_x := Algebra.leftMulMatrix pb.basis x
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    ∃ Q_AB : ℤ[X],
      A * B - C r * (X - C N) = P * Q_AB ∧
      (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) * (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
        P.eval N * Q_AB.eval N ∧
      Q_AB.eval N = - ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) / (d : ℤ)) *
        M_x.adjugate i_last i₀ := by
  intro pb x i₀ i_last M_x A B
  let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
  have hmk_A : AdjoinRoot.mk P A = x := by
    dsimp [A, x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_B : AdjoinRoot.mk P B = β := by
    dsimp [B, β]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_diff : AdjoinRoot.mk P (A * B - C r * (X - C N)) = 0 := by
    rw [map_sub, map_mul, map_mul, map_sub, hmk_A, hmk_B, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C]
    have hr_smul : AdjoinRoot.of P r * (AdjoinRoot.root P - AdjoinRoot.of P N) =
        r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
      rw [Algebra.smul_def]; rfl
    rw [hr_smul, hmul, sub_self]
  rcases AdjoinRoot.mk_eq_zero.mp hmk_diff with ⟨Q_AB, hQ_AB⟩
  have heval_A : A.eval N = ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) := by
    dsimp [A]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [eval_mul, eval_C, eval_pow, eval_X]
  have heval_B : B.eval N = ∑ i : Fin P.natDegree, b i * N ^ (i : ℕ) := by
    dsimp [B]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [eval_mul, eval_C, eval_pow, eval_X]
  have heval_prod :
      (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) * (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
        P.eval N * Q_AB.eval N := by
    have h1 := congr_arg (Polynomial.eval N) hQ_AB
    rw [eval_sub, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      sub_zero, eval_mul, heval_A, heval_B] at h1
    exact h1
  have hd : 1 ≤ d := by
    by_contra! hd0
    interval_cases d
    simp only [Nat.cast_zero, zero_dvd_iff] at hPN_dvd
    exact hPN_ne hPN_dvd
  have hdual_eval := dual_poly_eval_eq_neg_adjugate_mul_div hmonic hdeg d hd N hPN_dvd x hx b hdb
  change (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
    - M_x.adjugate i_last i₀ * (P.eval N / (d : ℤ)) at hdual_eval
  have ha_mul_div : (d : ℤ) * ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) / (d : ℤ)) =
      ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) :=
    Int.mul_ediv_cancel' ha_dvd
  have hP_mul_div : (d : ℤ) * (P.eval N / (d : ℤ)) = P.eval N :=
    Int.mul_ediv_cancel' hPN_dvd
  have hQ_eval : Q_AB.eval N =
      - ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) / (d : ℤ)) * M_x.adjugate i_last i₀ := by
    apply mul_left_cancel₀ hPN_ne
    calc P.eval N * Q_AB.eval N
        = (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) * (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) :=
          heval_prod.symm
      _ = ((d : ℤ) * ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) / (d : ℤ))) *
            (- M_x.adjugate i_last i₀ * (P.eval N / (d : ℤ))) := by
          rw [ha_mul_div, hdual_eval]
      _ = ((d : ℤ) * (P.eval N / (d : ℤ))) *
            (- ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) / (d : ℤ)) * M_x.adjugate i_last i₀) := by
          ring
      _ = P.eval N *
            (- ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) / (d : ℤ)) * M_x.adjugate i_last i₀) := by
          rw [hP_mul_div]
  exact ⟨Q_AB, hQ_AB, heval_prod, hQ_eval⟩

/-- **Universal Horner Quotient Syzygy `δ - H_u(θ) * β = (U(N) / d) • y₀`**:
For any degree `g ≥ 2`, dividing `U(X) = ∑ j : Fin (g - 1), u j X^j` by `X - N` in `ℤ[X]`
produces a Horner quotient polynomial `H_u : ℤ[X]` such that in `AdjoinRoot P`:
`δ - (AdjoinRoot.mk P H_u) * β = ((∑ j, u j * N ^ j) / d) • y₀`,
where `y₀ = ∑ i, M_x.adjugate i 0 • θ^i` is the adjugate element of `x`. -/
theorem exists_horner_syzygy_eq_div_smul_adjugate {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (d : ℕ) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (hx : (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hu_dvd : (d : ℤ) ∣ ∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ))
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hmul_β : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N))
    (hmul_δ : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ))) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let δ : AdjoinRoot P := ∑ k : Fin P.natDegree, v k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let M_x := Algebra.leftMulMatrix pb.basis x
    let y₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M_x.adjugate i i₀)
    let U : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    ∃ H_u : ℤ[X],
      U - C (U.eval N) = (X - C N) * H_u ∧
      δ - (AdjoinRoot.mk P H_u) * β =
        ((∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) / (d : ℤ)) • y₀ := by
  intro pb x β δ i₀ M_x y₀ U
  let γ : AdjoinRoot P := ∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)
  have h_root : (U - C (U.eval N)).IsRoot N := by
    simp [IsRoot]
  rcases Polynomial.dvd_iff_isRoot.mpr h_root with ⟨H_u, hH_u⟩
  have heval_U : U.eval N = ∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ) := by
    dsimp [U]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [eval_mul, eval_C, eval_pow, eval_X]
  have hmk_U : AdjoinRoot.mk P U = γ := by
    dsimp [U, γ]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hγ_decomp : γ = (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) * (AdjoinRoot.mk P H_u) +
      algebraMap ℤ (AdjoinRoot P) (∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) := by
    have h1 := congr_arg (AdjoinRoot.mk P) hH_u
    rw [map_sub, map_mul, map_sub, hmk_U, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      heval_U] at h1
    change γ - algebraMap ℤ (AdjoinRoot P) (∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) =
      (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) * AdjoinRoot.mk P H_u at h1
    exact sub_eq_iff_eq_add.mp h1
  have hy₀_mul : x * y₀ = algebraMap ℤ (AdjoinRoot P) ((d : ℤ) * r) := by
    rw [← hnorm_x]
    exact mul_adjugate_powerBasis pb (by change 0 < P.natDegree; omega) x
  have hu_mul_div : (d : ℤ) * ((∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) / (d : ℤ)) =
      ∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ) :=
    Int.mul_ediv_cancel' hu_dvd
  let m_u : ℤ := (∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) / (d : ℤ)
  have hx_syz : x * (δ - (AdjoinRoot.mk P H_u) * β) = x * (m_u • y₀) := by
    calc x * (δ - (AdjoinRoot.mk P H_u) * β)
        = x * δ - (AdjoinRoot.mk P H_u) * (x * β) := by ring
      _ = r • γ - (AdjoinRoot.mk P H_u) * (r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) := by
          rw [hmul_δ, hmul_β]
      _ = r • (γ - (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) * (AdjoinRoot.mk P H_u)) := by
          rw [mul_smul_comm, ← smul_sub, mul_comm (AdjoinRoot.mk P H_u)]
      _ = r • algebraMap ℤ (AdjoinRoot P) ((d : ℤ) * m_u) := by
          rw [hγ_decomp, add_sub_cancel_left, hu_mul_div]
      _ = m_u • algebraMap ℤ (AdjoinRoot P) ((d : ℤ) * r) := by
          rw [Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul]
          congr 1; ring
      _ = m_u • (x * y₀) := by rw [hy₀_mul]
      _ = x * (m_u • y₀) := by rw [mul_smul_comm]
  exact ⟨H_u, hH_u, mul_left_cancel₀ hx hx_syz⟩

/-- **Universal Linear Multiplier Coordinate Syzygy `v i - u₁ * b i = ((u₀ + u₁ * N) / d) * M.adjugate i 0`**:
For any degree `g ≥ 2` and any linear congruence `d ∣ (u₀ + u₁ * N)`, the linear multiplier
coordinates `v i = (u₀ * M.adjugate i 0 + u₁ * M.adjugate i 1) / d` and dual coordinates
`b i = (M.adjugate i 1 - M.adjugate i 0 * N) / d` satisfy for every `i : Fin P.natDegree`:
`v i - u₁ * b i = ((u₀ + u₁ * N) / d) * M.adjugate i 0`. -/
theorem linear_multiplier_coord_sub_mul_dual_eq {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N u₀ u₁ : ℤ)
    (x : AdjoinRoot P) (b v : Fin P.natDegree → ℤ)
    (hu_dvd : (d : ℤ) ∣ (u₀ + u₁ * N))
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N)
    (hdv : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * v i = u₀ * M.adjugate i i₀ + u₁ * M.adjugate i i₁)
    (i : Fin P.natDegree) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    v i - u₁ * b i = ((u₀ + u₁ * N) / (d : ℤ)) * M.adjugate i i₀ := by
  intro pb i₀ M
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have hbi := hdb i
  change (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N at hbi
  have hvi := hdv i
  change (d : ℤ) * v i = u₀ * M.adjugate i i₀ + u₁ * M.adjugate i i₁ at hvi
  have hu_mul : (d : ℤ) * ((u₀ + u₁ * N) / (d : ℤ)) = u₀ + u₁ * N :=
    Int.mul_ediv_cancel' hu_dvd
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hd_ne
  calc (d : ℤ) * (v i - u₁ * b i)
      = (d : ℤ) * v i - u₁ * ((d : ℤ) * b i) := by ring
    _ = (u₀ * M.adjugate i i₀ + u₁ * M.adjugate i i₁) -
          u₁ * (M.adjugate i i₁ - M.adjugate i i₀ * N) := by rw [hvi, hbi]
    _ = (u₀ + u₁ * N) * M.adjugate i i₀ := by ring
    _ = ((d : ℤ) * ((u₀ + u₁ * N) / (d : ℤ))) * M.adjugate i i₀ := by rw [hu_mul]
    _ = (d : ℤ) * (((u₀ + u₁ * N) / (d : ℤ)) * M.adjugate i i₀) := by ring

/-- **Universal `SL₂(ℤ)` Basis Reconstruction of `N`, `M.adjugate • 0`, and `b` for All Degrees `g ≥ 2`**:
Given any basis `(u₁₀, u₁₁), (u₂₀, u₂₁)` of the 2D congruence lattice `L_{d, N}` with determinant
`u₁₀ * u₂₁ - u₂₀ * u₁₁ = d` (`d ≥ 1`) and quotients `m₁ = (u₁₀ + u₁₁ * N) / d`,
`m₂ = (u₂₀ + u₂₁ * N) / d`, the matrix `[[m₁, u₁₁], [m₂, u₂₁]]` lies in `SL₂(ℤ)` and reconstructs
`N`, the adjugate column `s i = M.adjugate i 0`, and the dual vector `b` from the two multiplier
vectors `v₁, v₂` with zero denominators:
1. `m₁ * u₂₁ - m₂ * u₁₁ = 1`,
2. `N = m₂ * u₁₀ - m₁ * u₂₀`,
3. `s i = u₂₁ * v₁ i - u₁₁ * v₂ i`,
4. `b i = - m₂ * v₁ i + m₁ * v₂ i`. -/
theorem sl2_basis_reconstruct_adjugate_and_dual_and_N {g : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (N u₁₀ u₁₁ u₂₀ u₂₁ m₁ m₂ : ℤ) (s b v₁ v₂ : Fin g → ℤ)
    (hm₁ : u₁₀ + u₁₁ * N = m₁ * (d : ℤ))
    (hm₂ : u₂₀ + u₂₁ * N = m₂ * (d : ℤ))
    (hdet : u₁₀ * u₂₁ - u₂₀ * u₁₁ = (d : ℤ))
    (hv₁ : ∀ i : Fin g, v₁ i - u₁₁ * b i = m₁ * s i)
    (hv₂ : ∀ i : Fin g, v₂ i - u₂₁ * b i = m₂ * s i) :
    m₁ * u₂₁ - m₂ * u₁₁ = 1 ∧
    N = m₂ * u₁₀ - m₁ * u₂₀ ∧
    (∀ i : Fin g, s i = u₂₁ * v₁ i - u₁₁ * v₂ i) ∧
    (∀ i : Fin g, b i = - m₂ * v₁ i + m₁ * v₂ i) := by
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hsl2 : m₁ * u₂₁ - m₂ * u₁₁ = 1 := by
    apply mul_right_cancel₀ hd_ne
    calc (m₁ * u₂₁ - m₂ * u₁₁) * (d : ℤ)
        = (m₁ * (d : ℤ)) * u₂₁ - (m₂ * (d : ℤ)) * u₁₁ := by ring
      _ = (u₁₀ + u₁₁ * N) * u₂₁ - (u₂₀ + u₂₁ * N) * u₁₁ := by rw [← hm₁, ← hm₂]
      _ = u₁₀ * u₂₁ - u₂₀ * u₁₁ := by ring
      _ = 1 * (d : ℤ) := by rw [hdet, one_mul]
  have hN_eq : N = m₂ * u₁₀ - m₁ * u₂₀ := by
    apply mul_right_cancel₀ hd_ne
    calc N * (d : ℤ)
        = N * (u₁₀ * u₂₁ - u₂₀ * u₁₁) := by rw [hdet]
      _ = (u₂₀ + u₂₁ * N) * u₁₀ - (u₁₀ + u₁₁ * N) * u₂₀ := by ring
      _ = (m₂ * (d : ℤ)) * u₁₀ - (m₁ * (d : ℤ)) * u₂₀ := by rw [hm₁, hm₂]
      _ = (m₂ * u₁₀ - m₁ * u₂₀) * (d : ℤ) := by ring
  refine ⟨hsl2, hN_eq, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hv₁ i
    have h2 := hv₂ i
    linear_combination - (s i) * hsl2 - u₂₁ * h1 + u₁₁ * h2
  · have h1 := hv₁ i
    have h2 := hv₂ i
    linear_combination - (b i) * hsl2 + m₂ * h1 - m₁ * h2

/-- **Universal `SL₂(ℤ)` Bézout Coefficient Identity `(u₂₀ + u₂₁ X) V₁(X) - (u₁₀ + u₁₁ X) V₂(X) = s_{g-1} P(X)`**:
For any degree `g ≥ 2` and any basis `(u₁₀, u₁₁), (u₂₀, u₂₁)` of `L_{d, N}` with determinant
`u₁₀ * u₂₁ - u₂₀ * u₁₁ = d` (`d ≥ 1`), the multiplier vectors `v₁, v₂` satisfy for every
`i : Fin P.natDegree`:
`(u₂₀ * v₁ i + (if 1 ≤ i then u₂₁ * v₁ (i - 1) else 0)) -
  (u₁₀ * v₂ i + (if 1 ≤ i then u₁₁ * v₂ (i - 1) else 0)) =
  M.adjugate (g - 1) 0 * P.coeff i`. -/
theorem sl2_basis_bezout_poly_coeff_eq {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d)
    (u₁₀ u₁₁ u₂₀ u₂₁ : ℤ) (x : AdjoinRoot P) (hx : x ≠ 0)
    (v₁ v₂ : Fin P.natDegree → ℤ)
    (hdet : u₁₀ * u₂₁ - u₂₀ * u₁₁ = (d : ℤ))
    (hdv₁ : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * v₁ i = u₁₀ * M.adjugate i i₀ + u₁₁ * M.adjugate i i₁)
    (hdv₂ : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * v₂ i = u₂₀ * M.adjugate i i₀ + u₂₁ * M.adjugate i i₁)
    (i : Fin P.natDegree) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    (u₂₀ * v₁ i +
      (if hi : 1 ≤ (i : ℕ) then
        u₂₁ * v₁ ⟨(i : ℕ) - 1, by omega⟩
      else 0)) -
    (u₁₀ * v₂ i +
      (if hi : 1 ≤ (i : ℕ) then
        u₁₁ * v₂ ⟨(i : ℕ) - 1, by omega⟩
      else 0)) =
      M.adjugate i_last i₀ * P.coeff (i : ℕ) := by
  intro pb i₀ i_last M
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hcol := adjugate_col_one_eq hmonic hdeg x hx i
  change M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁ =
    (if hi : 1 ≤ (i : ℕ) then
      M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀
    else 0) - M.adjugate i_last i₀ * P.coeff (i : ℕ) at hcol
  have hv₁_i := hdv₁ i
  change (d : ℤ) * v₁ i =
    u₁₀ * M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀ +
    u₁₁ * M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁ at hv₁_i
  have hv₂_i := hdv₂ i
  change (d : ℤ) * v₂ i =
    u₂₀ * M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀ +
    u₂₁ * M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁ at hv₂_i
  by_cases hi : 1 ≤ (i : ℕ)
  · rw [dif_pos hi, dif_pos hi]
    rw [dif_pos hi] at hcol
    let i_pred : Fin P.natDegree := ⟨(i : ℕ) - 1, by omega⟩
    have hv₁_pred := hdv₁ i_pred
    change (d : ℤ) * v₁ i_pred =
      u₁₀ * M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀ +
      u₁₁ * M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₁ at hv₁_pred
    have hv₂_pred := hdv₂ i_pred
    change (d : ℤ) * v₂ i_pred =
      u₂₀ * M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀ +
      u₂₁ * M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₁ at hv₂_pred
    apply mul_left_cancel₀ hd_ne
    linear_combination
      u₂₀ * hv₁_i - u₁₀ * hv₂_i + u₂₁ * hv₁_pred - u₁₁ * hv₂_pred -
      (M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁ -
        M.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀) * hdet -
      (d : ℤ) * hcol
  · rw [dif_neg hi, dif_neg hi]
    rw [dif_neg hi] at hcol
    apply mul_left_cancel₀ hd_ne
    linear_combination
      u₂₀ * hv₁_i - u₁₀ * hv₂_i -
      (M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₁) * hdet -
      (d : ℤ) * hcol

/-- **Primal-Dual Norm, Adjugate, and Fixed-Point Evaluation Syzygies for `Q_{AB}(X)`**:
For any degree `g ≥ 2` and any polynomial quotient factorization `A * B - C r * (X - C N) = P * Q_{AB}`
arising from `x * β = r • (θ - N)` with `x ≠ 0`, `β ≠ 0`, and `P.eval N ≠ 0`:
1. `(Algebra.norm ℤ β) * Q_{AB}.eval N = - r * M_β.adjugate (g - 1) 0 * B.eval N`,
2. `(Algebra.norm ℤ x) * Q_{AB}.eval N = - r * M_x.adjugate (g - 1) 0 * A.eval N`,
3. `(Algebra.norm ℤ x) * (Algebra.norm ℤ β) * Q_{AB}.eval N = r ^ 2 * M_x.adjugate (g - 1) 0 * M_β.adjugate (g - 1) 0 * P.eval N`,
4. For every integer `m : ℤ`, `A.eval m * B.eval m - P.eval m * Q_{AB}.eval m = r * (m - N)`,
5. For all integers `m₁, m₂ : ℤ`,
   `(A.eval m₁ * B.eval m₁ - P.eval m₁ * Q_{AB}.eval m₁) -
    (A.eval m₂ * B.eval m₂ - P.eval m₂ * Q_{AB}.eval m₂) = r * (m₁ - m₂)`. -/
theorem poly_quotient_norm_adjugate_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hx : (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hPN_ne : P.eval N ≠ 0)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N))
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M_x := Algebra.leftMulMatrix pb.basis x
    let M_β := Algebra.leftMulMatrix pb.basis β
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    (Algebra.norm ℤ β) * Q_AB.eval N = - r * M_β.adjugate i_last i₀ * B.eval N ∧
    (Algebra.norm ℤ x) * Q_AB.eval N = - r * M_x.adjugate i_last i₀ * A.eval N ∧
    (Algebra.norm ℤ x) * (Algebra.norm ℤ β) * Q_AB.eval N =
      r ^ 2 * M_x.adjugate i_last i₀ * M_β.adjugate i_last i₀ * P.eval N ∧
    (∀ m : ℤ, A.eval m * B.eval m - P.eval m * Q_AB.eval m = r * (m - N)) ∧
    (∀ m₁ m₂ : ℤ,
      (A.eval m₁ * B.eval m₁ - P.eval m₁ * Q_AB.eval m₁) -
      (A.eval m₂ * B.eval m₂ - P.eval m₂ * Q_AB.eval m₂) = r * (m₁ - m₂)) := by
  intro pb x β i₀ i_last M_x M_β A B
  have heval_m : ∀ m : ℤ, A.eval m * B.eval m - P.eval m * Q_AB.eval m = r * (m - N) := by
    intro m
    have h1 := congr_arg (Polynomial.eval m) hQ_AB
    change (A * B - C r * (X - C N)).eval m = (P * Q_AB).eval m at h1
    rw [eval_sub, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, eval_mul] at h1
    linarith
  have heval_diff : ∀ m₁ m₂ : ℤ,
      (A.eval m₁ * B.eval m₁ - P.eval m₁ * Q_AB.eval m₁) -
      (A.eval m₂ * B.eval m₂ - P.eval m₂ * Q_AB.eval m₂) = r * (m₁ - m₂) := by
    intro m₁ m₂
    rw [heval_m m₁, heval_m m₂]
    ring
  have heval_N : A.eval N * B.eval N = P.eval N * Q_AB.eval N := by
    have h1 := heval_m N
    linarith
  have heval_A : A.eval N = ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ) := by
    dsimp [A]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [eval_mul, eval_C, eval_pow, eval_X]
  have heval_B : B.eval N = ∑ i : Fin P.natDegree, b i * N ^ (i : ℕ) := by
    dsimp [B]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [eval_mul, eval_C, eval_pow, eval_X]
  have hnorm_β_A := norm_beta_mul_primal_poly_eval_eq hmonic hdeg N r a b hβ hmul
  change (Algebra.norm ℤ β) * (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) =
    - r * M_β.adjugate i_last i₀ * P.eval N at hnorm_β_A
  rw [← heval_A] at hnorm_β_A
  have hmul_comm : (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
    rw [mul_comm, hmul]
  have hnorm_x_B := norm_beta_mul_primal_poly_eval_eq hmonic hdeg N r b a hx hmul_comm
  change (Algebra.norm ℤ x) * (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
    - r * M_x.adjugate i_last i₀ * P.eval N at hnorm_x_B
  rw [← heval_B] at hnorm_x_B
  have hQ_β : (Algebra.norm ℤ β) * Q_AB.eval N = - r * M_β.adjugate i_last i₀ * B.eval N := by
    apply mul_left_cancel₀ hPN_ne
    linear_combination (Algebra.norm ℤ β) * heval_N.symm + (B.eval N) * hnorm_β_A
  have hQ_x : (Algebra.norm ℤ x) * Q_AB.eval N = - r * M_x.adjugate i_last i₀ * A.eval N := by
    apply mul_left_cancel₀ hPN_ne
    linear_combination (Algebra.norm ℤ x) * heval_N.symm + (A.eval N) * hnorm_x_B
  have hQ_prod : (Algebra.norm ℤ x) * (Algebra.norm ℤ β) * Q_AB.eval N =
      r ^ 2 * M_x.adjugate i_last i₀ * M_β.adjugate i_last i₀ * P.eval N := by
    linear_combination (Algebra.norm ℤ β) * hQ_x - (r * M_x.adjugate i_last i₀) * hnorm_β_A
  exact ⟨hQ_β, hQ_x, hQ_prod, heval_m, heval_diff⟩

/-- **Primal-Dual Adjugate Factorization of `(Algebra.norm ℤ β) * Q_{AB}.eval N` via Complementary Divisor `P(N)/d`**:
When `(d : ℤ) ∣ P.eval N` (`d ≥ 1`) and `(d : ℤ) * b i = M_x.adjugate i 1 - M_x.adjugate i 0 * N`,
combining `poly_quotient_norm_adjugate_identities` with `dual_poly_eval_eq_neg_adjugate_mul_div` yields:
`(Algebra.norm ℤ β) * Q_{AB}.eval N =
  r * M_x.adjugate (g - 1) 0 * M_β.adjugate (g - 1) 0 * (P.eval N / d)`. -/
theorem dual_norm_mul_poly_quotient_eq_adjugate_mul {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hx : (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hβ : (∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (hPN_ne : P.eval N ≠ 0)
    (hPN_dvd : (d : ℤ) ∣ P.eval N)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N))
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M_x := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M_x.adjugate i i₁ - M_x.adjugate i i₀ * N)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
    let β : AdjoinRoot P := ∑ k : Fin P.natDegree, b k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M_x := Algebra.leftMulMatrix pb.basis x
    let M_β := Algebra.leftMulMatrix pb.basis β
    (Algebra.norm ℤ β) * Q_AB.eval N =
      r * M_x.adjugate i_last i₀ * M_β.adjugate i_last i₀ * (P.eval N / (d : ℤ)) := by
  intro pb x β i₀ i_last M_x M_β
  let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
  have hQ_β := (poly_quotient_norm_adjugate_identities hmonic hdeg N r a b Q_AB
    hx hβ hPN_ne hmul hQ_AB).1
  change (Algebra.norm ℤ β) * Q_AB.eval N = - r * M_β.adjugate i_last i₀ * B.eval N at hQ_β
  have heval_B : B.eval N = ∑ i : Fin P.natDegree, b i * N ^ (i : ℕ) := by
    dsimp [B]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [eval_mul, eval_C, eval_pow, eval_X]
  have hdual_eval := dual_poly_eval_eq_neg_adjugate_mul_div hmonic hdeg d hd N hPN_dvd x hx b hdb
  change (∑ i : Fin P.natDegree, b i * N ^ (i : ℕ)) =
    - M_x.adjugate i_last i₀ * (P.eval N / (d : ℤ)) at hdual_eval
  rw [heval_B, hdual_eval] at hQ_β
  linear_combination hQ_β

/-- **Degree-Reduced Horner Recurrence for `Q_{AB}(N)` and All Adjugate Coordinates `M_x.adjugate i 0`**:
For any degree `g ≥ 2`, combining `exists_poly_quotient_bilinear_root_factorization`
(`Q_{AB}.eval N = - (A.eval N / d) * M_x.adjugate (g - 1) 0`) with `dual_coord_mul_eq` yields
for every `i : Fin P.natDegree`:
`b i * A.eval N - P.coeff i * Q_{AB}.eval N =
  (A.eval N / d) * ((if 1 ≤ i then M_x.adjugate (i - 1) 0 else 0) - N * M_x.adjugate i 0)`.
In particular, at `i = g - 1`:
`b_{g-1} * A.eval N - (N + P_{g-1}) * Q_{AB}.eval N = (A.eval N / d) * M_x.adjugate (g - 2) 0`,
where the polynomial `b_{g-1} * A(X) - (X + P_{g-1}) * Q_{AB}(X)` has degree `≤ g - 2` because its
`X^{g-1}` coefficient `b_{g-1} * a_{g-1} - a_{g-1} * b_{g-1} = 0` cancels identically. -/
theorem poly_quotient_horner_adjugate_recurrence {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) (d : ℕ) (_hd : 1 ≤ d) (N : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hx : (∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)) ≠ 0)
    (ha_dvd : (d : ℤ) ∣ ∑ i : Fin P.natDegree, a i * N ^ (i : ℕ))
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M_x := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M_x.adjugate i i₁ - M_x.adjugate i i₀ * N)
    (hQ_eval :
      let pb := AdjoinRoot.powerBasis' hmonic
      let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
      let M_x := Algebra.leftMulMatrix pb.basis x
      Q_AB.eval N = - ((∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) / (d : ℤ)) *
        M_x.adjugate i_last i₀) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_penult : Fin pb.dim := ⟨P.natDegree - 2, by change P.natDegree - 2 < P.natDegree; omega⟩
    let M_x := Algebra.leftMulMatrix pb.basis x
    let A_N : ℤ := ∑ k : Fin P.natDegree, a k * N ^ (k : ℕ)
    (∀ i : Fin P.natDegree,
      b i * A_N - P.coeff (i : ℕ) * Q_AB.eval N =
        (A_N / (d : ℤ)) *
          ((if hi : 1 ≤ (i : ℕ) then
            M_x.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀
          else 0) - N * M_x.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀)) ∧
    b ⟨P.natDegree - 1, by omega⟩ * A_N - (N + P.coeff (P.natDegree - 1)) * Q_AB.eval N =
      (A_N / (d : ℤ)) * M_x.adjugate i_penult i₀ := by
  intro pb x i₀ i_penult M_x A_N
  let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
  have ha_mul_div : (d : ℤ) * (A_N / (d : ℤ)) = A_N := Int.mul_ediv_cancel' ha_dvd
  have hQ_eval' : Q_AB.eval N = - (A_N / (d : ℤ)) * M_x.adjugate i_last i₀ := hQ_eval
  have hrec : ∀ i : Fin P.natDegree,
      b i * A_N - P.coeff (i : ℕ) * Q_AB.eval N =
        (A_N / (d : ℤ)) *
          ((if hi : 1 ≤ (i : ℕ) then
            M_x.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀
          else 0) - N * M_x.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀) := by
    intro i
    have hdual_i := dual_coord_mul_eq hmonic hdeg d N x hx b hdb i
    change (d : ℤ) * b i =
      (if hi : 1 ≤ (i : ℕ) then
        M_x.adjugate ⟨(i : ℕ) - 1, by change (i : ℕ) - 1 < P.natDegree; omega⟩ i₀
      else 0) - M_x.adjugate i_last i₀ * P.coeff (i : ℕ) -
      M_x.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀ * N at hdual_i
    rw [hQ_eval']
    linear_combination - b i * ha_mul_div + (A_N / (d : ℤ)) * hdual_i
  refine ⟨hrec, ?_⟩
  have hlast := dual_last_coord_mul_eq hmonic hdeg d N x hx b hdb
  change (d : ℤ) * b ⟨P.natDegree - 1, by omega⟩ =
    M_x.adjugate i_penult i₀ - M_x.adjugate i_last i₀ * (N + P.coeff (P.natDegree - 1)) at hlast
  rw [hQ_eval']
  linear_combination - b ⟨P.natDegree - 1, by omega⟩ * ha_mul_div + (A_N / (d : ℤ)) * hlast

/-- **Padé Degree Reduction and Leading Coefficient Identity for `Q_{AB}`, `R_{AB}`, and `W_{AB}`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}` where `A = ∑ i < g, a i * X^i` and `B = ∑ i < g, b i * X^i`:
1. `Q_{AB}.natDegree ≤ g - 2` (and `Q_{AB}.coeff m = 0` for all `m ≥ g - 1`),
2. `Q_{AB}.coeff (g - 2) = a (g - 1) * b (g - 1)`,
3. The Horner-reduced polynomial `R_{AB} = C (b (g - 1)) * A - (X + C (P.coeff (g - 1))) * Q_{AB}`
   satisfies `R_{AB}.coeff m = 0` for all `m ≥ g - 1` (so `R_{AB}.natDegree ≤ g - 2`),
4. The cross-eliminated polynomial `W_{AB} = C (a (g - 1)) * B - C (b (g - 1)) * A`
   satisfies `W_{AB}.coeff m = 0` for all `m ≥ g - 1` (so `W_{AB}.natDegree ≤ g - 2`). -/
theorem poly_quotient_natDegree_and_leading_coeff {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let R_AB : ℤ[X] := C (b i_last) * A - (X + C (P.coeff (P.natDegree - 1))) * Q_AB
    let W_AB : ℤ[X] := C (a i_last) * B - C (b i_last) * A
    Q_AB.natDegree ≤ P.natDegree - 2 ∧
    (∀ m : ℕ, P.natDegree - 1 ≤ m → Q_AB.coeff m = 0) ∧
    Q_AB.coeff (P.natDegree - 2) = a i_last * b i_last ∧
    (∀ m : ℕ, P.natDegree - 1 ≤ m → R_AB.coeff m = 0) ∧
    (∀ m : ℕ, P.natDegree - 1 ≤ m → W_AB.coeff m = 0) := by
  intro A B i_last R_AB W_AB
  have hcoeff_A : ∀ k : ℕ, A.coeff k = if hk : k < P.natDegree then a ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [A]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_B : ∀ k : ℕ, B.coeff k = if hk : k < P.natDegree then b ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hdeg_A : A.natDegree ≤ P.natDegree - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk ↦ ?_)
    rw [hcoeff_A k, dif_neg (by omega)]
  have hdeg_B : B.natDegree ≤ P.natDegree - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk ↦ ?_)
    rw [hcoeff_B k, dif_neg (by omega)]
  have hdeg_AB : (A * B).natDegree ≤ (P.natDegree - 1) + (P.natDegree - 1) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_A hdeg_B)
  have hcoeff_lin : ∀ k : ℕ, 2 ≤ k → (C r * (X - C N)).coeff k = 0 := by
    intro k hk
    have hk1 : k ≠ 1 := by omega
    have hk0 : k ≠ 0 := by omega
    rw [mul_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X, if_neg hk1.symm,
      Polynomial.coeff_C_of_ne_zero hk0]
    ring
  have hdeg_lin : (C r * (X - C N)).natDegree ≤ (P.natDegree - 1) + (P.natDegree - 1) := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk ↦ ?_)
    exact hcoeff_lin k (by omega)
  have hdeg_PQ : (P * Q_AB).natDegree ≤ (P.natDegree - 1) + (P.natDegree - 1) := by
    rw [← hQ_AB]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_AB hdeg_lin)
  have hdeg_Q : Q_AB.natDegree ≤ P.natDegree - 2 := by
    by_cases hQ_ne : Q_AB = 0
    · subst hQ_ne; simp
    · have hPQ_deg : (P * Q_AB).natDegree = P.natDegree + Q_AB.natDegree := by
        refine Polynomial.natDegree_mul' ?_
        rw [hmonic.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      omega
  have hQ_coeff_zero : ∀ m : ℕ, P.natDegree - 1 ≤ m → Q_AB.coeff m = 0 := by
    intro m hm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ_lead : Q_AB.coeff (P.natDegree - 2) = a i_last * b i_last := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 1) + (P.natDegree - 1))) hQ_AB
    change (A * B - C r * (X - C N)).coeff ((P.natDegree - 1) + (P.natDegree - 1)) =
      (P * Q_AB).coeff ((P.natDegree - 1) + (P.natDegree - 1)) at h1
    have h_idx : (P.natDegree - 1) + (P.natDegree - 1) = P.natDegree + (P.natDegree - 2) := by omega
    rw [coeff_sub, Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_A hdeg_B,
      hcoeff_lin _ (by omega), sub_zero] at h1
    rw [h_idx, Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl hdeg_Q,
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul] at h1
    have hlt : P.natDegree - 1 < P.natDegree := by omega
    rw [hcoeff_A (P.natDegree - 1), hcoeff_B (P.natDegree - 1), dif_pos hlt, dif_pos hlt] at h1
    exact h1.symm
  have hR_zero : ∀ m : ℕ, P.natDegree - 1 ≤ m → R_AB.coeff m = 0 := by
    intro m hm
    dsimp [R_AB]
    have hm1 : m = (m - 1) + 1 := by omega
    have hX_Q : (X * Q_AB).coeff m = Q_AB.coeff (m - 1) := by
      conv_lhs => rw [hm1, coeff_X_mul]
    rw [add_mul, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, hX_Q, hQ_coeff_zero m hm, mul_zero,
      add_zero]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hlt_last : P.natDegree - 1 < P.natDegree := by omega
      have h_sub : P.natDegree - 1 - 1 = P.natDegree - 2 := by omega
      rw [hcoeff_A (P.natDegree - 1), dif_pos hlt_last, h_sub, hQ_lead]
      change b i_last * a i_last - a i_last * b i_last = 0
      ring
    · rw [hcoeff_A m, dif_neg (by omega), hQ_coeff_zero (m - 1) (by omega)]
      ring
  have hW_zero : ∀ m : ℕ, P.natDegree - 1 ≤ m → W_AB.coeff m = 0 := by
    intro m hm
    dsimp [W_AB]
    rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hlt_last : P.natDegree - 1 < P.natDegree := by omega
      rw [hcoeff_A (P.natDegree - 1), hcoeff_B (P.natDegree - 1), dif_pos hlt_last, dif_pos hlt_last]
      change a i_last * b i_last - b i_last * a i_last = 0
      ring
    · rw [hcoeff_A m, hcoeff_B m, dif_neg (by omega), dif_neg (by omega)]
      ring
  exact ⟨hdeg_Q, hQ_coeff_zero, hQ_lead, hR_zero, hW_zero⟩

/-- **Constant-Term Identity `P₀ * Q_{AB}(0) = r * N + a₀ * b₀` and Uniform Coefficient Bounds for `W_{AB}`**:
For any degree `g ≥ 2` and `A * B - C r * (X - C N) = P * Q_{AB}`:
1. `P.coeff 0 * Q_{AB}.coeff 0 = r * N + a 0 * b 0`,
2. If `|a i * b j| ≤ K` for all `i, j : Fin P.natDegree` (with `0 ≤ K`), then every coefficient of
   the cross-eliminated polynomial `W_{AB} = C (a (g - 1)) * B - C (b (g - 1)) * A` satisfies
   `|W_{AB}.coeff m| ≤ 2 * K`. -/
theorem poly_quotient_coeff_zero_and_cross_bound {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (N r K : ℤ) (hK : 0 ≤ K)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hab_bound : ∀ i j : Fin P.natDegree, |a i * b j| ≤ K)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let i₀ : Fin P.natDegree := ⟨0, by omega⟩
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let W_AB : ℤ[X] := C (a i_last) * B - C (b i_last) * A
    P.coeff 0 * Q_AB.coeff 0 = r * N + a i₀ * b i₀ ∧
    (∀ m : ℕ, |W_AB.coeff m| ≤ 2 * K) := by
  intro A B i₀ i_last W_AB
  have h1 := congr_arg (Polynomial.eval 0) hQ_AB
  change (A * B - C r * (X - C N)).eval 0 = (P * Q_AB).eval 0 at h1
  rw [eval_sub, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, eval_mul,
     ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero] at h1
  have hA0 : A.coeff 0 = a i₀ := by
    dsimp [A]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro j _ hj
      have hne : (0 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hB0 : B.coeff 0 = b i₀ := by
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro j _ hj
      have hne : (0 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  rw [hA0, hB0] at h1
  have hcoeff_zero : P.coeff 0 * Q_AB.coeff 0 = r * N + a i₀ * b i₀ := by linarith
  refine ⟨hcoeff_zero, fun m ↦ ?_⟩
  by_cases hm : P.natDegree - 1 ≤ m
  · have hW_zero := (poly_quotient_natDegree_and_leading_coeff hmonic hdeg N r a b Q_AB hQ_AB).2.2.2.2 m hm
    change W_AB.coeff m = 0 at hW_zero
    rw [hW_zero, abs_zero]
    linarith
  · have hlt : m < P.natDegree := by omega
    let im : Fin P.natDegree := ⟨m, hlt⟩
    have hAm : A.coeff m = a im := by
      dsimp [A]
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single im]
      · simp [im]
      · intro j _ hj
        have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    have hBm : B.coeff m = b im := by
      dsimp [B]
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single im]
      · simp [im]
      · intro j _ hj
        have hne : m ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    have hWm : W_AB.coeff m = a i_last * b im - a im * b i_last := by
      dsimp [W_AB]
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, hAm, hBm]
      ring
    rw [hWm]
    have hb1 := hab_bound i_last im
    have hb2 := hab_bound im i_last
    calc |a i_last * b im - a im * b i_last|
        ≤ |a i_last * b im| + |a im * b i_last| := abs_sub _ _
      _ ≤ K + K := add_le_add hb1 hb2
      _ = 2 * K := by ring

/-- **Sub-Leading Coefficient of a Polynomial Product**:
If `f.natDegree ≤ df` and `g.natDegree ≤ dg` with `1 ≤ df` and `1 ≤ dg`, then
`(f * g).coeff (df + dg - 1) = f.coeff df * g.coeff (dg - 1) + f.coeff (df - 1) * g.coeff dg`. -/
theorem coeff_mul_add_sub_one_eq_of_natDegree_le {df dg : ℕ} {f g : ℤ[X]}
    (hdf : f.natDegree ≤ df) (hdg : g.natDegree ≤ dg) (hdf1 : 1 ≤ df) (hdg1 : 1 ≤ dg) :
    (f * g).coeff (df + dg - 1) =
      f.coeff df * g.coeff (dg - 1) + f.coeff (df - 1) * g.coeff dg := by
  rw [Polynomial.coeff_mul]
  let s : Finset (ℕ × ℕ) := {(df, dg - 1), (df - 1, dg)}
  have hsub : s ⊆ Finset.HasAntidiagonal.antidiagonal (df + dg - 1) := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rcases hp with rfl | rfl <;> omega
  have hzero : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (df + dg - 1), p ∉ s →
      f.coeff p.1 * g.coeff p.2 = 0 := by
    rintro ⟨i, j⟩ hmem hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
    simp only [s, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
    have h_gt : df < i ∨ dg < j := by omega
    rcases h_gt with hi | hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdf.trans_lt hi), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdg.trans_lt hj), mul_zero]
  rw [← Finset.sum_subset hsub hzero]
  have hne : (df, dg - 1) ≠ (df - 1, dg) := by
    intro h
    have : df = df - 1 := congr_arg Prod.fst h
    omega
  rw [Finset.sum_pair hne]

/-- **Sub-Leading Coefficient of `Q_{AB}`, Leading Coefficient of `R_{AB}`, and Cubic `r * N` Formula**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}`:
1. `Q_{AB}.coeff (g - 3) = a (g - 1) * b (g - 2) + a (g - 2) * b (g - 1) - P.coeff (g - 1) * a (g - 1) * b (g - 1)`,
2. The Horner-reduced polynomial `R_{AB} = C (b (g - 1)) * A - (X + C (P.coeff (g - 1))) * Q_{AB}`
   has leading (`X^{g-2}`) coefficient `R_{AB}.coeff (g - 2) = - a (g - 1) * b (g - 2)`,
3. When `P.natDegree = 3`, `r * N = P.coeff 0 * (a 2 * b 1 + a 1 * b 2 - P.coeff 2 * a 2 * b 2) - a 0 * b 0`. -/
theorem poly_quotient_subleading_coeff_and_horner_lead {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 3 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let i₀ : Fin P.natDegree := ⟨0, by omega⟩
    let i_penult : Fin P.natDegree := ⟨P.natDegree - 2, by omega⟩
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let R_AB : ℤ[X] := C (b i_last) * A - (X + C (P.coeff (P.natDegree - 1))) * Q_AB
    Q_AB.coeff (P.natDegree - 3) =
      a i_last * b i_penult + a i_penult * b i_last -
        P.coeff (P.natDegree - 1) * a i_last * b i_last ∧
    R_AB.coeff (P.natDegree - 2) = - a i_last * b i_penult ∧
    (P.natDegree = 3 →
      r * N = P.coeff 0 *
        (a i_last * b i_penult + a i_penult * b i_last -
          P.coeff (P.natDegree - 1) * a i_last * b i_last) - a i₀ * b i₀) := by
  intro A i₀ i_penult i_last R_AB
  let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
  have hdeg2 : 2 ≤ P.natDegree := by omega
  have hQ_props := poly_quotient_natDegree_and_leading_coeff hmonic hdeg2 N r a b Q_AB hQ_AB
  have hdeg_Q : Q_AB.natDegree ≤ P.natDegree - 2 := hQ_props.1
  have hQ_lead : Q_AB.coeff (P.natDegree - 2) = a i_last * b i_last := hQ_props.2.2.1
  have hcoeff_A : ∀ k : ℕ, A.coeff k = if hk : k < P.natDegree then a ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [A]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_B : ∀ k : ℕ, B.coeff k = if hk : k < P.natDegree then b ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hdeg_A : A.natDegree ≤ P.natDegree - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk ↦ ?_)
    rw [hcoeff_A k, dif_neg (by omega)]
  have hdeg_B : B.natDegree ≤ P.natDegree - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk ↦ ?_)
    rw [hcoeff_B k, dif_neg (by omega)]
  have hQ_sub : Q_AB.coeff (P.natDegree - 3) =
      a i_last * b i_penult + a i_penult * b i_last -
        P.coeff (P.natDegree - 1) * a i_last * b i_last := by
    have h1 := congr_arg
      (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 1) + (P.natDegree - 1) - 1)) hQ_AB
    change (A * B - C r * (X - C N)).coeff ((P.natDegree - 1) + (P.natDegree - 1) - 1) =
      (P * Q_AB).coeff ((P.natDegree - 1) + (P.natDegree - 1) - 1) at h1
    have h_lin0 : (C r * (X - C N)).coeff ((P.natDegree - 1) + (P.natDegree - 1) - 1) = 0 := by
      have hk1 : (P.natDegree - 1) + (P.natDegree - 1) - 1 ≠ 1 := by omega
      have hk0 : (P.natDegree - 1) + (P.natDegree - 1) - 1 ≠ 0 := by omega
      rw [mul_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X, if_neg hk1.symm,
        Polynomial.coeff_C_of_ne_zero hk0]
      ring
    rw [coeff_sub, h_lin0, sub_zero,
      coeff_mul_add_sub_one_eq_of_natDegree_le hdeg_A hdeg_B (by omega) (by omega)] at h1
    have h_idx : (P.natDegree - 1) + (P.natDegree - 1) - 1 =
        P.natDegree + (P.natDegree - 2) - 1 := by omega
    rw [h_idx, coeff_mul_add_sub_one_eq_of_natDegree_le le_rfl hdeg_Q (by omega) (by omega),
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul, hQ_lead] at h1
    have hlt_last : P.natDegree - 1 < P.natDegree := by omega
    have hlt_penult : P.natDegree - 2 < P.natDegree := by omega
    have h_sub1 : P.natDegree - 1 - 1 = P.natDegree - 2 := by omega
    have h_sub2 : P.natDegree - 2 - 1 = P.natDegree - 3 := by omega
    rw [h_sub1, h_sub2, hcoeff_A (P.natDegree - 1), hcoeff_A (P.natDegree - 2),
      hcoeff_B (P.natDegree - 1), hcoeff_B (P.natDegree - 2),
      dif_pos hlt_last, dif_pos hlt_penult, dif_pos hlt_last, dif_pos hlt_penult] at h1
    change a i_last * b i_penult + a i_penult * b i_last =
      Q_AB.coeff (P.natDegree - 3) + P.coeff (P.natDegree - 1) * (a i_last * b i_last) at h1
    linarith
  have hR_lead : R_AB.coeff (P.natDegree - 2) = - a i_last * b i_penult := by
    dsimp [R_AB]
    have hm1 : P.natDegree - 2 = (P.natDegree - 3) + 1 := by omega
    have hX_Q : (X * Q_AB).coeff (P.natDegree - 2) = Q_AB.coeff (P.natDegree - 3) := by
      conv_lhs => rw [hm1, coeff_X_mul]
    have hlt_penult : P.natDegree - 2 < P.natDegree := by omega
    rw [add_mul, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, hX_Q,
      hcoeff_A (P.natDegree - 2), dif_pos hlt_penult, hQ_sub, hQ_lead]
    change b i_last * a i_penult -
      ((a i_last * b i_penult + a i_penult * b i_last -
        P.coeff (P.natDegree - 1) * a i_last * b i_last) +
        P.coeff (P.natDegree - 1) * (a i_last * b i_last)) =
      - a i_last * b i_penult
    ring
  refine ⟨hQ_sub, hR_lead, fun hdeg3 ↦ ?_⟩
  have h1 := congr_arg (Polynomial.eval 0) hQ_AB
  change (A * B - C r * (X - C N)).eval 0 = (P * Q_AB).eval 0 at h1
  rw [eval_sub, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, eval_mul,
    ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero] at h1
  have hlt0 : 0 < P.natDegree := by omega
  rw [hcoeff_A 0, hcoeff_B 0, dif_pos hlt0, dif_pos hlt0] at h1
  change a i₀ * b i₀ - r * (0 - N) = P.coeff 0 * Q_AB.coeff 0 at h1
  have h_idx0 : P.natDegree - 3 = 0 := by omega
  rw [h_idx0] at hQ_sub
  rw [hQ_sub] at h1
  linarith

/-- **Degree-1 and Degree-2 Quotient Equations and Cramer Elimination of `(a₀, b₀)`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}`:
1. Degree `1`: `a 0 * b 1 + a 1 * b 0 = P.coeff 0 * Q_{AB}.coeff 1 + P.coeff 1 * Q_{AB}.coeff 0 + r`,
2. Degree `2`: `a 0 * b 2 + a 1 * b 1 + a 2 * b 0 = P.coeff 0 * Q_{AB}.coeff 2 + P.coeff 1 * Q_{AB}.coeff 1 + P.coeff 2 * Q_{AB}.coeff 0`,
3. Cramer elimination of `b 0` for `(a 2 * b 1 - a 1 * b 2) * a 0`:
   `(a 2 * b 1 - a 1 * b 2) * a 0 =
     a 2 * (P.coeff 0 * Q_{AB}.coeff 1 + P.coeff 1 * Q_{AB}.coeff 0 + r) -
     a 1 * (P.coeff 0 * Q_{AB}.coeff 2 + P.coeff 1 * Q_{AB}.coeff 1 + P.coeff 2 * Q_{AB}.coeff 0 - a 1 * b 1)`,
4. Cramer elimination of `a 0` for `(a 2 * b 1 - a 1 * b 2) * b 0`:
   `(a 2 * b 1 - a 1 * b 2) * b 0 =
     b 1 * (P.coeff 0 * Q_{AB}.coeff 2 + P.coeff 1 * Q_{AB}.coeff 1 + P.coeff 2 * Q_{AB}.coeff 0 - a 1 * b 1) -
     b 2 * (P.coeff 0 * Q_{AB}.coeff 1 + P.coeff 1 * Q_{AB}.coeff 0 + r)`. -/
theorem poly_quotient_coeff_one_and_two_and_cramer {P : ℤ[X]}
    (hdeg : 3 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let i₀ : Fin P.natDegree := ⟨0, by omega⟩
    let i₁ : Fin P.natDegree := ⟨1, by omega⟩
    let i₂ : Fin P.natDegree := ⟨2, by omega⟩
    let rhs₁ : ℤ := P.coeff 0 * Q_AB.coeff 1 + P.coeff 1 * Q_AB.coeff 0 + r
    let rhs₂ : ℤ := P.coeff 0 * Q_AB.coeff 2 + P.coeff 1 * Q_AB.coeff 1 + P.coeff 2 * Q_AB.coeff 0
    a i₀ * b i₁ + a i₁ * b i₀ = rhs₁ ∧
    a i₀ * b i₂ + a i₁ * b i₁ + a i₂ * b i₀ = rhs₂ ∧
    (a i₂ * b i₁ - a i₁ * b i₂) * a i₀ = a i₂ * rhs₁ - a i₁ * (rhs₂ - a i₁ * b i₁) ∧
    (a i₂ * b i₁ - a i₁ * b i₂) * b i₀ = b i₁ * (rhs₂ - a i₁ * b i₁) - b i₂ * rhs₁ ∧
    (a i₂ * b i₁ - a i₁ * b i₂) ^ 2 * (r * N) =
      (a i₂ * b i₁ - a i₁ * b i₂) ^ 2 * (P.coeff 0 * Q_AB.coeff 0) -
        (a i₂ * rhs₁ - a i₁ * (rhs₂ - a i₁ * b i₁)) *
          (b i₁ * (rhs₂ - a i₁ * b i₁) - b i₂ * rhs₁) := by
  intro i₀ i₁ i₂ rhs₁ rhs₂
  let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
  let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
  have hcoeff_A : ∀ k : ℕ, A.coeff k = if hk : k < P.natDegree then a ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [A]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_B : ∀ k : ℕ, B.coeff k = if hk : k < P.natDegree then b ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
  have hanti2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := rfl
  have hmul1 : ∀ f g : ℤ[X], (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
    intro f g
    rw [Polynomial.coeff_mul, hanti1, Finset.sum_pair (by decide)]
  have hmul2 : ∀ f g : ℤ[X],
      (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
    intro f g
    rw [Polynomial.coeff_mul, hanti2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  have hlt0 : 0 < P.natDegree := by omega
  have hlt1 : 1 < P.natDegree := by omega
  have hlt2 : 2 < P.natDegree := by omega
  have heq0 : P.coeff 0 * Q_AB.coeff 0 = r * N + a i₀ * b i₀ := by
    have h0 := congr_arg (Polynomial.eval 0) hQ_AB
    change (A * B - C r * (X - C N)).eval 0 = (P * Q_AB).eval 0 at h0
    rw [eval_sub, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C, eval_mul,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, hcoeff_A 0, hcoeff_B 0, dif_pos hlt0, dif_pos hlt0] at h0
    change a i₀ * b i₀ - r * (0 - N) = P.coeff 0 * Q_AB.coeff 0 at h0
    linarith
  have heq1 : a i₀ * b i₁ + a i₁ * b i₀ = rhs₁ := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hQ_AB
    change (A * B - C r * (X - C N)).coeff 1 = (P * Q_AB).coeff 1 at h1
    rw [coeff_sub, hmul1 A B, hmul1 P Q_AB, mul_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_X_one, Polynomial.coeff_C_of_ne_zero (by decide), mul_one, mul_zero, sub_zero,
      hcoeff_A 0, hcoeff_A 1, hcoeff_B 0, hcoeff_B 1,
      dif_pos hlt0, dif_pos hlt1, dif_pos hlt0, dif_pos hlt1] at h1
    change (a i₀ * b i₁ + a i₁ * b i₀) - r =
      P.coeff 0 * Q_AB.coeff 1 + P.coeff 1 * Q_AB.coeff 0 at h1
    dsimp [rhs₁]
    linarith
  have heq2 : a i₀ * b i₂ + a i₁ * b i₁ + a i₂ * b i₀ = rhs₂ := by
    have h2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hQ_AB
    change (A * B - C r * (X - C N)).coeff 2 = (P * Q_AB).coeff 2 at h2
    rw [coeff_sub, hmul2 A B, hmul2 P Q_AB, mul_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_X, if_neg (by decide), Polynomial.coeff_C_of_ne_zero (by decide),
      mul_zero, sub_zero, sub_zero,
      hcoeff_A 0, hcoeff_A 1, hcoeff_A 2, hcoeff_B 0, hcoeff_B 1, hcoeff_B 2,
      dif_pos hlt0, dif_pos hlt1, dif_pos hlt2, dif_pos hlt0, dif_pos hlt1, dif_pos hlt2] at h2
    exact h2
  have hcramer_a0 : (a i₂ * b i₁ - a i₁ * b i₂) * a i₀ =
      a i₂ * rhs₁ - a i₁ * (rhs₂ - a i₁ * b i₁) := by
    linear_combination a i₂ * heq1 - a i₁ * heq2
  have hcramer_b0 : (a i₂ * b i₁ - a i₁ * b i₂) * b i₀ =
      b i₁ * (rhs₂ - a i₁ * b i₁) - b i₂ * rhs₁ := by
    linear_combination b i₁ * heq2 - b i₂ * heq1
  refine ⟨heq1, heq2, hcramer_a0, hcramer_b0, ?_⟩
  linear_combination
    - (a i₂ * b i₁ - a i₁ * b i₂) ^ 2 * heq0 -
    ((a i₂ * b i₁ - a i₁ * b i₂) * b i₀) * hcramer_a0 -
    (a i₂ * rhs₁ - a i₁ * (rhs₂ - a i₁ * b i₁)) * hcramer_b0

/-- **Euclidean Quotient-Remainder Decomposition of `A_tail * B_tail` by `P`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` and any polynomial quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}`, let `A_tail = A - C (a 0)` and `B_tail = B - C (b 0)`
be the constant-term-free parts of `A` and `B` (which depend only on `a₁, …, a_{g-1}` and
`b₁, …, b_{g-1}`). Then:
1. `Q_{AB} = (A_tail * B_tail) /ₘ P` is the monic Euclidean quotient of `A_tail * B_tail` by `P`
   (hence depends only on `a₁, …, a_{g-1}` and `b₁, …, b_{g-1}`, and is independent of `a₀, b₀, r, N`),
2. `(A_tail * B_tail) %ₘ P = C r * (X - C N) - C (a 0) * B_tail - C (b 0) * A_tail - C (a 0 * b 0)`,
3. `C (a 0) * B_tail + C (b 0) * A_tail + C (a 0 * b 0) - C r * (X - C N) = P * Q_{AB} - A_tail * B_tail`. -/
theorem poly_quotient_eq_tail_divByMonic_and_modByMonic {P : ℤ[X]} (hP : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let i₀ : Fin P.natDegree := ⟨0, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let A_tail : ℤ[X] := A - C (a i₀)
    let B_tail : ℤ[X] := B - C (b i₀)
    let R_low : ℤ[X] := C r * (X - C N) - C (a i₀) * B_tail - C (b i₀) * A_tail - C (a i₀ * b i₀)
    R_low + P * Q_AB = A_tail * B_tail ∧
    (A_tail * B_tail) /ₘ P = Q_AB ∧
    (A_tail * B_tail) %ₘ P = R_low ∧
    C (a i₀) * B_tail + C (b i₀) * A_tail + C (a i₀ * b i₀) - C r * (X - C N) =
      P * Q_AB - A_tail * B_tail := by
  intro i₀ A B A_tail B_tail R_low
  have hAB : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
  have hrel : R_low + P * Q_AB = A_tail * B_tail := by
    dsimp [R_low, A_tail, B_tail]
    rw [C_mul]
    linear_combination -hAB
  have hrel2 : C (a i₀) * B_tail + C (b i₀) * A_tail + C (a i₀ * b i₀) - C r * (X - C N) =
      P * Q_AB - A_tail * B_tail := by
    dsimp [R_low] at hrel
    linear_combination -hrel
  have hdeg_A : A.natDegree ≤ P.natDegree - 1 := by
    dsimp [A]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨ Nat.zero_le _, fun i _ ↦ ?_ ⟩
    exact (natDegree_C_mul_X_pow_le (a i) (i : ℕ)).trans (by omega)
  have hdeg_B : B.natDegree ≤ P.natDegree - 1 := by
    dsimp [B]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨ Nat.zero_le _, fun i _ ↦ ?_ ⟩
    exact (natDegree_C_mul_X_pow_le (b i) (i : ℕ)).trans (by omega)
  have hdeg_Atail : A_tail.natDegree ≤ P.natDegree - 1 := by
    dsimp [A_tail]
    refine (natDegree_sub_le _ _).trans (max_le hdeg_A ?_)
    rw [natDegree_C]
    exact Nat.zero_le _
  have hdeg_Btail : B_tail.natDegree ≤ P.natDegree - 1 := by
    dsimp [B_tail]
    refine (natDegree_sub_le _ _).trans (max_le hdeg_B ?_)
    rw [natDegree_C]
    exact Nat.zero_le _
  have hdeg_lin : (C r * (X - C N)).natDegree ≤ P.natDegree - 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_X, natDegree_C]
    omega
  have hdeg_Rlow_nat : R_low.natDegree ≤ P.natDegree - 1 := by
    dsimp [R_low]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hdeg_Atail))
    exact (natDegree_sub_le _ _).trans (max_le hdeg_lin ((natDegree_C_mul_le _ _).trans hdeg_Btail))
  have hdeg_Rlow_lt : R_low.degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]
    by_cases hR0 : R_low = 0
    · rw [hR0, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      omega
  have hdiv_mod := div_modByMonic_unique Q_AB R_low hP ⟨hrel, hdeg_Rlow_lt⟩
  exact ⟨hrel, hdiv_mod.1, hdiv_mod.2, hrel2⟩

/-- **General-Degree Leading-Index Elimination of `(a₀, b₀)` and Formula for `4 a_{g-1} b_{g-1} r N`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}`, let `E_{AB} = P * Q_{AB} - A_tail * B_tail`
(which depends only on `a₁, …, a_{g-1}` and `b₁, …, b_{g-1}`), `S_{g-1} = E_{AB}.coeff (g - 1)`,
`S₁ = E_{AB}.coeff 1`, `w₀ = a_{g-1} b₀ - b_{g-1} a₀`, and `w₁ = a_{g-1} b₁ - b_{g-1} a₁`. Then:
1. `a₀ b₀ + r N = E_{AB}.coeff 0`,
2. `a₀ b₁ + b₀ a₁ - r = S₁`,
3. For every `2 ≤ k < g`, `a₀ b_k + b₀ a_k = E_{AB}.coeff k`,
4. `2 b_{g-1} a₀ = S_{g-1} - w₀` and `2 a_{g-1} b₀ = S_{g-1} + w₀`,
5. `4 a_{g-1} b_{g-1} (r N) = 4 a_{g-1} b_{g-1} (E_{AB}.coeff 0) - S_{g-1}^2 + w₀^2`,
6. `w₁ w₀ = (a_{g-1} b₁ + b_{g-1} a₁) S_{g-1} - 2 a_{g-1} b_{g-1} (S₁ + r)`. -/
theorem poly_quotient_tail_coeff_and_leading_cramer {P : ℤ[X]} (hP : P.Monic)
    (hdeg : 3 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let i₀ : Fin P.natDegree := ⟨0, by omega⟩
    let i₁ : Fin P.natDegree := ⟨1, by omega⟩
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let A_tail : ℤ[X] := A - C (a i₀)
    let B_tail : ℤ[X] := B - C (b i₀)
    let E_AB : ℤ[X] := P * Q_AB - A_tail * B_tail
    let S_last : ℤ := E_AB.coeff (P.natDegree - 1)
    let S₁ : ℤ := E_AB.coeff 1
    let w₀ : ℤ := a i_last * b i₀ - b i_last * a i₀
    let w₁ : ℤ := a i_last * b i₁ - b i_last * a i₁
    a i₀ * b i₀ + r * N = E_AB.coeff 0 ∧
    a i₀ * b i₁ + b i₀ * a i₁ - r = S₁ ∧
    (∀ (k : ℕ) (_hk2 : 2 ≤ k) (hk : k < P.natDegree),
      a i₀ * b ⟨k, hk⟩ + b i₀ * a ⟨k, hk⟩ = E_AB.coeff k) ∧
    a i₀ * b i_last + b i₀ * a i_last = S_last ∧
    2 * b i_last * a i₀ = S_last - w₀ ∧
    2 * a i_last * b i₀ = S_last + w₀ ∧
    4 * a i_last * b i_last * (r * N) =
      4 * a i_last * b i_last * E_AB.coeff 0 - S_last ^ 2 + w₀ ^ 2 ∧
    w₁ * w₀ = (a i_last * b i₁ + b i_last * a i₁) * S_last -
      2 * a i_last * b i_last * (S₁ + r) := by
  intro i₀ i₁ i_last A B A_tail B_tail E_AB S_last S₁ w₀ w₁
  have hdecomp := (poly_quotient_eq_tail_divByMonic_and_modByMonic hP (by omega) N r a b Q_AB hQ_AB).2.2.2
  change C (a i₀) * B_tail + C (b i₀) * A_tail + C (a i₀ * b i₀) - C r * (X - C N) = E_AB at hdecomp
  have hcoeff_A : ∀ k : ℕ, A.coeff k = if hk : k < P.natDegree then a ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [A]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_B : ∀ k : ℕ, B.coeff k = if hk : k < P.natDegree then b ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hlt0 : 0 < P.natDegree := by omega
  have hlt1 : 1 < P.natDegree := by omega
  have hAtail0 : A_tail.coeff 0 = 0 := by
    dsimp [A_tail]
    rw [coeff_sub, hcoeff_A 0, dif_pos hlt0, coeff_C_zero, sub_self]
  have hBtail0 : B_tail.coeff 0 = 0 := by
    dsimp [B_tail]
    rw [coeff_sub, hcoeff_B 0, dif_pos hlt0, coeff_C_zero, sub_self]
  have hAtail_pos : ∀ (k : ℕ) (hk0 : k ≠ 0) (hk : k < P.natDegree), A_tail.coeff k = a ⟨k, hk⟩ := by
    intro k hk0 hk
    dsimp [A_tail]
    rw [coeff_sub, hcoeff_A k, dif_pos hk, Polynomial.coeff_C_of_ne_zero hk0, sub_zero]
  have hBtail_pos : ∀ (k : ℕ) (hk0 : k ≠ 0) (hk : k < P.natDegree), B_tail.coeff k = b ⟨k, hk⟩ := by
    intro k hk0 hk
    dsimp [B_tail]
    rw [coeff_sub, hcoeff_B k, dif_pos hk, Polynomial.coeff_C_of_ne_zero hk0, sub_zero]
  have heq0 : a i₀ * b i₀ + r * N = E_AB.coeff 0 := by
    have h0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hdecomp
    rw [coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hAtail0, hBtail0,
      mul_zero, mul_zero, add_zero, zero_add, coeff_C_zero,
      mul_sub, coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, zero_sub,
       ← C_mul, coeff_C_zero, sub_neg_eq_add] at h0
    exact h0
  have heq1 : a i₀ * b i₁ + b i₀ * a i₁ - r = S₁ := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hdecomp
    dsimp [S₁] at h1 ⊢
    rw [coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
      hAtail_pos 1 (by decide) hlt1, hBtail_pos 1 (by decide) hlt1,
      Polynomial.coeff_C_of_ne_zero (by decide), add_zero,
      mul_sub, coeff_sub, coeff_C_mul, coeff_X_one, mul_one,
      ← C_mul, Polynomial.coeff_C_of_ne_zero (by decide), sub_zero] at h1
    exact h1
  have heqk : ∀ (k : ℕ) (_hk2 : 2 ≤ k) (hk : k < P.natDegree),
      a i₀ * b ⟨k, hk⟩ + b i₀ * a ⟨k, hk⟩ = E_AB.coeff k := by
    intro k hk2 hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : (1 : ℕ) ≠ k := by omega
    have hk_eq := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hdecomp
    rw [coeff_sub, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
      hAtail_pos k hk0 hk, hBtail_pos k hk0 hk,
      Polynomial.coeff_C_of_ne_zero hk0, add_zero,
      mul_sub, coeff_sub, coeff_C_mul, coeff_X, if_neg hk1, mul_zero,
      ← C_mul, Polynomial.coeff_C_of_ne_zero hk0, sub_zero, sub_zero] at hk_eq
    exact hk_eq
  have heq_last : a i₀ * b i_last + b i₀ * a i_last = S_last :=
    heqk (P.natDegree - 1) (by omega) (by omega)
  have ha0 : 2 * b i_last * a i₀ = S_last - w₀ := by
    dsimp [w₀]
    linear_combination heq_last
  have hb0 : 2 * a i_last * b i₀ = S_last + w₀ := by
    dsimp [w₀]
    linear_combination heq_last
  have hrN : 4 * a i_last * b i_last * (r * N) =
      4 * a i_last * b i_last * E_AB.coeff 0 - S_last ^ 2 + w₀ ^ 2 := by
    dsimp [w₀]
    linear_combination 4 * a i_last * b i_last * heq0 - (S_last + w₀) * ha0 -
      (2 * b i_last * a i₀) * hb0
  have hw1w0 : w₁ * w₀ = (a i_last * b i₁ + b i_last * a i₁) * S_last -
      2 * a i_last * b i_last * (S₁ + r) := by
    dsimp [w₁, w₀]
    linear_combination (a i_last * b i₁ + b i_last * a i₁) * heq_last -
      2 * a i_last * b i_last * heq1
  exact ⟨heq0, heq1, heqk, heq_last, ha0, hb0, hrN, hw1w0⟩

/-- **Scaled Primal-Dual Polynomial System `(U_A, U_B)` and Uniform Coefficient Bounds**:
For any polynomial `P : ℤ[X]` of degree `g ≥ 2` and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}`, define the leading-scaled primal and dual polynomials
`U_A = C (b_{g-1}) * A` and `U_B = C (a_{g-1}) * B`, and let `q_lead = a_{g-1} * b_{g-1}`.
If `∀ i j, |a i * b j| ≤ K` (`K ≥ 0`), then:
1. Every coefficient of `U_A` and `U_B` is uniformly bounded by `K`:
   `∀ m : ℕ, |U_A.coeff m| ≤ K ∧ |U_B.coeff m| ≤ K`,
2. `U_A` and `U_B` share the common leading coefficient `q_lead`:
   `U_A.coeff (g - 1) = q_lead ∧ U_B.coeff (g - 1) = q_lead`,
3. `U_A - U_B = - W_{AB}` where `W_{AB} = C (a_{g-1}) * B - C (b_{g-1}) * A` has degree `≤ g - 2`,
4. `U_A * U_B - C (q_lead * r) * (X - C N) = P * (C q_lead * Q_{AB})`,
5. For every `i : Fin P.natDegree`, `U_A.coeff i = b_{g-1} * a i` and `U_B.coeff i = a_{g-1} * b i`. -/
theorem scaled_primal_dual_poly_system {P : ℤ[X]}
    (hdeg : 2 ≤ P.natDegree) (N r K : ℤ) (hK : 0 ≤ K)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hab_bound : ∀ i j : Fin P.natDegree, |a i * b j| ≤ K)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let U_A : ℤ[X] := C (b i_last) * A
    let U_B : ℤ[X] := C (a i_last) * B
    let q_lead : ℤ := a i_last * b i_last
    (∀ i : Fin P.natDegree, U_A.coeff (i : ℕ) = b i_last * a i ∧ U_B.coeff (i : ℕ) = a i_last * b i) ∧
    (∀ m : ℕ, |U_A.coeff m| ≤ K ∧ |U_B.coeff m| ≤ K) ∧
    U_A.coeff (P.natDegree - 1) = q_lead ∧
    U_B.coeff (P.natDegree - 1) = q_lead ∧
    U_A * U_B - C (q_lead * r) * (X - C N) = P * (C q_lead * Q_AB) := by
  intro i_last A B U_A U_B q_lead
  have hcoeff_A : ∀ k : ℕ, A.coeff k = if hk : k < P.natDegree then a ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [A]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_B : ∀ k : ℕ, B.coeff k = if hk : k < P.natDegree then b ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hUA_B_fin : ∀ i : Fin P.natDegree,
      U_A.coeff (i : ℕ) = b i_last * a i ∧ U_B.coeff (i : ℕ) = a i_last * b i := by
    intro i
    dsimp [U_A, U_B]
    rw [coeff_C_mul, coeff_C_mul, hcoeff_A (i : ℕ), hcoeff_B (i : ℕ), dif_pos i.isLt, dif_pos i.isLt]
    exact ⟨rfl, rfl⟩
  have hbound : ∀ m : ℕ, |U_A.coeff m| ≤ K ∧ |U_B.coeff m| ≤ K := by
    intro m
    by_cases hm : m < P.natDegree
    · obtain ⟨h1, h2⟩ := hUA_B_fin ⟨m, hm⟩
      rw [h1, h2, mul_comm (b i_last) (a ⟨m, hm⟩)]
      exact ⟨hab_bound ⟨m, hm⟩ i_last, hab_bound i_last ⟨m, hm⟩⟩
    · dsimp [U_A, U_B]
      rw [coeff_C_mul, coeff_C_mul, hcoeff_A m, hcoeff_B m, dif_neg hm, dif_neg hm,
        mul_zero, mul_zero, abs_zero]
      exact ⟨hK, hK⟩
  have hlead_A : U_A.coeff (P.natDegree - 1) = q_lead := by
    have h1 := (hUA_B_fin i_last).1
    dsimp [i_last, q_lead] at h1 ⊢
    linarith
  have hlead_B : U_B.coeff (P.natDegree - 1) = q_lead := by
    have h2 := (hUA_B_fin i_last).2
    dsimp [i_last, q_lead] at h2 ⊢
    exact h2
  have hsys : U_A * U_B - C (q_lead * r) * (X - C N) = P * (C q_lead * Q_AB) := by
    dsimp [U_A, U_B, q_lead]
    have hAB : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
    rw [C_mul, C_mul]
    linear_combination C (a i_last) * C (b i_last) * hAB
  exact ⟨hUA_B_fin, hbound, hlead_A, hlead_B, hsys⟩

/-- **Euclidean Remainder of `U_A * U_B` Modulo `P` and Uniqueness of `(r, N)` from `(U_A, U_B)`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}`, the scaled polynomials `U_A = C (b_{g-1}) * A` and
`U_B = C (a_{g-1}) * B` with `q_lead = a_{g-1} * b_{g-1}` satisfy:
1. `(U_A * U_B) /ₘ P = C q_lead * Q_{AB}`,
2. `(U_A * U_B) %ₘ P = C (q_lead * r) * (X - C N)`,
3. `((U_A * U_B) %ₘ P).coeff 1 = q_lead * r`,
4. `((U_A * U_B) %ₘ P).coeff 0 = - (q_lead * r * N)`,
5. For every `k ≥ 2`, `((U_A * U_B) %ₘ P).coeff k = 0`. -/
theorem scaled_primal_dual_modByMonic_eq {P : ℤ[X]} (hP : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let U_A : ℤ[X] := C (b i_last) * A
    let U_B : ℤ[X] := C (a i_last) * B
    let q_lead : ℤ := a i_last * b i_last
    (U_A * U_B) /ₘ P = C q_lead * Q_AB ∧
    (U_A * U_B) %ₘ P = C (q_lead * r) * (X - C N) ∧
    ((U_A * U_B) %ₘ P).coeff 1 = q_lead * r ∧
    ((U_A * U_B) %ₘ P).coeff 0 = - (q_lead * r * N) ∧
    (∀ k : ℕ, 2 ≤ k → ((U_A * U_B) %ₘ P).coeff k = 0) := by
  intro i_last A B U_A U_B q_lead
  let R_lin : ℤ[X] := C (q_lead * r) * (X - C N)
  have hrel : R_lin + P * (C q_lead * Q_AB) = U_A * U_B := by
    dsimp [R_lin, U_A, U_B, q_lead]
    have hAB : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
    rw [C_mul, C_mul]
    linear_combination - C (a i_last) * C (b i_last) * hAB
  have hdeg_Rlin_nat : R_lin.natDegree ≤ 1 := by
    dsimp [R_lin]
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_X, natDegree_C]
    omega
  have hdeg_Rlin_lt : R_lin.degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]
    by_cases hR0 : R_lin = 0
    · rw [hR0, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      omega
  have hdiv_mod := div_modByMonic_unique (C q_lead * Q_AB) R_lin hP ⟨hrel, hdeg_Rlin_lt⟩
  have hmod_eq : (U_A * U_B) %ₘ P = C (q_lead * r) * (X - C N) := hdiv_mod.2
  refine ⟨hdiv_mod.1, hmod_eq, ?_, ?_, ?_⟩
  · rw [hmod_eq, mul_sub, coeff_sub, coeff_C_mul, coeff_X_one, mul_one,
      ← C_mul, Polynomial.coeff_C_of_ne_zero (by decide), sub_zero]
  · rw [hmod_eq, mul_sub, coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero,
      ← C_mul, coeff_C_zero, zero_sub]
  · intro k hk
    have hk1 : (1 : ℕ) ≠ k := by omega
    have hk0 : k ≠ 0 := by omega
    rw [hmod_eq, mul_sub, coeff_sub, coeff_C_mul, coeff_X, if_neg hk1, mul_zero,
      ← C_mul, Polynomial.coeff_C_of_ne_zero hk0, sub_self]

/-- **Common Divisors of Primal and Dual Coordinate Vectors Divide `r` and `r * N`**:
In any bilinear root factorization `x * β = r • (θ - N)` in `AdjoinRoot P` (with `P` monic of
degree `g ≥ 2`), if `k_a : ℤ` divides `a i` for all `i` and `k_b : ℤ` divides `b j` for all `j`,
then `k_a * k_b` divides both `r` and `r * N`. -/
theorem common_divisor_primal_dual_dvd_r {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (N r k_a k_b : ℤ)
    (a b : Fin P.natDegree → ℤ)
    (hka : ∀ i : Fin P.natDegree, k_a ∣ a i)
    (hkb : ∀ j : Fin P.natDegree, k_b ∣ b j)
    (hmul : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) :
    k_a * k_b ∣ r ∧ k_a * k_b ∣ r * N := by
  choose a' ha' using hka
  choose b' hb' using hkb
  let pb := AdjoinRoot.powerBasis' hmonic
  let x' : AdjoinRoot P := ∑ i : Fin P.natDegree, a' i • (AdjoinRoot.root P) ^ (i : ℕ)
  let β' : AdjoinRoot P := ∑ i : Fin P.natDegree, b' i • (AdjoinRoot.root P) ^ (i : ℕ)
  have hx_eq : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = k_a • x' := by
    dsimp [x']
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [← mul_smul, ← ha' i]
  have hβ_eq : (∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)) = k_b • β' := by
    dsimp [β']
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [← mul_smul, ← hb' i]
  have hprod_eq : (k_a * k_b) • (x' * β') =
      r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
    calc (k_a * k_b) • (x' * β')
        = (k_a • x') * (k_b • β') := by rw [smul_mul_smul_comm]
      _ = r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
          rw [← hx_eq, ← hβ_eq, hmul]
  let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
  let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
  have hroot_eq : AdjoinRoot.root P = pb.basis i₁ := by
    rw [pb.basis_eq_pow]; simp [i₁]; rfl
  have hN_eq : algebraMap ℤ (AdjoinRoot P) N = N • pb.basis i₀ := by
    rw [pb.basis_eq_pow]; simp [i₀, Algebra.smul_def]
  have h1 := congr_fun (congr_arg pb.basis.equivFun hprod_eq) i₁
  have h0 := congr_fun (congr_arg pb.basis.equivFun hprod_eq) i₀
  have h10 : i₁ ≠ i₀ := by intro h; have : (1 : ℕ) = 0 := congr_arg Fin.val h; omega
  have h01 : i₀ ≠ i₁ := h10.symm
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hroot_eq, hN_eq, map_smul, map_sub, map_smul,
    Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    pb.basis.equivFun_self, pb.basis.equivFun_self, if_pos rfl, if_neg h01] at h1
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hroot_eq, hN_eq, map_smul, map_sub, map_smul,
    Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    pb.basis.equivFun_self, pb.basis.equivFun_self, if_neg h10, if_pos rfl] at h0
  refine ⟨⟨pb.basis.equivFun (x' * β') i₁, by linarith⟩,
    ⟨- pb.basis.equivFun (x' * β') i₀, by linarith⟩⟩

/-- **Uniqueness of `(r, N, Q_{AB})` from `(U_A, U_B)` and of `(a, b, d)` from `b_{g-1}`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2`, if two quotient systems
`(d₁, N₁, r₁, a₁, b₁, Q₁)` and `(d₂, N₂, r₂, a₂, b₂, Q₂)` produce the same scaled polynomials
`U_A = C (b₁ (g - 1)) * A₁ = C (b₂ (g - 1)) * A₂` and
`U_B = C (a₁ (g - 1)) * B₁ = C (a₂ (g - 1)) * B₂` with `a₁ (g - 1) ≠ 0`, `b₁ (g - 1) ≠ 0`, and
`r₁ ≠ 0`, then:
1. `r₁ = r₂`, `N₁ = N₂`, and `Q₁ = Q₂` (uniquely determined by `(U_A, U_B)` alone),
2. If in addition `b₁ (g - 1) = b₂ (g - 1)`, then `a₁ = a₂`, `b₁ = b₂`, and `d₁ = d₂`. -/
theorem unique_r_N_a_b_d_of_scaled_primal_dual_poly {P : ℤ[X]} (hP : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (d₁ d₂ : ℕ) (N₁ N₂ r₁ r₂ : ℤ)
    (a₁ a₂ b₁ b₂ : Fin P.natDegree → ℤ) (Q₁ Q₂ : ℤ[X])
    (ha₁_ne : a₁ ⟨P.natDegree - 1, by omega⟩ ≠ 0)
    (hb₁_ne : b₁ ⟨P.natDegree - 1, by omega⟩ ≠ 0)
    (hr₁_ne : r₁ ≠ 0)
    (hQ₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q₁)
    (hQ₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a₁ i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a₂ i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₂ : ℤ) * r₂)
    (hUA_eq : C (b₁ ⟨P.natDegree - 1, by omega⟩) * (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) =
      C (b₂ ⟨P.natDegree - 1, by omega⟩) * (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)))
    (hUB_eq : C (a₁ ⟨P.natDegree - 1, by omega⟩) * (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) =
      C (a₂ ⟨P.natDegree - 1, by omega⟩) * (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ))) :
    r₁ = r₂ ∧ N₁ = N₂ ∧ Q₁ = Q₂ ∧
    (b₁ ⟨P.natDegree - 1, by omega⟩ = b₂ ⟨P.natDegree - 1, by omega⟩ →
      a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂) := by
  let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
  have hmod₁ := scaled_primal_dual_modByMonic_eq hP hdeg N₁ r₁ a₁ b₁ Q₁ hQ₁
  have hmod₂ := scaled_primal_dual_modByMonic_eq hP hdeg N₂ r₂ a₂ b₂ Q₂ hQ₂
  let A₁ : ℤ[X] := ∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)
  let B₁ : ℤ[X] := ∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)
  let A₂ : ℤ[X] := ∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)
  let B₂ : ℤ[X] := ∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)
  have hcoeff_A₁ : ∀ i : Fin P.natDegree, (C (b₁ i_last) * A₁).coeff (i : ℕ) = b₁ i_last * a₁ i := by
    intro i
    dsimp [A₁]
    rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hcoeff_A₂ : ∀ i : Fin P.natDegree, (C (b₂ i_last) * A₂).coeff (i : ℕ) = b₂ i_last * a₂ i := by
    intro i
    dsimp [A₂]
    rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hcoeff_B₁ : ∀ i : Fin P.natDegree, (C (a₁ i_last) * B₁).coeff (i : ℕ) = a₁ i_last * b₁ i := by
    intro i
    dsimp [B₁]
    rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hcoeff_B₂ : ∀ i : Fin P.natDegree, (C (a₂ i_last) * B₂).coeff (i : ℕ) = a₂ i_last * b₂ i := by
    intro i
    dsimp [B₂]
    rw [coeff_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
    · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
  have hq_eq : a₁ i_last * b₁ i_last = a₂ i_last * b₂ i_last := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff (i_last : ℕ)) hUB_eq
    change (C (a₁ i_last) * B₁).coeff (i_last : ℕ) = (C (a₂ i_last) * B₂).coeff (i_last : ℕ) at h1
    rw [hcoeff_B₁ i_last, hcoeff_B₂ i_last] at h1
    exact h1
  let q_lead : ℤ := a₁ i_last * b₁ i_last
  have hq_ne : q_lead ≠ 0 := mul_ne_zero ha₁_ne hb₁_ne
  have hprod_eq : (C (b₁ i_last) * A₁) * (C (a₁ i_last) * B₁) =
      (C (b₂ i_last) * A₂) * (C (a₂ i_last) * B₂) := by
    rw [hUA_eq, hUB_eq]
  have hr_eq : r₁ = r₂ := by
    have hc1 := hmod₁.2.2.1
    have hc2 := hmod₂.2.2.1
    change (((C (b₁ i_last) * A₁) * (C (a₁ i_last) * B₁)) %ₘ P).coeff 1 = q_lead * r₁ at hc1
    change (((C (b₂ i_last) * A₂) * (C (a₂ i_last) * B₂)) %ₘ P).coeff 1 =
      (a₂ i_last * b₂ i_last) * r₂ at hc2
    rw [hprod_eq] at hc1
    rw [← hq_eq] at hc2
    exact mul_left_cancel₀ hq_ne (hc1.symm.trans hc2)
  subst hr_eq
  have hN_eq : N₁ = N₂ := by
    have hc0_1 := hmod₁.2.2.2.1
    have hc0_2 := hmod₂.2.2.2.1
    change (((C (b₁ i_last) * A₁) * (C (a₁ i_last) * B₁)) %ₘ P).coeff 0 = - (q_lead * r₁ * N₁) at hc0_1
    change (((C (b₂ i_last) * A₂) * (C (a₂ i_last) * B₂)) %ₘ P).coeff 0 =
      - ((a₂ i_last * b₂ i_last) * r₁ * N₂) at hc0_2
    rw [hprod_eq] at hc0_1
    rw [← hq_eq] at hc0_2
    have hmul_eq : (q_lead * r₁) * N₁ = (q_lead * r₁) * N₂ := by linarith
    exact mul_left_cancel₀ (mul_ne_zero hq_ne hr₁_ne) hmul_eq
  subst hN_eq
  have hQ_eq : Q₁ = Q₂ := by
    have hd1 := hmod₁.1
    have hd2 := hmod₂.1
    change ((C (b₁ i_last) * A₁) * (C (a₁ i_last) * B₁)) /ₘ P = C q_lead * Q₁ at hd1
    change ((C (b₂ i_last) * A₂) * (C (a₂ i_last) * B₂)) /ₘ P = C (a₂ i_last * b₂ i_last) * Q₂ at hd2
    rw [hprod_eq] at hd1
    rw [← hq_eq] at hd2
    have hC_eq : C q_lead * Q₁ = C q_lead * Q₂ := hd1.symm.trans hd2
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hC_eq
    rw [coeff_C_mul, coeff_C_mul] at hk
    exact mul_left_cancel₀ hq_ne hk
  refine ⟨rfl, rfl, hQ_eq, fun hb_last_eq ↦ ?_⟩
  have ha_last_eq : a₁ i_last = a₂ i_last := by
    have hq_eq' : a₁ i_last * b₁ i_last = a₂ i_last * b₁ i_last := by
      rw [hb_last_eq] at hq_eq ⊢
      exact hq_eq
    exact mul_right_cancel₀ hb₁_ne hq_eq'
  have ha_eq : a₁ = a₂ := by
    ext i
    have hi := congr_arg (fun p : ℤ[X] ↦ p.coeff (i : ℕ)) hUA_eq
    change (C (b₁ i_last) * A₁).coeff (i : ℕ) = (C (b₂ i_last) * A₂).coeff (i : ℕ) at hi
    rw [hcoeff_A₁ i, hcoeff_A₂ i, ← hb_last_eq] at hi
    exact mul_left_cancel₀ hb₁_ne hi
  have hb_eq : b₁ = b₂ := by
    ext i
    have hi := congr_arg (fun p : ℤ[X] ↦ p.coeff (i : ℕ)) hUB_eq
    change (C (a₁ i_last) * B₁).coeff (i : ℕ) = (C (a₂ i_last) * B₂).coeff (i : ℕ) at hi
    rw [hcoeff_B₁ i, hcoeff_B₂ i, ← ha_last_eq] at hi
    exact mul_left_cancel₀ ha₁_ne hi
  subst ha_eq
  have hd_eq : d₁ = d₂ := by
    have hmul_d : (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₁ := hnorm₁.symm.trans hnorm₂
    exact Int.ofNat.inj (mul_right_cancel₀ hr₁_ne hmul_d)
  exact ⟨rfl, hb_eq, hd_eq⟩

/-- **Horner-Padé `2 × 2` Determinant Reduction to Degree `≤ g - 2`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}` with `q_lead = a_{g-1} * b_{g-1} ≠ 0`, define the four
polynomials `Q_{AB}, R_{AB}, R_{BA}, T_{AB} : ℤ[X]` by:
- `R_{AB} = C (b_{g-1}) * A - (X + C (P.coeff (g - 1))) * Q_{AB}`,
- `R_{BA} = C (a_{g-1}) * B - (X + C (P.coeff (g - 1))) * Q_{AB}`,
- `T_{AB} = C q_lead * P - (X + C (P.coeff (g - 1))) ^ 2 * Q_{AB} - (X + C (P.coeff (g - 1))) * (R_{AB} + R_{BA})`.
Then all four polynomials `Q_{AB}, R_{AB}, R_{BA}, T_{AB}` have degree `≤ g - 2`, their leading
(`X^{g-2}`) coefficient matrix is the rank-1 outer product
`[[a_{g-1} b_{g-1}, -a_{g-1} b_{g-2}], [-b_{g-1} a_{g-2}, a_{g-2} b_{g-2}]]`, and their `2 × 2`
determinant is the linear polynomial `- C (q_lead * r) * (X - C N)`:
1. `Q_{AB} * T_{AB} - R_{AB} * R_{BA} = - (C (q_lead * r) * (X - C N))`,
2. `Q_{AB}.eval N * T_{AB}.eval N = R_{AB}.eval N * R_{BA}.eval N`,
3. `R_{BA}.natDegree ≤ g - 2` and `R_{BA}.coeff (g - 2) = - (b_{g-1} * a_{g-2})`,
4. `T_{AB}.natDegree ≤ g - 2` and `T_{AB}.coeff (g - 2) = a_{g-2} * b_{g-2}`. -/
theorem horner_pade_two_by_two_det_identity {P : ℤ[X]} (hP : P.Monic)
    (hdeg : 3 ≤ P.natDegree) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (ha_ne : a ⟨P.natDegree - 1, by omega⟩ ≠ 0)
    (hb_ne : b ⟨P.natDegree - 1, by omega⟩ ≠ 0)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let i_penult : Fin P.natDegree := ⟨P.natDegree - 2, by omega⟩
    let q_lead : ℤ := a i_last * b i_last
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let L₁ : ℤ[X] := X + C (P.coeff (P.natDegree - 1))
    let R_AB : ℤ[X] := C (b i_last) * A - L₁ * Q_AB
    let R_BA : ℤ[X] := C (a i_last) * B - L₁ * Q_AB
    let T_AB : ℤ[X] := C q_lead * P - L₁ ^ 2 * Q_AB - L₁ * (R_AB + R_BA)
    Q_AB * T_AB - R_AB * R_BA = - (C (q_lead * r) * (X - C N)) ∧
    Q_AB.eval N * T_AB.eval N = R_AB.eval N * R_BA.eval N ∧
    R_BA.natDegree ≤ P.natDegree - 2 ∧
    R_BA.coeff (P.natDegree - 2) = - (b i_last * a i_penult) ∧
    T_AB.natDegree ≤ P.natDegree - 2 ∧
    T_AB.coeff (P.natDegree - 2) = a i_penult * b i_penult := by
  intro i_last i_penult q_lead A B L₁ R_AB R_BA T_AB
  have hQ_BA : B * A - C r * (X - C N) = P * Q_AB := by
    rw [mul_comm B A]
    exact hQ_AB
  have hprimal := poly_quotient_natDegree_and_leading_coeff hP (by omega) N r a b Q_AB hQ_AB
  have hprimal_sub := poly_quotient_subleading_coeff_and_horner_lead hP hdeg N r a b Q_AB hQ_AB
  have hdual := poly_quotient_natDegree_and_leading_coeff hP (by omega) N r b a Q_AB hQ_BA
  have hdual_sub := poly_quotient_subleading_coeff_and_horner_lead hP hdeg N r b a Q_AB hQ_BA
  have hdeg_Q : Q_AB.natDegree ≤ P.natDegree - 2 := hprimal.1
  have hcoeff_Q : Q_AB.coeff (P.natDegree - 2) = q_lead := hprimal.2.2.1
  have hdeg_RAB : R_AB.natDegree ≤ P.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact hprimal.2.2.2.1 m (by omega)
  have hcoeff_RAB : R_AB.coeff (P.natDegree - 2) = - (a i_last * b i_penult) := by
    have h := hprimal_sub.2.1
    change R_AB.coeff (P.natDegree - 2) = - a i_last * b i_penult at h
    linarith
  have hdeg_RBA : R_BA.natDegree ≤ P.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact hdual.2.2.2.1 m (by omega)
  have hcoeff_RBA : R_BA.coeff (P.natDegree - 2) = - (b i_last * a i_penult) := by
    have h := hdual_sub.2.1
    change R_BA.coeff (P.natDegree - 2) = - b i_last * a i_penult at h
    linarith
  have hdet : Q_AB * T_AB - R_AB * R_BA = - (C (q_lead * r) * (X - C N)) := by
    dsimp [T_AB, R_AB, R_BA, q_lead]
    have hAB : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
    rw [C_mul, C_mul, C_mul]
    linear_combination - C (a i_last) * C (b i_last) * hAB
  have heval_N : Q_AB.eval N * T_AB.eval N = R_AB.eval N * R_BA.eval N := by
    have h1 := congr_arg (Polynomial.eval N) hdet
    simp only [eval_sub, eval_mul, eval_neg, eval_C, eval_X] at h1
    linarith
  have hq_ne : q_lead ≠ 0 := mul_ne_zero ha_ne hb_ne
  have hQT_eq : Q_AB * T_AB = R_AB * R_BA - C (q_lead * r) * (X - C N) := by
    linear_combination hdet
  have hdeg_RR : (R_AB * R_BA).natDegree ≤ (P.natDegree - 2) + (P.natDegree - 2) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_RAB hdeg_RBA)
  have hdeg_lin : (C (q_lead * r) * (X - C N)).natDegree ≤ (P.natDegree - 2) + (P.natDegree - 2) := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_X, natDegree_C]
    omega
  have hdeg_QT : (Q_AB * T_AB).natDegree ≤ (P.natDegree - 2) + (P.natDegree - 2) := by
    rw [hQT_eq]
    exact (natDegree_sub_le _ _).trans (max_le hdeg_RR hdeg_lin)
  have hQ_ne : Q_AB ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff_Q
    exact hq_ne hcoeff_Q.symm
  have hdeg_Q_eq : Q_AB.natDegree = P.natDegree - 2 := by
    refine le_antisymm hdeg_Q ?_
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_Q]; exact hq_ne)
  have hdeg_TAB : T_AB.natDegree ≤ P.natDegree - 2 := by
    by_cases hT0 : T_AB = 0
    · rw [hT0, natDegree_zero]
      exact Nat.zero_le _
    · have hmul_deg := Polynomial.natDegree_mul hQ_ne hT0
      omega
  have hcoeff_TAB : T_AB.coeff (P.natDegree - 2) = a i_penult * b i_penult := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 2) + (P.natDegree - 2))) hQT_eq
    have hLHS : (Q_AB * T_AB).coeff ((P.natDegree - 2) + (P.natDegree - 2)) =
        Q_AB.coeff (P.natDegree - 2) * T_AB.coeff (P.natDegree - 2) :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_Q hdeg_TAB
    have hRHS : (R_AB * R_BA).coeff ((P.natDegree - 2) + (P.natDegree - 2)) =
        R_AB.coeff (P.natDegree - 2) * R_BA.coeff (P.natDegree - 2) :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_RAB hdeg_RBA
    have h2 : (1 : ℕ) ≠ (P.natDegree - 2) + (P.natDegree - 2) := by omega
    have h3 : (P.natDegree - 2) + (P.natDegree - 2) ≠ 0 := by omega
    have hlin0 : (C (q_lead * r) * (X - C N)).coeff ((P.natDegree - 2) + (P.natDegree - 2)) = 0 := by
      rw [mul_sub, coeff_sub, coeff_C_mul, coeff_X, if_neg h2, mul_zero,
        ← C_mul, Polynomial.coeff_C_of_ne_zero h3, sub_self]
    have hRHS_sub : (R_AB * R_BA - C (q_lead * r) * (X - C N)).coeff
        ((P.natDegree - 2) + (P.natDegree - 2)) =
        R_AB.coeff (P.natDegree - 2) * R_BA.coeff (P.natDegree - 2) := by
      rw [coeff_sub, hRHS, hlin0, sub_zero]
    have h4 : q_lead * T_AB.coeff (P.natDegree - 2) = q_lead * (a i_penult * b i_penult) := by
      have h5 := (hLHS.symm.trans h1).trans hRHS_sub
      rw [hcoeff_Q, hcoeff_RAB, hcoeff_RBA] at h5
      dsimp [q_lead] at h5 ⊢
      linarith
    exact mul_left_cancel₀ hq_ne h4
  exact ⟨hdet, heval_N, hdeg_RBA, hcoeff_RBA, hdeg_TAB, hcoeff_TAB⟩

/-- **Universal Polynomial Syzygies for Linear Multipliers `V(X)` and Dual Polynomials `B(X)`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`, any `d ≥ 1`,
`x ≠ 0`, and any linear congruence `(d : ℤ) ∣ (u₀ + u₁ * N)` with quotient
`m_u = (u₀ + u₁ * N) / d`, the polynomial lifts `Y₀(X) = ∑ i, C (M.adjugate i 0) * X^i`,
`B(X) = ∑ i, C (b i) * X^i`, and `V(X) = ∑ i, C (v i) * X^i` satisfy in `ℤ[X]`:
1. `V - C u₁ * B = C m_u * Y₀`,
2. `C (d : ℤ) * B = (X - C N) * Y₀ - C (M.adjugate (g - 1) 0) * P`,
3. `C (d : ℤ) * V = (C u₀ + C u₁ * X) * Y₀ - C (u₁ * M.adjugate (g - 1) 0) * P`,
4. `(X - C N) * V - (C u₀ + C u₁ * X) * B = C (m_u * M.adjugate (g - 1) 0) * P`. -/
theorem linear_multiplier_poly_identities {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N u₀ u₁ : ℤ)
    (x : AdjoinRoot P) (hx : x ≠ 0) (b v : Fin P.natDegree → ℤ)
    (hu_dvd : (d : ℤ) ∣ (u₀ + u₁ * N))
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N)
    (hdv : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * v i = u₀ * M.adjugate i i₀ + u₁ * M.adjugate i i₁) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let m_u : ℤ := (u₀ + u₁ * N) / (d : ℤ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    V - C u₁ * B = C m_u * Y₀ ∧
    C (d : ℤ) * B = (X - C N) * Y₀ - C (M.adjugate i_last i₀) * P ∧
    C (d : ℤ) * V = (C u₀ + C u₁ * X) * Y₀ - C (u₁ * M.adjugate i_last i₀) * P ∧
    (X - C N) * V - (C u₀ + C u₁ * X) * B = C (m_u * M.adjugate i_last i₀) * P := by
  intro pb i₀ i_last M m_u Y₀ B V
  let s : Fin P.natDegree → ℤ :=
    fun i ↦ M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀
  have hY₀_eq : Y₀ = ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ) := rfl
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have h1 : V - C u₁ * B = C m_u * Y₀ := by
    ext k
    rw [hY₀_eq, coeff_sub, coeff_C_mul, coeff_C_mul, hcoeff_poly v k, hcoeff_poly b k,
      hcoeff_poly s k]
    split_ifs with hk
    · exact linear_multiplier_coord_sub_mul_dual_eq hmonic hdeg d hd N u₀ u₁ x b v hu_dvd hdb hdv ⟨k, hk⟩
    · ring
  have h2 : C (d : ℤ) * B = (X - C N) * Y₀ - C (M.adjugate i_last i₀) * P := by
    ext k
    have hs_last : M.adjugate i_last i₀ = s ⟨P.natDegree - 1, by omega⟩ := rfl
    rw [hs_last, coeff_C_mul, coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul,
      hcoeff_poly b k, hY₀_eq, hcoeff_poly s k]
    by_cases hk : k < P.natDegree
    · rw [dif_pos hk, dif_pos hk]
      have hdual_k := dual_coord_mul_eq hmonic hdeg d N x hx b hdb ⟨k, hk⟩
      change (d : ℤ) * b ⟨k, hk⟩ =
        (if hi : 1 ≤ k then s ⟨k - 1, by omega⟩ else 0) -
        s ⟨P.natDegree - 1, by omega⟩ * P.coeff k - s ⟨k, hk⟩ * N at hdual_k
      rw [hdual_k]
      by_cases hk1 : 1 ≤ k
      · rw [dif_pos hk1]
        have hX_Y₀ : (X * ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ)).coeff k =
            (∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ)).coeff (k - 1) := by
          have hk_add : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
          conv_lhs => rw [hk_add, coeff_X_mul]
        rw [hX_Y₀, hcoeff_poly s (k - 1), dif_pos (by omega)]
        ring
      · rw [dif_neg hk1]
        have hk0 : k = 0 := by omega
        have hX_0 : (X * ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ)).coeff k = 0 := by
          rw [hk0, coeff_X_mul_zero]
        rw [hX_0]
        ring
    · rw [dif_neg hk, dif_neg hk, mul_zero, mul_zero]
      have hX_Y₀ : (X * ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ)).coeff k =
          (∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ)).coeff (k - 1) := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
        conv_lhs => rw [hk1, coeff_X_mul]
      rw [hX_Y₀, hcoeff_poly s (k - 1)]
      rcases eq_or_lt_of_le (not_lt.mp hk) with hk_eq | hlt
      · subst hk_eq
        rw [dif_pos (by omega), Polynomial.coeff_natDegree, hmonic.leadingCoeff, mul_one]
        ring
      · rw [dif_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        ring
  have hdm_u : (d : ℤ) * m_u = u₀ + u₁ * N := Int.mul_ediv_cancel' hu_dvd
  have hC_dmu : C (d : ℤ) * C m_u = C u₀ + C u₁ * C N := by
    rw [← C_mul, hdm_u, C_add, C_mul]
  have h3 : C (d : ℤ) * V = (C u₀ + C u₁ * X) * Y₀ - C (u₁ * M.adjugate i_last i₀) * P := by
    rw [C_mul]
    linear_combination C (d : ℤ) * h1 + C u₁ * h2 + Y₀ * hC_dmu
  have h4_scaled : C (d : ℤ) * ((X - C N) * V - (C u₀ + C u₁ * X) * B) =
      C (d : ℤ) * (C (m_u * M.adjugate i_last i₀) * P) := by
    have h3' := h3
    rw [C_mul] at h3' ⊢
    linear_combination (X - C N) * h3' - (C u₀ + C u₁ * X) * h2 -
      C (M.adjugate i_last i₀) * P * hC_dmu
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have h4 : (X - C N) * V - (C u₀ + C u₁ * X) * B = C (m_u * M.adjugate i_last i₀) * P := by
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) h4_scaled
    rw [coeff_C_mul, coeff_C_mul] at hk
    exact mul_left_cancel₀ hd_ne hk
  exact ⟨h1, h2, h3, h4⟩

/-- **Universal Adjugate Quotient Polynomial `Q_{AY₀}` and `N, d`-Free Bézout Identity**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`, any `d ≥ 1`,
`x = ∑ i, a i • θ^i ≠ 0` with `Algebra.norm ℤ x = d * r`, and any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}` with `(d : ℤ) * b i = M.adjugate i 1 - M.adjugate i 0 * N`,
let `Y₀(X) = ∑ i, C (M.adjugate i 0) * X^i` and `Q_{AY₀} = (A * Y₀) /ₘ P` (both of which depend
only on `a` and are independent of `d, N, r, b`). Then:
1. `A * Y₀ - C ((d : ℤ) * r) = P * Q_{AY₀}` and `(A * Y₀) %ₘ P = C ((d : ℤ) * r)`,
2. `Q_{AY₀}.natDegree ≤ g - 2` and `Q_{AY₀}.coeff (g - 2) = a_{g-1} * M.adjugate (g - 1) 0`,
3. `C (d : ℤ) * Q_{AB} = (X - C N) * Q_{AY₀} - C (M.adjugate (g - 1) 0) * A`,
4. `B * Q_{AY₀} - Y₀ * Q_{AB} = C (r * M.adjugate (g - 1) 0)`. -/
theorem adjugate_quotient_bezout_identities {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)]
    (hdeg : 2 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    A * Y₀ - C ((d : ℤ) * r) = P * Q_AY₀ ∧
    (A * Y₀) %ₘ P = C ((d : ℤ) * r) ∧
    Q_AY₀.natDegree ≤ P.natDegree - 2 ∧
    Q_AY₀.coeff (P.natDegree - 2) = a ⟨P.natDegree - 1, by omega⟩ * M.adjugate i_last i₀ ∧
    C (d : ℤ) * Q_AB = (X - C N) * Q_AY₀ - C (M.adjugate i_last i₀) * A ∧
    B * Q_AY₀ - Y₀ * Q_AB = C (r * M.adjugate i_last i₀) := by
  intro pb x i₀ i_last M A B Y₀ Q_AY₀
  let y₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
  have hy₀_mul : x * y₀ = algebraMap ℤ (AdjoinRoot P) ((d : ℤ) * r) := by
    rw [← hnorm_x]
    exact mul_adjugate_powerBasis pb (by change 0 < P.natDegree; omega) x
  have hmk_A : AdjoinRoot.mk P A = x := by
    dsimp [A, x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hy₀_sum : y₀ = ∑ i : Fin P.natDegree, (M.adjugate i i₀) • (AdjoinRoot.root P) ^ (i : ℕ) := by
    refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₀)).trans ?_
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]; rfl
  have hmk_Y₀ : AdjoinRoot.mk P Y₀ = y₀ := by
    dsimp [Y₀]
    rw [hy₀_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_AY₀ : AdjoinRoot.mk P (A * Y₀ - C ((d : ℤ) * r)) = 0 := by
    rw [map_sub, map_mul, hmk_A, hmk_Y₀, AdjoinRoot.mk_C]
    exact sub_eq_zero.mpr hy₀_mul
  rcases AdjoinRoot.mk_eq_zero.mp hmk_AY₀ with ⟨Q₀, hQ₀⟩
  have hrel_Q₀ : C ((d : ℤ) * r) + P * Q₀ = A * Y₀ := by
    linear_combination -hQ₀
  have hdeg_C_lt : (C ((d : ℤ) * r)).degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero]
    refine lt_of_le_of_lt (degree_C_le) ?_
    exact_mod_cast (by omega : 0 < P.natDegree)
  have hdiv_mod := div_modByMonic_unique Q₀ (C ((d : ℤ) * r)) hmonic ⟨hrel_Q₀, hdeg_C_lt⟩
  have hQ₀_eq : Q_AY₀ = Q₀ := hdiv_mod.1
  have hAY₀_eq : A * Y₀ - C ((d : ℤ) * r) = P * Q_AY₀ := by
    rw [hQ₀_eq]; exact hQ₀
  have hmod_AY₀ : (A * Y₀) %ₘ P = C ((d : ℤ) * r) := hdiv_mod.2
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  let s : Fin P.natDegree → ℤ :=
    fun i ↦ M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀
  have hY₀_s : Y₀ = ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ) := rfl
  have hdeg_A : A.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [A]
    rw [hcoeff_poly a m, dif_neg (by omega)]
  have hdeg_Y₀ : Y₀.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hY₀_s, hcoeff_poly s m, dif_neg (by omega)]
  have hdeg_AY₀ : (A * Y₀).natDegree ≤ (P.natDegree - 1) + (P.natDegree - 1) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_A hdeg_Y₀)
  have hdeg_QAY₀ : Q_AY₀.natDegree ≤ P.natDegree - 2 := by
    dsimp [Q_AY₀]
    rw [Polynomial.natDegree_divByMonic (A * Y₀) hmonic]
    omega
  have hcoeff_QAY₀ : Q_AY₀.coeff (P.natDegree - 2) =
      a ⟨P.natDegree - 1, by omega⟩ * M.adjugate i_last i₀ := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 1) + (P.natDegree - 1))) hAY₀_eq
    have hLHS : (A * Y₀).coeff ((P.natDegree - 1) + (P.natDegree - 1)) =
        A.coeff (P.natDegree - 1) * Y₀.coeff (P.natDegree - 1) :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_A hdeg_Y₀
    have h_idx : (P.natDegree - 1) + (P.natDegree - 1) = P.natDegree + (P.natDegree - 2) := by omega
    have hRHS : (P * Q_AY₀).coeff ((P.natDegree - 1) + (P.natDegree - 1)) =
        P.coeff P.natDegree * Q_AY₀.coeff (P.natDegree - 2) := by
      rw [h_idx]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) hdeg_QAY₀
    have h_ne0 : (P.natDegree - 1) + (P.natDegree - 1) ≠ 0 := by omega
    rw [coeff_sub, hLHS, Polynomial.coeff_C_of_ne_zero h_ne0, sub_zero, hRHS,
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul] at h1
    have hA_last : A.coeff (P.natDegree - 1) = a ⟨P.natDegree - 1, by omega⟩ := by
      dsimp [A]; rw [hcoeff_poly a (P.natDegree - 1), dif_pos (by omega)]
    have hY₀_last : Y₀.coeff (P.natDegree - 1) = M.adjugate i_last i₀ := by
      rw [hY₀_s, hcoeff_poly s (P.natDegree - 1), dif_pos (by omega)]
    rw [hA_last, hY₀_last] at h1
    exact h1.symm
  have hdB : C (d : ℤ) * B = (X - C N) * Y₀ - C (M.adjugate i_last i₀) * P := by
    have hlin := linear_multiplier_poly_identities hmonic hdeg d hd N 0 0 x hx b (fun _ ↦ 0)
      (by simp) hdb (fun _ ↦ by simp)
    exact hlin.2.1
  have hAB : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
  have hd_QAB_mul_P : P * (C (d : ℤ) * Q_AB) =
      P * ((X - C N) * Q_AY₀ - C (M.adjugate i_last i₀) * A) := by
    rw [C_mul] at hAY₀_eq
    linear_combination - C (d : ℤ) * hAB + A * hdB + (X - C N) * hAY₀_eq
  have hd_QAB : C (d : ℤ) * Q_AB = (X - C N) * Q_AY₀ - C (M.adjugate i_last i₀) * A :=
    mul_left_cancel₀ hmonic.ne_zero hd_QAB_mul_P
  have hbezout_mul_P : P * (B * Q_AY₀ - Y₀ * Q_AB) = P * C (r * M.adjugate i_last i₀) := by
    rw [C_mul] at hAY₀_eq ⊢
    linear_combination - B * hAY₀_eq + Y₀ * hAB - C r * hdB
  have hbezout : B * Q_AY₀ - Y₀ * Q_AB = C (r * M.adjugate i_last i₀) :=
    mul_left_cancel₀ hmonic.ne_zero hbezout_mul_P
  exact ⟨hAY₀_eq, hmod_AY₀, hdeg_QAY₀, hcoeff_QAY₀, hd_QAB, hbezout⟩

/-- **Degree-Drop Adjugate Elimination System `(E_Y, E_Q)` (`deg E_Y ≤ g - 2`, `deg E_Q ≤ g - 3`)**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` with `IsDomain (AdjoinRoot P)`, eliminating
the leading dual coordinate `b_{g-1}` between `(Y₀, Q_{AY₀})` and `(B, Q_{AB})` via
`E_Y = C (b_{g-1}) * Y₀ - C s_last * B` and `E_Q = C (b_{g-1}) * Q_{AY₀} - C s_last * Q_{AB}`
(where `s_last = M.adjugate (g - 1) 0` and `t_last = M.adjugate (g - 1) 1`) drops both degrees by 1
and eliminates `N` and `d` completely from the bilinear factorization:
1. `E_Y.natDegree ≤ g - 2` and `E_Q.natDegree ≤ g - 3`,
2. `A * E_Y + C r * (C s_last * X - C t_last) = P * E_Q`,
3. `E_Q = (A * E_Y) /ₘ P`,
4. `E_Q.coeff (g - 3) = a_{g-1} * E_Y.coeff (g - 2)`,
5. `E_Y * Q_{AY₀} - Y₀ * E_Q = C (r * s_last ^ 2)`,
6. `B * E_Q - E_Y * Q_{AB} = C (b_{g-1} * r * s_last)`,
7. `C (d : ℤ) * E_Y = C (s_last ^ 2) * P - (C s_last * X - C t_last) * Y₀`,
8. `C (d : ℤ) * E_Q = C (s_last ^ 2) * A - (C s_last * X - C t_last) * Q_{AY₀}`. -/
theorem degree_drop_adjugate_elimination_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 3 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let t_last : ℤ := M.adjugate i_last i₁
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    let E_Q : ℤ[X] := C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB
    E_Y.natDegree ≤ P.natDegree - 2 ∧
    E_Q.natDegree ≤ P.natDegree - 3 ∧
    A * E_Y + C r * (C s_last * X - C t_last) = P * E_Q ∧
    E_Q = (A * E_Y) /ₘ P ∧
    E_Q.coeff (P.natDegree - 3) = a i_last_fin * E_Y.coeff (P.natDegree - 2) ∧
    Y₀ * E_Q - E_Y * Q_AY₀ = C (r * s_last ^ 2) ∧
    B * E_Q - E_Y * Q_AB = C (b i_last_fin * r * s_last) ∧
    C (d : ℤ) * E_Y = C (s_last ^ 2) * P - (C s_last * X - C t_last) * Y₀ ∧
    C (d : ℤ) * E_Q = C (s_last ^ 2) * A - (C s_last * X - C t_last) * Q_AY₀ := by
  intro pb x i₀ i₁ i_last i_last_fin M s_last t_last A B Y₀ Q_AY₀ E_Y E_Q
  have hadj_id := adjugate_quotient_bezout_identities hmonic (by omega) d hd N r a b Q_AB
    hx hnorm_x hQ_AB hdb
  have hAY₀_eq : A * Y₀ - C ((d : ℤ) * r) = P * Q_AY₀ := hadj_id.1
  have hdeg_QAY₀ : Q_AY₀.natDegree ≤ P.natDegree - 2 := hadj_id.2.2.1
  have hcoeff_QAY₀ : Q_AY₀.coeff (P.natDegree - 2) = a i_last_fin * s_last := hadj_id.2.2.2.1
  have hd_QAB : C (d : ℤ) * Q_AB = (X - C N) * Q_AY₀ - C s_last * A := hadj_id.2.2.2.2.1
  have hbezout : B * Q_AY₀ - Y₀ * Q_AB = C (r * s_last) := hadj_id.2.2.2.2.2
  have hQAB_deg_lead := poly_quotient_natDegree_and_leading_coeff hmonic (by omega) N r a b Q_AB hQ_AB
  have hdeg_QAB : Q_AB.natDegree ≤ P.natDegree - 2 := hQAB_deg_lead.1
  have hcoeff_QAB : Q_AB.coeff (P.natDegree - 2) = a i_last_fin * b i_last_fin := hQAB_deg_lead.2.2.1
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  let s : Fin P.natDegree → ℤ :=
    fun i ↦ M.adjugate ⟨(i : ℕ), by change (i : ℕ) < P.natDegree; omega⟩ i₀
  have hY₀_s : Y₀ = ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ) := rfl
  have hdeg_EY : E_Y.natDegree ≤ P.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [E_Y, B]
    rw [hY₀_s, coeff_sub, coeff_C_mul, coeff_C_mul, hcoeff_poly s m, hcoeff_poly b m]
    by_cases hlt : m < P.natDegree
    · have hm_eq : m = P.natDegree - 1 := by omega
      subst hm_eq
      rw [dif_pos hlt, dif_pos hlt]
      change b i_last_fin * s_last - s_last * b i_last_fin = 0
      ring
    · rw [dif_neg hlt, dif_neg hlt]; ring
  have hdeg_EQ : E_Q.natDegree ≤ P.natDegree - 3 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [E_Q]
    rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases hm_eq : m = P.natDegree - 2
    · subst hm_eq
      rw [hcoeff_QAY₀, hcoeff_QAB]
      ring
    · have hm_gt : P.natDegree - 2 < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_QAY₀.trans_lt hm_gt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_QAB.trans_lt hm_gt)]
      ring
  have hdB : C (d : ℤ) * B = (X - C N) * Y₀ - C s_last * P := by
    have hlin := linear_multiplier_poly_identities hmonic (by omega) d hd N 0 0 x hx b (fun _ ↦ 0)
      (by simp) hdb (fun _ ↦ by simp)
    exact hlin.2.1
  have hdb_last : (d : ℤ) * b i_last_fin = t_last - s_last * N := hdb i_last_fin
  have hC_db_last : C (d : ℤ) * C (b i_last_fin) = C t_last - C s_last * C N := by
    rw [← C_mul, hdb_last, map_sub, map_mul]
  have hd_EY : C (d : ℤ) * E_Y = C (s_last ^ 2) * P - (C s_last * X - C t_last) * Y₀ := by
    dsimp [E_Y]
    rw [ map_pow]
    linear_combination Y₀ * hC_db_last - C s_last * hdB
  have hd_EQ : C (d : ℤ) * E_Q = C (s_last ^ 2) * A - (C s_last * X - C t_last) * Q_AY₀ := by
    dsimp [E_Q]
    rw [map_pow]
    linear_combination Q_AY₀ * hC_db_last - C s_last * hd_QAB
  have hAEY_eq : A * E_Y + C r * (C s_last * X - C t_last) = P * E_Q := by
    have hCd_ne : C (d : ℤ) ≠ (0 : ℤ[X]) := C_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hCd_ne
    have hAY₀_eq' : A * Y₀ - C (d : ℤ) * C r = P * Q_AY₀ := by
      rwa [C_mul] at hAY₀_eq
    linear_combination A * hd_EY - P * hd_EQ - (C s_last * X - C t_last) * hAY₀_eq'
  have hEQ_div : E_Q = (A * E_Y) /ₘ P := by
    have hrel : (- C r * (C s_last * X - C t_last)) + P * E_Q = A * E_Y := by
      linear_combination -hAEY_eq
    have hdeg_R_nat : (- C r * (C s_last * X - C t_last)).natDegree ≤ 1 := by
      rw [neg_mul, natDegree_neg]
      refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    have hdeg_R_lt : (- C r * (C s_last * X - C t_last)).degree < P.degree := by
      rw [degree_eq_natDegree hmonic.ne_zero]
      by_cases hR0 : (- C r * (C s_last * X - C t_last)) = 0
      · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hR0, Nat.cast_lt]; omega
    exact (div_modByMonic_unique E_Q (- C r * (C s_last * X - C t_last)) hmonic ⟨hrel, hdeg_R_lt⟩).1.symm
  have hdeg_A : A.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [A]
    rw [hcoeff_poly a m, dif_neg (by omega)]
  have hcoeff_EQ_lead : E_Q.coeff (P.natDegree - 3) = a i_last_fin * E_Y.coeff (P.natDegree - 2) := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 1) + (P.natDegree - 2))) hAEY_eq
    have hLHS : (A * E_Y).coeff ((P.natDegree - 1) + (P.natDegree - 2)) =
        A.coeff (P.natDegree - 1) * E_Y.coeff (P.natDegree - 2) :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_A hdeg_EY
    have h_idx : (P.natDegree - 1) + (P.natDegree - 2) = P.natDegree + (P.natDegree - 3) := by omega
    have hRHS : (P * E_Q).coeff ((P.natDegree - 1) + (P.natDegree - 2)) =
        P.coeff P.natDegree * E_Q.coeff (P.natDegree - 3) := by
      rw [h_idx]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) hdeg_EQ
    have hlin_deg : (C r * (C s_last * X - C t_last)).natDegree ≤ 1 := by
      refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    have hlin_zero : (C r * (C s_last * X - C t_last)).coeff ((P.natDegree - 1) + (P.natDegree - 2)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hlin_deg.trans_lt (by omega))
    rw [coeff_add, hLHS, hlin_zero, add_zero, hRHS,
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul] at h1
    have hA_last : A.coeff (P.natDegree - 1) = a i_last_fin := by
      dsimp [A]; rw [hcoeff_poly a (P.natDegree - 1), dif_pos (by omega)]
    rw [hA_last] at h1
    exact h1.symm
  have hbez_Y : Y₀ * E_Q - E_Y * Q_AY₀ = C (r * s_last ^ 2) := by
    dsimp [E_Y, E_Q]
    have hC_pow : C (r * s_last ^ 2) = C s_last * C (r * s_last) := by
      rw [← C_mul]; congr 1; ring
    rw [hC_pow]
    linear_combination C s_last * hbezout
  have hbez_B : B * E_Q - E_Y * Q_AB = C (b i_last_fin * r * s_last) := by
    dsimp [E_Y, E_Q]
    have hC_mul : C (b i_last_fin * r * s_last) = C (b i_last_fin) * C (r * s_last) := by
      rw [← C_mul]; congr 1; ring
    rw [hC_mul]
    linear_combination C (b i_last_fin) * hbezout
  exact ⟨hdeg_EY, hdeg_EQ, hAEY_eq, hEQ_div, hcoeff_EQ_lead, hbez_Y, hbez_B, hd_EY, hd_EQ⟩

/-- **3-Term Codimension-1 Multiplier Quotient Syzygy and `N`-Free Remainder Decomposition**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` and any polynomials
`A, B, V, Γ, Q_{AB}, Q_{AV}, Q_{ΓB} : ℤ[X]` satisfying:
* `A * B - C r * (X - C N) = P * Q_{AB}`,
* `A * V - C r * Γ = P * Q_{AV}`,
* `(X - C N) * V - Γ * B = P * Q_{ΓB}`,
where `B = ∑ i : Fin g, C (b i) * X ^ i`, `V = ∑ i : Fin g, C (v i) * X ^ i`, and
`Γ = ∑ j : Fin (g - 1), C (u j) * X ^ j` (`deg Γ ≤ g - 2`), let `Q_{ΓB}⁰ = (Γ * B) /ₘ P`
and `W_V = X * V - C (v_{g-1}) * P`. Then:
1. `B * Q_{AV} - V * Q_{AB} = C r * Q_{ΓB}`,
2. `Q_{ΓB}⁰.natDegree ≤ g - 3` and `Q_{ΓB}⁰.coeff (g - 3) = u_{g-2} * b_{g-1}`,
3. `Q_{ΓB} = C (v_{g-1}) - Q_{ΓB}⁰`,
4. `B * Q_{AV} - V * Q_{AB} + C r * Q_{ΓB}⁰ = C (r * v_{g-1})`,
5. `(Γ * B) %ₘ P = W_V - C N * V`. -/
theorem codim_one_multiplier_quotient_syzygy {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 3 ≤ P.natDegree) (N r : ℤ)
    (b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (A Q_AB Q_AV Q_ΓB : ℤ[X])
    (hQ_AB : A * (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : A * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB) :
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Q_ΓB₀ : ℤ[X] := (Γ * B) /ₘ P
    let W_V : ℤ[X] := X * V - C (v i_last) * P
    B * Q_AV - V * Q_AB = C r * Q_ΓB ∧
    Q_ΓB₀.natDegree ≤ P.natDegree - 3 ∧
    Q_ΓB₀.coeff (P.natDegree - 3) = u j_last * b i_last ∧
    Q_ΓB = C (v i_last) - Q_ΓB₀ ∧
    B * Q_AV - V * Q_AB + C r * Q_ΓB₀ = C (r * v i_last) ∧
    (Γ * B) %ₘ P = W_V - C N * V := by
  intro i_last j_last B V Γ Q_ΓB₀ W_V
  have hAB : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
  have hAV : A * V - C r * Γ = P * Q_AV := hQ_AV
  have hΓB : (X - C N) * V - Γ * B = P * Q_ΓB := hQ_ΓB
  have hsyz_mul_P : P * (B * Q_AV - V * Q_AB) = P * (C r * Q_ΓB) := by
    linear_combination - B * hAV + V * hAB + C r * hΓB
  have hsyz : B * Q_AV - V * Q_AB = C r * Q_ΓB :=
    mul_left_cancel₀ hmonic.ne_zero hsyz_mul_P
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Γ : ∀ k : ℕ, Γ.coeff k = if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [Γ]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hdeg_B : B.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [B]; rw [hcoeff_poly b m, dif_neg (by omega)]
  have hdeg_V : V.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [V]; rw [hcoeff_poly v m, dif_neg (by omega)]
  have hdeg_Γ : Γ.natDegree ≤ P.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff_Γ m, dif_neg (by omega)]
  have hdeg_ΓB : (Γ * B).natDegree ≤ (P.natDegree - 2) + (P.natDegree - 1) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_Γ hdeg_B)
  have hdeg_QΓB₀ : Q_ΓB₀.natDegree ≤ P.natDegree - 3 := by
    dsimp [Q_ΓB₀]
    rw [Polynomial.natDegree_divByMonic (Γ * B) hmonic]
    omega
  have hdeg_WV : W_V.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [W_V]
    rw [coeff_sub, coeff_C_mul]
    have hm_pos : 1 ≤ m := by omega
    have hXV : (X * V).coeff m = V.coeff (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      conv_lhs => rw [hm1, coeff_X_mul]
    rw [hXV]
    by_cases hm_eq : m = P.natDegree
    · subst hm_eq
      have hV_last : V.coeff (P.natDegree - 1) = v i_last := by
        dsimp [V]; rw [hcoeff_poly v (P.natDegree - 1), dif_pos (by omega)]
      rw [hV_last, Polynomial.coeff_natDegree, hmonic.leadingCoeff, mul_one, sub_self]
    · have hm_gt : P.natDegree < m := by omega
      have hm1_gt : P.natDegree - 1 < m - 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_V.trans_lt hm1_gt),
        Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt, mul_zero, sub_self]
  have hdeg_rem_nat : (W_V - C N * V).natDegree ≤ P.natDegree - 1 := by
    refine (natDegree_sub_le _ _).trans (max_le hdeg_WV ?_)
    exact (natDegree_C_mul_le _ _).trans hdeg_V
  have hdeg_rem_lt : (W_V - C N * V).degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero]
    by_cases hR0 : W_V - C N * V = 0
    · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]; omega
  have hrel_ΓB : (W_V - C N * V) + P * (C (v i_last) - Q_ΓB) = Γ * B := by
    dsimp [W_V]
    linear_combination hΓB
  have hdiv_mod := div_modByMonic_unique (C (v i_last) - Q_ΓB) (W_V - C N * V) hmonic ⟨hrel_ΓB, hdeg_rem_lt⟩
  have hQΓB₀_eq : Q_ΓB₀ = C (v i_last) - Q_ΓB := hdiv_mod.1
  have hmod_ΓB : (Γ * B) %ₘ P = W_V - C N * V := hdiv_mod.2
  have hQΓB_eq : Q_ΓB = C (v i_last) - Q_ΓB₀ := by
    linear_combination hQΓB₀_eq
  have hsyz_const : B * Q_AV - V * Q_AB + C r * Q_ΓB₀ = C (r * v i_last) := by
    rw [C_mul]
    linear_combination hsyz + C r * hQΓB_eq
  have hcoeff_QΓB₀ : Q_ΓB₀.coeff (P.natDegree - 3) = u j_last * b i_last := by
    have hrel0 : (W_V - C N * V) + P * Q_ΓB₀ = Γ * B := by
      rw [hQΓB₀_eq]; exact hrel_ΓB
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 2) + (P.natDegree - 1))) hrel0
    have hLHS_rem : (W_V - C N * V).coeff ((P.natDegree - 2) + (P.natDegree - 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_rem_nat.trans_lt (by omega))
    have h_idx : (P.natDegree - 2) + (P.natDegree - 1) = P.natDegree + (P.natDegree - 3) := by omega
    have hLHS_P : (P * Q_ΓB₀).coeff ((P.natDegree - 2) + (P.natDegree - 1)) =
        P.coeff P.natDegree * Q_ΓB₀.coeff (P.natDegree - 3) := by
      rw [h_idx]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) hdeg_QΓB₀
    have hRHS : (Γ * B).coeff ((P.natDegree - 2) + (P.natDegree - 1)) =
        Γ.coeff (P.natDegree - 2) * B.coeff (P.natDegree - 1) :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_Γ hdeg_B
    rw [coeff_add, hLHS_rem, zero_add, hLHS_P, Polynomial.coeff_natDegree,
      hmonic.leadingCoeff, one_mul, hRHS] at h1
    have hΓ_last : Γ.coeff (P.natDegree - 2) = u j_last := by
      rw [hcoeff_Γ (P.natDegree - 2), dif_pos (by omega)]
    have hB_last : B.coeff (P.natDegree - 1) = b i_last := by
      dsimp [B]; rw [hcoeff_poly b (P.natDegree - 1), dif_pos (by omega)]
    rw [hΓ_last, hB_last] at h1
    exact h1
  exact ⟨hsyz, hdeg_QΓB₀, hcoeff_QΓB₀, hQΓB_eq, hsyz_const, hmod_ΓB⟩

/-- **Primal-Dual Adjugate Plücker Syzygies and Degree-`(g - 4)` Elimination Quotient `Q_{ΓE_Y}`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` with `IsDomain (AdjoinRoot P)`, combining the
adjugate quotient `(Y₀, Q_{AY₀})`, the degree-drop system `(E_Y, E_Q)`, and the codimension-1
multiplier system `(V, Γ, Q_{AV}, Q_{ΓB})` yields:
1. `Q_{AV} = (A * V) /ₘ P`, `(A * V) %ₘ P = C r * Γ`, `Q_{AV}.natDegree ≤ g - 2`, and
   `Q_{AV}.coeff (g - 2) = a_{g-1} * v_{g-1}`,
2. `Γ * Y₀ - C (d : ℤ) * V = P * Q_{ΓY₀}` and `(Γ * Y₀) %ₘ P = C (d : ℤ) * V`, where
   `Q_{ΓY₀} = (Γ * Y₀) /ₘ P` has `Q_{ΓY₀}.natDegree ≤ g - 3` and
   `Q_{ΓY₀}.coeff (g - 3) = u_{g-2} * s_last`,
3. `Γ * Q_{AY₀} - C (d : ℤ) * Q_{AV} = A * Q_{ΓY₀}` and
   `C (d : ℤ) * Q_{ΓB} = C s_last * Γ - (X - C N) * Q_{ΓY₀}`,
4. `V * Q_{AY₀} - Y₀ * Q_{AV} = C r * Q_{ΓY₀}`,
5. Plücker syzygies: `Q_{ΓY₀} * B + Q_{ΓB} * Y₀ = C s_last * V` and
   `Q_{ΓY₀} * Q_{AB} + Q_{ΓB} * Q_{AY₀} = C s_last * Q_{AV}`,
6. Degree-`(g - 4)` elimination quotient `Q_{ΓE_Y} = (Γ * E_Y) /ₘ P`:
   `Q_{ΓE_Y} = C (b_{g-1}) * Q_{ΓY₀} - C s_last * Q_{ΓB}⁰`, `Q_{ΓE_Y}.natDegree ≤ g - 4`,
   `(Γ * E_Y) %ₘ P = C t_last * V - C s_last * W_V`,
   `(C s_last * X - C t_last) * V + Γ * E_Y = P * (C (s_last * v_{g-1}) + Q_{ΓE_Y})`,
   `(C (s_last * v_{g-1}) + Q_{ΓE_Y}) * Y₀ - Q_{ΓY₀} * E_Y = C (s_last ^ 2) * V`, and
   `(C (s_last * v_{g-1}) + Q_{ΓE_Y}) * Q_{AY₀} - Q_{ΓY₀} * E_Q = C (s_last ^ 2) * Q_{AV}`. -/
theorem codim_one_adjugate_plucker_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 3 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let t_last : ℤ := M.adjugate i_last i₁
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let Q_ΓY₀ : ℤ[X] := (Γ * Y₀) /ₘ P
    let Q_ΓB₀ : ℤ[X] := (Γ * B) /ₘ P
    let W_V : ℤ[X] := X * V - C (v i_last_fin) * P
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    let E_Q : ℤ[X] := C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB
    let Q_ΓEY : ℤ[X] := (Γ * E_Y) /ₘ P
    Q_AV = (A * V) /ₘ P ∧
    (A * V) %ₘ P = C r * Γ ∧
    Q_AV.natDegree ≤ P.natDegree - 2 ∧
    Q_AV.coeff (P.natDegree - 2) = a i_last_fin * v i_last_fin ∧
    Γ * Y₀ - C (d : ℤ) * V = P * Q_ΓY₀ ∧
    (Γ * Y₀) %ₘ P = C (d : ℤ) * V ∧
    Q_ΓY₀.natDegree ≤ P.natDegree - 3 ∧
    Q_ΓY₀.coeff (P.natDegree - 3) = u j_last * s_last ∧
    Γ * Q_AY₀ - C (d : ℤ) * Q_AV = A * Q_ΓY₀ ∧
    C (d : ℤ) * Q_ΓB = C s_last * Γ - (X - C N) * Q_ΓY₀ ∧
    V * Q_AY₀ - Y₀ * Q_AV = C r * Q_ΓY₀ ∧
    Q_ΓY₀ * B + Q_ΓB * Y₀ = C s_last * V ∧
    Q_ΓY₀ * Q_AB + Q_ΓB * Q_AY₀ = C s_last * Q_AV ∧
    Q_ΓEY = C (b i_last_fin) * Q_ΓY₀ - C s_last * Q_ΓB₀ ∧
    Q_ΓEY.natDegree ≤ P.natDegree - 4 ∧
    (Γ * E_Y) %ₘ P = C t_last * V - C s_last * W_V ∧
    (C s_last * X - C t_last) * V + Γ * E_Y = P * (C (s_last * v i_last_fin) + Q_ΓEY) ∧
    (C (s_last * v i_last_fin) + Q_ΓEY) * Y₀ - Q_ΓY₀ * E_Y = C (s_last ^ 2) * V ∧
    (C (s_last * v i_last_fin) + Q_ΓEY) * Q_AY₀ - Q_ΓY₀ * E_Q = C (s_last ^ 2) * Q_AV := by
  intro pb x i₀ i₁ i_last i_last_fin j_last M s_last t_last A B V Γ Y₀ Q_AY₀ Q_ΓY₀ Q_ΓB₀ W_V E_Y E_Q Q_ΓEY
  have hadj := adjugate_quotient_bezout_identities hmonic (by omega) d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hAY₀_eq : A * Y₀ - C ((d : ℤ) * r) = P * Q_AY₀ := hadj.1
  have hbezout : B * Q_AY₀ - Y₀ * Q_AB = C (r * s_last) := hadj.2.2.2.2.2
  have hdrop := degree_drop_adjugate_elimination_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hdeg_EY : E_Y.natDegree ≤ P.natDegree - 2 := hdrop.1
  have hsyz_codim := codim_one_multiplier_quotient_syzygy hmonic hdeg N r b v u A Q_AB Q_AV Q_ΓB hQ_AB hQ_AV hQ_ΓB
  have hBQAV : B * Q_AV - V * Q_AB = C r * Q_ΓB := hsyz_codim.1
  have hdeg_QΓB₀ : Q_ΓB₀.natDegree ≤ P.natDegree - 3 := hsyz_codim.2.1
  have hQΓB_eq : Q_ΓB = C (v i_last_fin) - Q_ΓB₀ := hsyz_codim.2.2.2.1
  have hmod_ΓB : (Γ * B) %ₘ P = W_V - C N * V := hsyz_codim.2.2.2.2.2
  have hnorm_ne : Algebra.norm ℤ x ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis pb.basis).mpr hx
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hnorm_ne
    rw [hnorm_x, hr0, mul_zero]
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Γ : ∀ k : ℕ, Γ.coeff k = if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [Γ]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  let s : Fin P.natDegree → ℤ := fun i ↦ M.adjugate ⟨i.1, by change i.1 < P.natDegree; exact i.2⟩ i₀
  have hY₀_s : Y₀ = ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ) := rfl
  have hdeg_A : A.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [A]; rw [hcoeff_poly a m, dif_neg (by omega)]
  have hdeg_V : V.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [V]; rw [hcoeff_poly v m, dif_neg (by omega)]
  have hdeg_Y₀ : Y₀.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hY₀_s, hcoeff_poly s m, dif_neg (by omega)]
  have hdeg_Γ : Γ.natDegree ≤ P.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hcoeff_Γ m, dif_neg (by omega)]
  have hdeg_CrΓ_lt : (C r * Γ).degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero]
    by_cases h0 : C r * Γ = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0, Nat.cast_lt]
      have hle : (C r * Γ).natDegree ≤ P.natDegree - 2 :=
        (natDegree_C_mul_le r Γ).trans hdeg_Γ
      omega
  have hAV_rel : C r * Γ + P * Q_AV = A * V := by linear_combination - hQ_AV
  have hAV_div_mod := div_modByMonic_unique Q_AV (C r * Γ) hmonic ⟨hAV_rel, hdeg_CrΓ_lt⟩
  have hQAV_div : Q_AV = (A * V) /ₘ P := hAV_div_mod.1.symm
  have hAV_mod : (A * V) %ₘ P = C r * Γ := hAV_div_mod.2
  have hdeg_AV : (A * V).natDegree ≤ (P.natDegree - 1) + (P.natDegree - 1) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_A hdeg_V)
  have hdeg_QAV : Q_AV.natDegree ≤ P.natDegree - 2 := by
    rw [hQAV_div, Polynomial.natDegree_divByMonic (A * V) hmonic]
    omega
  have hcoeff_QAV : Q_AV.coeff (P.natDegree - 2) = a i_last_fin * v i_last_fin := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 1) + (P.natDegree - 1))) hQ_AV
    have hLHS : (A * V).coeff ((P.natDegree - 1) + (P.natDegree - 1)) =
        A.coeff (P.natDegree - 1) * V.coeff (P.natDegree - 1) :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_A hdeg_V
    have h_idx : (P.natDegree - 1) + (P.natDegree - 1) = P.natDegree + (P.natDegree - 2) := by omega
    have hRHS : (P * Q_AV).coeff ((P.natDegree - 1) + (P.natDegree - 1)) =
        P.coeff P.natDegree * Q_AV.coeff (P.natDegree - 2) := by
      rw [h_idx]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) hdeg_QAV
    have hCrΓ_zero : (C r * Γ).coeff ((P.natDegree - 1) + (P.natDegree - 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le r Γ).trans hdeg_Γ).trans_lt (by omega))
    rw [coeff_sub, hLHS, hCrΓ_zero, sub_zero, hRHS,
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul] at h1
    have hA_last : A.coeff (P.natDegree - 1) = a i_last_fin := by
      dsimp [A]; rw [hcoeff_poly a (P.natDegree - 1), dif_pos (by omega)]
    have hV_last : V.coeff (P.natDegree - 1) = v i_last_fin := by
      dsimp [V]; rw [hcoeff_poly v (P.natDegree - 1), dif_pos (by omega)]
    rw [hA_last, hV_last] at h1
    exact h1.symm
  have hCr_ΓY₀ : C r * (Γ * Y₀ - C (d : ℤ) * V) = P * (V * Q_AY₀ - Y₀ * Q_AV) := by
    have hAV : A * V - C r * Γ = P * Q_AV := hQ_AV
    rw [C_mul] at hAY₀_eq
    linear_combination - Y₀ * hAV + V * hAY₀_eq
  have hmod_add_ΓY₀ : (Γ * Y₀) %ₘ P + P * Q_ΓY₀ = Γ * Y₀ :=
    modByMonic_add_div (Γ * Y₀) P
  have hCr_rem : C r * ((Γ * Y₀) %ₘ P - C (d : ℤ) * V) =
      P * (V * Q_AY₀ - Y₀ * Q_AV - C r * Q_ΓY₀) := by
    linear_combination hCr_ΓY₀ + C r * hmod_add_ΓY₀
  have hdeg_rem_ΓY₀ : ((Γ * Y₀) %ₘ P).natDegree ≤ P.natDegree - 1 := by
    by_cases h0 : (Γ * Y₀) %ₘ P = 0
    · rw [h0, natDegree_zero]; omega
    · have hlt := degree_modByMonic_lt (Γ * Y₀) hmonic
      rw [degree_eq_natDegree h0, degree_eq_natDegree hmonic.ne_zero, Nat.cast_lt] at hlt
      omega
  have hdeg_LHS_rem : (C r * ((Γ * Y₀) %ₘ P - C (d : ℤ) * V)).natDegree ≤ P.natDegree - 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le hdeg_rem_ΓY₀ ?_)
    exact (natDegree_C_mul_le (d : ℤ) V).trans hdeg_V
  have hVQAY₀_sub_eq_zero : V * Q_AY₀ - Y₀ * Q_AV - C r * Q_ΓY₀ = 0 := by
    by_contra hK
    have hdeg_PK := hmonic.natDegree_mul' hK
    rw [← hCr_rem] at hdeg_PK
    omega
  have hVQAY₀ : V * Q_AY₀ - Y₀ * Q_AV = C r * Q_ΓY₀ := by
    linear_combination hVQAY₀_sub_eq_zero
  have hCr_rem_zero : C r * ((Γ * Y₀) %ₘ P - C (d : ℤ) * V) = 0 := by
    rw [hCr_rem, hVQAY₀_sub_eq_zero, mul_zero]
  have hΓY₀_mod : (Γ * Y₀) %ₘ P = C (d : ℤ) * V := by
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hCr_rem_zero
    rw [coeff_C_mul, coeff_sub, coeff_zero] at hk
    exact sub_eq_zero.mp ( (mul_eq_zero.mp hk).resolve_left hr_ne )
  have hΓY₀_eq : Γ * Y₀ - C (d : ℤ) * V = P * Q_ΓY₀ := by
    rw [← hΓY₀_mod]
    linear_combination - hmod_add_ΓY₀
  have hdeg_ΓY₀ : (Γ * Y₀).natDegree ≤ (P.natDegree - 2) + (P.natDegree - 1) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_Γ hdeg_Y₀)
  have hdeg_QΓY₀ : Q_ΓY₀.natDegree ≤ P.natDegree - 3 := by
    dsimp [Q_ΓY₀]
    rw [Polynomial.natDegree_divByMonic (Γ * Y₀) hmonic]
    omega
  have hcoeff_QΓY₀ : Q_ΓY₀.coeff (P.natDegree - 3) = u j_last * s_last := by
    have h1 := congr_arg (fun p : ℤ[X] ↦ p.coeff ((P.natDegree - 2) + (P.natDegree - 1))) hΓY₀_eq
    have hLHS : (Γ * Y₀).coeff ((P.natDegree - 2) + (P.natDegree - 1)) =
        Γ.coeff (P.natDegree - 2) * Y₀.coeff (P.natDegree - 1) :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_Γ hdeg_Y₀
    have h_idx : (P.natDegree - 2) + (P.natDegree - 1) = P.natDegree + (P.natDegree - 3) := by omega
    have hRHS : (P * Q_ΓY₀).coeff ((P.natDegree - 2) + (P.natDegree - 1)) =
        P.coeff P.natDegree * Q_ΓY₀.coeff (P.natDegree - 3) := by
      rw [h_idx]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (le_refl P.natDegree) hdeg_QΓY₀
    have hCdV_zero : (C (d : ℤ) * V).coeff ((P.natDegree - 2) + (P.natDegree - 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le (d : ℤ) V).trans hdeg_V).trans_lt (by omega))
    rw [coeff_sub, hLHS, hCdV_zero, sub_zero, hRHS,
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, one_mul] at h1
    have hΓ_last : Γ.coeff (P.natDegree - 2) = u j_last := by
      rw [hcoeff_Γ (P.natDegree - 2), dif_pos (by omega)]
    have hY₀_last : Y₀.coeff (P.natDegree - 1) = s_last := by
      rw [hY₀_s, hcoeff_poly s (P.natDegree - 1), dif_pos (by omega)]
    rw [hΓ_last, hY₀_last] at h1
    exact h1.symm
  have hΓQAY₀_mul_P : P * (Γ * Q_AY₀ - C (d : ℤ) * Q_AV) = P * (A * Q_ΓY₀) := by
    have hAV : A * V - C r * Γ = P * Q_AV := hQ_AV
    rw [C_mul] at hAY₀_eq
    linear_combination - Γ * hAY₀_eq + C (d : ℤ) * hAV + A * hΓY₀_eq
  have hΓQAY₀ : Γ * Q_AY₀ - C (d : ℤ) * Q_AV = A * Q_ΓY₀ :=
    mul_left_cancel₀ hmonic.ne_zero hΓQAY₀_mul_P
  have hdB : C (d : ℤ) * B = (X - C N) * Y₀ - C s_last * P := by
    have hlin := linear_multiplier_poly_identities hmonic (by omega) d hd N 0 0 x hx b (fun _ ↦ 0)
      (by simp) hdb (fun _ ↦ by simp)
    exact hlin.2.1
  have hdQΓB_mul_P : P * (C (d : ℤ) * Q_ΓB) = P * (C s_last * Γ - (X - C N) * Q_ΓY₀) := by
    have hΓB : (X - C N) * V - Γ * B = P * Q_ΓB := hQ_ΓB
    linear_combination - C (d : ℤ) * hΓB - (X - C N) * hΓY₀_eq - Γ * hdB
  have hdQΓB : C (d : ℤ) * Q_ΓB = C s_last * Γ - (X - C N) * Q_ΓY₀ :=
    mul_left_cancel₀ hmonic.ne_zero hdQΓB_mul_P
  have hplucker1_Cr : C r * (Q_ΓY₀ * B + Q_ΓB * Y₀) = C r * (C s_last * V) := by
    have hbez' : B * Q_AY₀ - Y₀ * Q_AB = C r * C s_last := by rw [← C_mul]; exact hbezout
    linear_combination - B * hVQAY₀ - Y₀ * hBQAV + V * hbez'
  have hplucker1 : Q_ΓY₀ * B + Q_ΓB * Y₀ = C s_last * V := by
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hplucker1_Cr
    rw [coeff_C_mul, coeff_C_mul] at hk
    exact mul_left_cancel₀ hr_ne hk
  have hplucker2_Cr : C r * (Q_ΓY₀ * Q_AB + Q_ΓB * Q_AY₀) = C r * (C s_last * Q_AV) := by
    have hbez' : B * Q_AY₀ - Y₀ * Q_AB = C r * C s_last := by rw [← C_mul]; exact hbezout
    linear_combination - Q_AB * hVQAY₀ - Q_AY₀ * hBQAV + Q_AV * hbez'
  have hplucker2 : Q_ΓY₀ * Q_AB + Q_ΓB * Q_AY₀ = C s_last * Q_AV := by
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hplucker2_Cr
    rw [coeff_C_mul, coeff_C_mul] at hk
    exact mul_left_cancel₀ hr_ne hk
  have hdb_last := hdb i_last_fin
  change (d : ℤ) * b i_last_fin = t_last - s_last * N at hdb_last
  have ht_eq : (d : ℤ) * b i_last_fin + s_last * N = t_last := by linear_combination hdb_last
  have hdeg_WV : W_V.natDegree ≤ P.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [W_V]
    rw [coeff_sub, coeff_C_mul]
    have hm_pos : 1 ≤ m := by omega
    have hXV : (X * V).coeff m = V.coeff (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      conv_lhs => rw [hm1, coeff_X_mul]
    rw [hXV]
    by_cases hm_eq : m = P.natDegree
    · subst hm_eq
      have hV_last : V.coeff (P.natDegree - 1) = v i_last_fin := by
        dsimp [V]; rw [hcoeff_poly v (P.natDegree - 1), dif_pos (by omega)]
      rw [hV_last, Polynomial.coeff_natDegree, hmonic.leadingCoeff, mul_one, sub_self]
    · have hm_gt : P.natDegree < m := by omega
      have hm1_gt : P.natDegree - 1 < m - 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_V.trans_lt hm1_gt),
        Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt, mul_zero, sub_self]
  have hdeg_rem_EY_lt : (C t_last * V - C s_last * W_V).degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero]
    by_cases h0 : C t_last * V - C s_last * W_V = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0, Nat.cast_lt]
      have hle : (C t_last * V - C s_last * W_V).natDegree ≤ P.natDegree - 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans hdeg_V
        · exact (natDegree_C_mul_le _ _).trans hdeg_WV
      omega
  have hΓB_rel : (W_V - C N * V) + P * Q_ΓB₀ = Γ * B := by
    have hΓB : (X - C N) * V - Γ * B = P * Q_ΓB := hQ_ΓB
    rw [hQΓB_eq] at hΓB
    dsimp [W_V]
    linear_combination hΓB
  have hCt_C : C ((d : ℤ) * b i_last_fin + s_last * N) = C t_last := by rw [ht_eq]
  have hΓEY_rel : (C t_last * V - C s_last * W_V) +
      P * (C (b i_last_fin) * Q_ΓY₀ - C s_last * Q_ΓB₀) = Γ * E_Y := by
    dsimp [E_Y]
    rw [← hCt_C, C_add, C_mul, C_mul]
    linear_combination - C (b i_last_fin) * hΓY₀_eq - C s_last * hΓB_rel
  have hΓEY_div_mod := div_modByMonic_unique (C (b i_last_fin) * Q_ΓY₀ - C s_last * Q_ΓB₀)
    (C t_last * V - C s_last * W_V) hmonic ⟨hΓEY_rel, hdeg_rem_EY_lt⟩
  have hQΓEY_eq : Q_ΓEY = C (b i_last_fin) * Q_ΓY₀ - C s_last * Q_ΓB₀ := hΓEY_div_mod.1
  have hΓEY_mod : (Γ * E_Y) %ₘ P = C t_last * V - C s_last * W_V := hΓEY_div_mod.2
  have hdeg_ΓEY : (Γ * E_Y).natDegree ≤ (P.natDegree - 2) + (P.natDegree - 2) :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_Γ hdeg_EY)
  have hdeg_QΓEY : Q_ΓEY.natDegree ≤ P.natDegree - 4 := by
    dsimp [Q_ΓEY]
    rw [Polynomial.natDegree_divByMonic (Γ * E_Y) hmonic]
    omega
  have hΓEY_P : (C s_last * X - C t_last) * V + Γ * E_Y =
      P * (C (s_last * v i_last_fin) + Q_ΓEY) := by
    rw [hQΓEY_eq, C_mul]
    dsimp [W_V] at hΓEY_rel
    linear_combination - hΓEY_rel
  have hEY_plucker1 : (C (s_last * v i_last_fin) + Q_ΓEY) * Y₀ - Q_ΓY₀ * E_Y =
      C (s_last ^ 2) * V := by
    dsimp [E_Y]
    rw [hQΓEY_eq, C_mul, sq, C_mul]
    have hQΓB₀_eq : Q_ΓB₀ = C (v i_last_fin) - Q_ΓB := by linear_combination hQΓB_eq
    rw [hQΓB₀_eq]
    linear_combination C s_last * hplucker1
  have hEY_plucker2 : (C (s_last * v i_last_fin) + Q_ΓEY) * Q_AY₀ - Q_ΓY₀ * E_Q =
      C (s_last ^ 2) * Q_AV := by
    dsimp [E_Q]
    rw [hQΓEY_eq, C_mul, sq, C_mul]
    have hQΓB₀_eq : Q_ΓB₀ = C (v i_last_fin) - Q_ΓB := by linear_combination hQΓB_eq
    rw [hQΓB₀_eq]
    linear_combination C s_last * hplucker2
  exact ⟨hQAV_div, hAV_mod, hdeg_QAV, hcoeff_QAV, hΓY₀_eq, hΓY₀_mod, hdeg_QΓY₀, hcoeff_QΓY₀,
    hΓQAY₀, hdQΓB, hVQAY₀, hplucker1, hplucker2, hQΓEY_eq, hdeg_QΓEY, hΓEY_mod, hΓEY_P,
    hEY_plucker1, hEY_plucker2⟩

/-- **Unified `2 × 2` Polynomial Matrix Factorization and Determinant Identities for `(V, Q_{AV})` and `(E_Y, E_Q)`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` with `IsDomain (AdjoinRoot P)`, combining the
degree-drop elimination system `(E_Y, E_Q)` with the codimension-1 multiplier system `(V, Γ, Q_{AV}, Q_{ΓB})`
yields:
1. `(C s_last * X - C t_last) * Q_{AV} + Γ * E_Q = A * (C (s_last * v_{g-1}) + Q_{ΓE_Y})`,
2. `V * E_Q - E_Y * Q_{AV} = C r * (C (s_last * v_{g-1}) + Q_{ΓE_Y})`,
3. `C (d : ℤ) * (C (s_last * v_{g-1}) + Q_{ΓE_Y}) = C (s_last ^ 2) * Γ - (C s_last * X - C t_last) * Q_{ΓY₀}`. -/
theorem degree_drop_codim_one_matrix_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 3 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let t_last : ℤ := M.adjugate i_last i₁
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let Q_ΓY₀ : ℤ[X] := (Γ * Y₀) /ₘ P
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    let E_Q : ℤ[X] := C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB
    let Q_ΓEY : ℤ[X] := (Γ * E_Y) /ₘ P
    (C s_last * X - C t_last) * Q_AV + Γ * E_Q = A * (C (s_last * v i_last_fin) + Q_ΓEY) ∧
    V * E_Q - E_Y * Q_AV = C r * (C (s_last * v i_last_fin) + Q_ΓEY) ∧
    C (d : ℤ) * (C (s_last * v i_last_fin) + Q_ΓEY) =
      C (s_last ^ 2) * Γ - (C s_last * X - C t_last) * Q_ΓY₀ := by
  intro pb x i₀ i₁ i_last i_last_fin M s_last t_last A B V Γ Y₀ Q_AY₀ Q_ΓY₀ E_Y E_Q Q_ΓEY
  have hdrop := degree_drop_adjugate_elimination_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hAEY_eq : A * E_Y + C r * (C s_last * X - C t_last) = P * E_Q := hdrop.2.2.1
  have hd_EY : C (d : ℤ) * E_Y = C (s_last ^ 2) * P - (C s_last * X - C t_last) * Y₀ := hdrop.2.2.2.2.2.2.2.1
  have hplucker := codim_one_adjugate_plucker_identities hmonic hdeg d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hΓY₀_eq : Γ * Y₀ - C (d : ℤ) * V = P * Q_ΓY₀ := hplucker.2.2.2.2.1
  have hVQAY₀ : V * Q_AY₀ - Y₀ * Q_AV = C r * Q_ΓY₀ := hplucker.2.2.2.2.2.2.2.2.2.2.1
  have hQΓEY_eq : Q_ΓEY = C (b i_last_fin) * Q_ΓY₀ - C s_last * ((Γ * B) /ₘ P) :=
    hplucker.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΓEY_P : (C s_last * X - C t_last) * V + Γ * E_Y =
      P * (C (s_last * v i_last_fin) + Q_ΓEY) :=
    hplucker.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsyz_codim := codim_one_multiplier_quotient_syzygy hmonic hdeg N r b v u A Q_AB Q_AV Q_ΓB hQ_AB hQ_AV hQ_ΓB
  have hBQAV_const : B * Q_AV - V * Q_AB + C r * ((Γ * B) /ₘ P) = C (r * v i_last_fin) :=
    hsyz_codim.2.2.2.2.1
  have hAV : A * V - C r * Γ = P * Q_AV := hQ_AV
  have h1_mul_P : P * ((C s_last * X - C t_last) * Q_AV + Γ * E_Q) =
      P * (A * (C (s_last * v i_last_fin) + Q_ΓEY)) := by
    linear_combination - (C s_last * X - C t_last) * hAV - Γ * hAEY_eq + A * hΓEY_P
  have h1 : (C s_last * X - C t_last) * Q_AV + Γ * E_Q = A * (C (s_last * v i_last_fin) + Q_ΓEY) :=
    mul_left_cancel₀ hmonic.ne_zero h1_mul_P
  have h2 : V * E_Q - E_Y * Q_AV = C r * (C (s_last * v i_last_fin) + Q_ΓEY) := by
    dsimp [E_Y, E_Q]
    rw [hQΓEY_eq, C_mul]
    rw [C_mul] at hBQAV_const
    linear_combination C (b i_last_fin) * hVQAY₀ + C s_last * hBQAV_const
  have h3_mul_P : P * (C (d : ℤ) * (C (s_last * v i_last_fin) + Q_ΓEY)) =
      P * (C (s_last ^ 2) * Γ - (C s_last * X - C t_last) * Q_ΓY₀) := by
    linear_combination - C (d : ℤ) * hΓEY_P - (C s_last * X - C t_last) * hΓY₀_eq + Γ * hd_EY
  have h3 : C (d : ℤ) * (C (s_last * v i_last_fin) + Q_ΓEY) =
      C (s_last ^ 2) * Γ - (C s_last * X - C t_last) * Q_ΓY₀ :=
    mul_left_cancel₀ hmonic.ne_zero h3_mul_P
  exact ⟨h1, h2, h3⟩

/-- **Cubic (`g = 3`) Exact Constant-Quotient and Adjugate Elimination Identities**:
When `P.natDegree = 3`, the elimination quotients `Q_{ΓE_Y}`, `Q_{ΓY₀}`, `Q_{ΓB}⁰`, `Q_{ΓB}`, and `E_Q`
all collapse to constants (`Q_{ΓE_Y} = 0` identically!), yielding the exact constant-coefficient
and scalar-cancelled syzygies:
1. `Q_{ΓE_Y} = 0`, `Q_{ΓY₀} = C (u_1 * s_2)`, `Q_{ΓB}⁰ = C (u_1 * b_2)`,
   `Q_{ΓB} = C (v_2 - u_1 * b_2)`, and `E_Q = C (a_2 * E_Y.coeff 1)`,
2. `V * E_Q - E_Y * Q_{AV} = C (r * s_2 * v_2)`,
3. `(d : ℤ) * s_2 * v_2 = s_2 * (s_2 * u_0 + t_2 * u_1)`,
4. If `s_2 ≠ 0`, then `(d : ℤ) * v_2 = s_2 * u_0 + t_2 * u_1`,
   `C v_2 * Y₀ - C u_1 * E_Y = C s_2 * V`, and
   `C v_2 * Q_{AY₀} - C u_1 * E_Q = C s_2 * Q_{AV}`. -/
theorem cubic_degree_drop_codim_one_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j₀ : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let t_last : ℤ := M.adjugate i_last i₁
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let Q_ΓY₀ : ℤ[X] := (Γ * Y₀) /ₘ P
    let Q_ΓB₀ : ℤ[X] := (Γ * B) /ₘ P
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    let E_Q : ℤ[X] := C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB
    let Q_ΓEY : ℤ[X] := (Γ * E_Y) /ₘ P
    Q_ΓEY = 0 ∧
    Q_ΓY₀ = C (u j_last * s_last) ∧
    Q_ΓB₀ = C (u j_last * b i_last_fin) ∧
    Q_ΓB = C (v i_last_fin - u j_last * b i_last_fin) ∧
    E_Q = C (a i_last_fin * E_Y.coeff 1) ∧
    V * E_Q - E_Y * Q_AV = C (r * s_last * v i_last_fin) ∧
    (d : ℤ) * s_last * v i_last_fin = s_last * (s_last * u j₀ + t_last * u j_last) ∧
    (s_last ≠ 0 →
      (d : ℤ) * v i_last_fin = s_last * u j₀ + t_last * u j_last ∧
      C (v i_last_fin) * Y₀ - C (u j_last) * E_Y = C s_last * V ∧
      C (v i_last_fin) * Q_AY₀ - C (u j_last) * E_Q = C s_last * Q_AV) := by
  intro pb x i₀ i₁ i_last i_last_fin j₀ j_last M s_last t_last A B V Γ Y₀ Q_AY₀ Q_ΓY₀ Q_ΓB₀ E_Y E_Q Q_ΓEY
  have hdeg : 3 ≤ P.natDegree := by omega
  have hdrop := degree_drop_adjugate_elimination_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hdeg_EY : E_Y.natDegree ≤ P.natDegree - 2 := hdrop.1
  have hdeg_EQ : E_Q.natDegree ≤ P.natDegree - 3 := hdrop.2.1
  have hcoeff_EQ : E_Q.coeff (P.natDegree - 3) = a i_last_fin * E_Y.coeff (P.natDegree - 2) :=
    hdrop.2.2.2.2.1
  have hsyz_codim := codim_one_multiplier_quotient_syzygy hmonic hdeg N r b v u A Q_AB Q_AV Q_ΓB hQ_AB hQ_AV hQ_ΓB
  have hdeg_QΓB₀ : Q_ΓB₀.natDegree ≤ P.natDegree - 3 := hsyz_codim.2.1
  have hcoeff_QΓB₀ : Q_ΓB₀.coeff (P.natDegree - 3) = u j_last * b i_last_fin := hsyz_codim.2.2.1
  have hQΓB_eq : Q_ΓB = C (v i_last_fin) - Q_ΓB₀ := hsyz_codim.2.2.2.1
  have hplucker := codim_one_adjugate_plucker_identities hmonic hdeg d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hdeg_QΓY₀ : Q_ΓY₀.natDegree ≤ P.natDegree - 3 := hplucker.2.2.2.2.2.2.1
  have hcoeff_QΓY₀ : Q_ΓY₀.coeff (P.natDegree - 3) = u j_last * s_last := hplucker.2.2.2.2.2.2.2.1
  have hEY_plucker1 : (C (s_last * v i_last_fin) + Q_ΓEY) * Y₀ - Q_ΓY₀ * E_Y = C (s_last ^ 2) * V :=
    hplucker.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEY_plucker2 : (C (s_last * v i_last_fin) + Q_ΓEY) * Q_AY₀ - Q_ΓY₀ * E_Q = C (s_last ^ 2) * Q_AV :=
    hplucker.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmat := degree_drop_codim_one_matrix_identities hmonic hdeg d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hVEQ_eq : V * E_Q - E_Y * Q_AV = C r * (C (s_last * v i_last_fin) + Q_ΓEY) := hmat.2.1
  have hd_det : C (d : ℤ) * (C (s_last * v i_last_fin) + Q_ΓEY) =
      C (s_last ^ 2) * Γ - (C s_last * X - C t_last) * Q_ΓY₀ := hmat.2.2
  have hcoeff_Γ : ∀ k : ℕ, Γ.coeff k = if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [Γ]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hdeg_Γ : Γ.natDegree ≤ P.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hcoeff_Γ m, dif_neg (by omega)]
  have hdeg_ΓEY_lt : (Γ * E_Y).degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero]
    by_cases h0 : Γ * E_Y = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0, Nat.cast_lt]
      have hle : (Γ * E_Y).natDegree ≤ (P.natDegree - 2) + (P.natDegree - 2) :=
        (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_Γ hdeg_EY)
      omega
  have hQΓEY_zero : Q_ΓEY = 0 := by
    dsimp [Q_ΓEY]
    exact Polynomial.divByMonic_eq_zero_iff hmonic |>.mpr hdeg_ΓEY_lt
  have hsub3 : P.natDegree - 3 = 0 := by omega
  have hsub2 : P.natDegree - 2 = 1 := by omega
  have hQΓY₀_const : Q_ΓY₀ = C (u j_last * s_last) := by
    have h0 : Q_ΓY₀.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ← hsub3, hcoeff_QΓY₀]
  have hQΓB₀_const : Q_ΓB₀ = C (u j_last * b i_last_fin) := by
    have h0 : Q_ΓB₀.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ← hsub3, hcoeff_QΓB₀]
  have hQΓB_const : Q_ΓB = C (v i_last_fin - u j_last * b i_last_fin) := by
    rw [hQΓB_eq, hQΓB₀_const, ← C_sub]
  have hEQ_const : E_Q = C (a i_last_fin * E_Y.coeff 1) := by
    have h0 : E_Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ← hsub3, hcoeff_EQ, hsub2]
  have hVEQ_cubic : V * E_Q - E_Y * Q_AV = C (r * s_last * v i_last_fin) := by
    rw [hVEQ_eq, hQΓEY_zero, add_zero, ← C_mul, mul_assoc]
  have hd_s_v : (d : ℤ) * s_last * v i_last_fin = s_last * (s_last * u j₀ + t_last * u j_last) := by
    have h0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hd_det
    have hX0 : (C s_last * X * Q_ΓY₀).coeff 0 = 0 := by
      have hcomm : C s_last * X * Q_ΓY₀ = X * (C s_last * Q_ΓY₀) := by ring
      rw [hcomm, coeff_X_mul_zero]
    rw [hQΓEY_zero, add_zero, ← C_mul, coeff_C_zero, coeff_sub, coeff_C_mul, hcoeff_Γ 0,
      dif_pos (by omega), sub_mul, coeff_sub, hX0, zero_sub, hQΓY₀_const,
      coeff_C_mul, coeff_C_zero] at h0
    change (d : ℤ) * (s_last * v i_last_fin) = s_last ^ 2 * u j₀ - -(t_last * (u j_last * s_last)) at h0
    linear_combination h0
  refine ⟨hQΓEY_zero, hQΓY₀_const, hQΓB₀_const, hQΓB_const, hEQ_const, hVEQ_cubic, hd_s_v, ?_⟩
  intro hs_ne
  have hdv_eq : (d : ℤ) * v i_last_fin = s_last * u j₀ + t_last * u j_last := by
    apply mul_left_cancel₀ hs_ne
    linear_combination hd_s_v
  have hpl1_s : C s_last * (C (v i_last_fin) * Y₀ - C (u j_last) * E_Y) =
      C s_last * (C s_last * V) := by
    have hp1 := hEY_plucker1
    rw [hQΓEY_zero, add_zero, hQΓY₀_const, C_mul, C_mul, sq, C_mul] at hp1
    linear_combination hp1
  have hpl1 : C (v i_last_fin) * Y₀ - C (u j_last) * E_Y = C s_last * V := by
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hpl1_s
    rw [coeff_C_mul, coeff_C_mul] at hk
    exact mul_left_cancel₀ hs_ne hk
  have hpl2_s : C s_last * (C (v i_last_fin) * Q_AY₀ - C (u j_last) * E_Q) =
      C s_last * (C s_last * Q_AV) := by
    have hp2 := hEY_plucker2
    rw [hQΓEY_zero, add_zero, hQΓY₀_const, C_mul, C_mul, sq, C_mul] at hp2
    linear_combination hp2
  have hpl2 : C (v i_last_fin) * Q_AY₀ - C (u j_last) * E_Q = C s_last * Q_AV := by
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hpl2_s
    rw [coeff_C_mul, coeff_C_mul] at hk
    exact mul_left_cancel₀ hs_ne hk
  exact ⟨hdv_eq, hpl1, hpl2⟩

/-- **Sublinear Outer-Product Bound for Codimension-1 Multiplier and Dual Coordinates**:
For any degree `g ≥ 2`, if `(B₁ : ℤ) * |b j| ≤ (C_P : ℤ) * (1 + |N|)` and
`|v i| ^ (g - 1) ≤ (C_P : ℤ) * (B₁ : ℤ)`, then for all `i, j : Fin g`:
`(B₁ : ℤ) ^ (g - 2) * |v i * b j| ^ (g - 1) ≤ (C_P : ℤ) ^ g * (1 + |N|) ^ (g - 1)`.
For `g ≥ 3`, the exponent `g - 2 ≥ 1` on `B₁` is strictly positive, so `|v i * b j| = O(M / B₁^{(g-2)/(g-1)}) = o(M)`
across the entire middle-divisor range `d > (C₁ + 1) * M`. -/
theorem codim_one_outer_product_bound {g : ℕ} (hdeg : 2 ≤ g) (B₁ C_P : ℕ) (N : ℤ)
    (b v : Fin g → ℤ)
    (hb : ∀ j : Fin g, (B₁ : ℤ) * |b j| ≤ (C_P : ℤ) * (1 + |N|))
    (hv : ∀ i : Fin g, |v i| ^ (g - 1) ≤ (C_P : ℤ) * (B₁ : ℤ))
    (i j : Fin g) :
    (B₁ : ℤ) ^ (g - 2) * |v i * b j| ^ (g - 1) ≤ (C_P : ℤ) ^ g * (1 + |N|) ^ (g - 1) := by
  have hB₁_pow : (B₁ : ℤ) ^ (g - 2) * (B₁ : ℤ) = (B₁ : ℤ) ^ (g - 1) := by
    have h_idx : g - 2 + 1 = g - 1 := by omega
    rw [← pow_succ, h_idx]
  have hCP_pow : (C_P : ℤ) * (C_P : ℤ) ^ (g - 1) = (C_P : ℤ) ^ g := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hbj_pow : ((B₁ : ℤ) * |b j|) ^ (g - 1) ≤ ((C_P : ℤ) * (1 + |N|)) ^ (g - 1) :=
    pow_le_pow_left₀ (by positivity) (hb j) (g - 1)
  calc (B₁ : ℤ) ^ (g - 2) * |v i * b j| ^ (g - 1)
      = (B₁ : ℤ) ^ (g - 2) * |v i| ^ (g - 1) * |b j| ^ (g - 1) := by
        rw [abs_mul, mul_pow, mul_assoc]
    _ ≤ (B₁ : ℤ) ^ (g - 2) * ((C_P : ℤ) * (B₁ : ℤ)) * |b j| ^ (g - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (hv i) (by positivity)
    _ = (C_P : ℤ) * ((B₁ : ℤ) ^ (g - 2) * (B₁ : ℤ)) * |b j| ^ (g - 1) := by ring
    _ = (C_P : ℤ) * ((B₁ : ℤ) * |b j|) ^ (g - 1) := by
        rw [hB₁_pow, mul_pow, mul_assoc]
    _ ≤ (C_P : ℤ) * ((C_P : ℤ) * (1 + |N|)) ^ (g - 1) :=
        mul_le_mul_of_nonneg_left hbj_pow (by positivity)
    _ = ((C_P : ℤ) * (C_P : ℤ) ^ (g - 1)) * (1 + |N|) ^ (g - 1) := by
        rw [mul_pow, mul_assoc]
    _ = (C_P : ℤ) ^ g * (1 + |N|) ^ (g - 1) := by rw [hCP_pow]

/-- **Codimension-1 Scaled Dual Polynomial System `(A, Z_B)` and Euclidean Remainder Modulo `P`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2`, any quotient identity
`A * B - C r * (X - C N) = P * Q_{AB}`, and any index `m : Fin g`, the `v m`-scaled dual polynomial
`Z_B = C (v m) * B` satisfies:
1. `∀ j : Fin g, Z_B.coeff j = v m * b j`,
2. `A * Z_B - C (r * v m) * (X - C N) = P * (C (v m) * Q_{AB})`,
3. `(A * Z_B) /ₘ P = C (v m) * Q_{AB}`,
4. `(A * Z_B) %ₘ P = C (r * v m) * (X - C N)`,
5. `((A * Z_B) %ₘ P).coeff 1 = r * v m`,
6. `((A * Z_B) %ₘ P).coeff 0 = - (r * v m * N)`,
7. `∀ k ≥ 2, ((A * Z_B) %ₘ P).coeff k = 0`. -/
theorem codim_one_scaled_dual_poly_system {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (Q_AB : ℤ[X]) (m : Fin P.natDegree)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let Z_B : ℤ[X] := C (v m) * B
    (∀ j : Fin P.natDegree, Z_B.coeff (j : ℕ) = v m * b j) ∧
    A * Z_B - C (r * v m) * (X - C N) = P * (C (v m) * Q_AB) ∧
    (A * Z_B) /ₘ P = C (v m) * Q_AB ∧
    (A * Z_B) %ₘ P = C (r * v m) * (X - C N) ∧
    ((A * Z_B) %ₘ P).coeff 1 = r * v m ∧
    ((A * Z_B) %ₘ P).coeff 0 = - (r * v m * N) ∧
    (∀ k : ℕ, 2 ≤ k → ((A * Z_B) %ₘ P).coeff k = 0) := by
  intro A B Z_B
  have hcoeff_B : ∀ k : ℕ, B.coeff k = if hk : k < P.natDegree then b ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hZB_coeff : ∀ j : Fin P.natDegree, Z_B.coeff (j : ℕ) = v m * b j := by
    intro j
    dsimp [Z_B]
    rw [coeff_C_mul, hcoeff_B (j : ℕ), dif_pos j.isLt]
  have hsys : A * Z_B - C (r * v m) * (X - C N) = P * (C (v m) * Q_AB) := by
    dsimp [Z_B]
    have hAB : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
    rw [C_mul]
    linear_combination C (v m) * hAB
  let R_lin : ℤ[X] := C (r * v m) * (X - C N)
  have hrel : R_lin + P * (C (v m) * Q_AB) = A * Z_B := by
    dsimp [R_lin]
    linear_combination - hsys
  have hdeg_Rlin_lt : R_lin.degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero]
    by_cases hR0 : R_lin = 0
    · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      have hle : R_lin.natDegree ≤ 1 := by
        dsimp [R_lin]
        refine (natDegree_C_mul_le _ _).trans ?_
        refine (natDegree_sub_le _ _).trans ?_
        rw [natDegree_X, natDegree_C]; omega
      omega
  have hdiv_mod := div_modByMonic_unique (C (v m) * Q_AB) R_lin hmonic ⟨hrel, hdeg_Rlin_lt⟩
  have hmod_eq : (A * Z_B) %ₘ P = C (r * v m) * (X - C N) := hdiv_mod.2
  refine ⟨hZB_coeff, hsys, hdiv_mod.1, hmod_eq, ?_, ?_, ?_⟩
  · rw [hmod_eq, mul_sub, coeff_sub, coeff_C_mul, coeff_X_one, mul_one,
      ← C_mul, Polynomial.coeff_C_of_ne_zero (by decide), sub_zero]
  · rw [hmod_eq, mul_sub, coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero,
      ← C_mul, coeff_C_zero, zero_sub]
  · intro k hk
    have hk1 : (1 : ℕ) ≠ k := by omega
    have hk0 : k ≠ 0 := by omega
    rw [hmod_eq, mul_sub, coeff_sub, coeff_C_mul, coeff_X, if_neg hk1, mul_zero,
      ← C_mul, Polynomial.coeff_C_of_ne_zero hk0, sub_self]

/-- **Uniqueness of `(r * v m, N, v m, b, Q_{AB}, d)` from `(a, Z_B)`**:
If two bilinear root factorizations with the same primal vector `a` and the same scaled dual
polynomial `Z_B = C (v₁ m) * B₁ = C (v₂ m) * B₂` have `r₁ ≠ 0` and `v₁ m ≠ 0`, then:
1. `r₁ * v₁ m = r₂ * v₂ m` and `N₁ = N₂`,
2. `C (v₁ m) * Q₁ = C (v₂ m) * Q₂`,
3. If `r₁ = r₂`, then `v₁ m = v₂ m`, `b₁ = b₂`, `Q₁ = Q₂`, and `d₁ = d₂`. -/
theorem unique_of_codim_one_scaled_dual_poly {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 2 ≤ P.natDegree) (d₁ d₂ : ℕ) (N₁ N₂ r₁ r₂ : ℤ)
    (a b₁ b₂ v₁ v₂ : Fin P.natDegree → ℤ) (Q₁ Q₂ : ℤ[X]) (m : Fin P.natDegree)
    (hr₁ : r₁ ≠ 0) (hv₁ : v₁ m ≠ 0)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₂ : ℤ) * r₂)
    (hQ₁ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q₁)
    (hQ₂ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q₂)
    (hZB : C (v₁ m) * (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) =
      C (v₂ m) * (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ))) :
    r₁ * v₁ m = r₂ * v₂ m ∧
    N₁ = N₂ ∧
    C (v₁ m) * Q₁ = C (v₂ m) * Q₂ ∧
    (r₁ = r₂ → v₁ m = v₂ m ∧ b₁ = b₂ ∧ Q₁ = Q₂ ∧ d₁ = d₂) := by
  have hsys₁ := codim_one_scaled_dual_poly_system hmonic hdeg N₁ r₁ a b₁ v₁ Q₁ m hQ₁
  have hsys₂ := codim_one_scaled_dual_poly_system hmonic hdeg N₂ r₂ a b₂ v₂ Q₂ m hQ₂
  let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
  let B₁ : ℤ[X] := ∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)
  let B₂ : ℤ[X] := ∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)
  have hAZB : A * (C (v₁ m) * B₁) = A * (C (v₂ m) * B₂) := by rw [hZB]
  have hrv : r₁ * v₁ m = r₂ * v₂ m := by
    have hc1 := hsys₁.2.2.2.2.1
    have hc2 := hsys₂.2.2.2.2.1
    change ((A * (C (v₁ m) * B₁)) %ₘ P).coeff 1 = r₁ * v₁ m at hc1
    change ((A * (C (v₂ m) * B₂)) %ₘ P).coeff 1 = r₂ * v₂ m at hc2
    rw [← hc1, ← hc2, hAZB]
  have hrv_ne : r₁ * v₁ m ≠ 0 := mul_ne_zero hr₁ hv₁
  have hN : N₁ = N₂ := by
    have hc0₁ := hsys₁.2.2.2.2.2.1
    have hc0₂ := hsys₂.2.2.2.2.2.1
    change ((A * (C (v₁ m) * B₁)) %ₘ P).coeff 0 = - (r₁ * v₁ m * N₁) at hc0₁
    change ((A * (C (v₂ m) * B₂)) %ₘ P).coeff 0 = - (r₂ * v₂ m * N₂) at hc0₂
    have heq0 : - (r₁ * v₁ m * N₁) = - (r₂ * v₂ m * N₂) := by
      rw [← hc0₁, ← hc0₂, hAZB]
    have heq1 : (r₁ * v₁ m) * N₁ = (r₁ * v₁ m) * N₂ := by
      rw [hrv] at heq0 ⊢
      linarith
    exact mul_left_cancel₀ hrv_ne heq1
  have hQ_scaled : C (v₁ m) * Q₁ = C (v₂ m) * Q₂ := by
    have hd1 := hsys₁.2.2.1
    have hd2 := hsys₂.2.2.1
    change (A * (C (v₁ m) * B₁)) /ₘ P = C (v₁ m) * Q₁ at hd1
    change (A * (C (v₂ m) * B₂)) /ₘ P = C (v₂ m) * Q₂ at hd2
    rw [← hd1, ← hd2, hAZB]
  refine ⟨hrv, hN, hQ_scaled, fun hr_eq ↦ ?_⟩
  have hv_eq : v₁ m = v₂ m := by
    apply mul_left_cancel₀ hr₁
    rw [hrv, hr_eq]
  have hb_eq : b₁ = b₂ := by
    ext j
    have hj1 := hsys₁.1 j
    have hj2 := hsys₂.1 j
    change (C (v₁ m) * B₁).coeff (j : ℕ) = v₁ m * b₁ j at hj1
    change (C (v₂ m) * B₂).coeff (j : ℕ) = v₂ m * b₂ j at hj2
    have hcoeff_eq : v₁ m * b₁ j = v₁ m * b₂ j := by
      rw [← hj1, hZB, hj2, hv_eq]
    exact mul_left_cancel₀ hv₁ hcoeff_eq
  have hQ_eq : Q₁ = Q₂ := by
    ext k
    have hk := congr_arg (fun p : ℤ[X] ↦ p.coeff k) hQ_scaled
    rw [coeff_C_mul, coeff_C_mul, ← hv_eq] at hk
    exact mul_left_cancel₀ hv₁ hk
  have hd_eq : d₁ = d₂ := by
    have hnorm_eq : (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₁ := by
      rw [← hnorm₁, hnorm₂, hr_eq]
    exact_mod_cast mul_right_cancel₀ hr₁ hnorm_eq
  exact ⟨hv_eq, hb_eq, hQ_eq, hd_eq⟩

/-- **Joint Codimension-1 Scaled Polynomial System `(Z_V, Z_B)` with Sublinear Coefficient Bounds**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3`, defining `Z_V = C (b_{g-1}) * V` and
`Z_B = C (v_{g-1}) * B` with common leading coefficient `z_lead = v_{g-1} * b_{g-1}` yields:
1. `∀ i : Fin g, Z_V.coeff i = b_{g-1} * v i ∧ Z_B.coeff i = v_{g-1} * b i`,
2. For all `m : ℕ`, both `|Z_V.coeff m|` and `|Z_B.coeff m|` satisfy the sublinear outer-product bound
   `(B₁ : ℤ) ^ (g - 2) * |coeff| ^ (g - 1) ≤ (C_P : ℤ) ^ g * (1 + |N|) ^ (g - 1)`,
3. `Z_V.coeff (g - 1) = z_lead ∧ Z_B.coeff (g - 1) = z_lead`,
4. `(A * Z_B) /ₘ P = C (v_{g-1}) * Q_{AB}` and `(A * Z_B) %ₘ P = C (r * v_{g-1}) * (X - C N)`,
5. `(A * Z_V) /ₘ P = C (b_{g-1}) * Q_{AV}` and `(A * Z_V) %ₘ P = C (r * b_{g-1}) * Γ`,
6. `Z_B * ((A * Z_V) /ₘ P) - Z_V * ((A * Z_B) /ₘ P) = C (z_lead * r) * Q_{ΓB}`,
7. `(Z_B * ((A * Z_V) /ₘ P) - Z_V * ((A * Z_B) /ₘ P)).natDegree ≤ g - 3`. -/
theorem codim_one_joint_scaled_poly_system {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 3 ≤ P.natDegree) (B₁ C_P : ℕ) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hb : ∀ j : Fin P.natDegree, (B₁ : ℤ) * |b j| ≤ (C_P : ℤ) * (1 + |N|))
    (hv : ∀ i : Fin P.natDegree, |v i| ^ (P.natDegree - 1) ≤ (C_P : ℤ) * (B₁ : ℤ))
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB) :
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Z_V : ℤ[X] := C (b i_last) * V
    let Z_B : ℤ[X] := C (v i_last) * B
    let z_lead : ℤ := v i_last * b i_last
    (∀ i : Fin P.natDegree, Z_V.coeff (i : ℕ) = b i_last * v i ∧ Z_B.coeff (i : ℕ) = v i_last * b i) ∧
    (∀ m : ℕ,
      (B₁ : ℤ) ^ (P.natDegree - 2) * |Z_V.coeff m| ^ (P.natDegree - 1) ≤
        (C_P : ℤ) ^ P.natDegree * (1 + |N|) ^ (P.natDegree - 1) ∧
      (B₁ : ℤ) ^ (P.natDegree - 2) * |Z_B.coeff m| ^ (P.natDegree - 1) ≤
        (C_P : ℤ) ^ P.natDegree * (1 + |N|) ^ (P.natDegree - 1)) ∧
    Z_V.coeff (P.natDegree - 1) = z_lead ∧
    Z_B.coeff (P.natDegree - 1) = z_lead ∧
    (A * Z_B) /ₘ P = C (v i_last) * Q_AB ∧
    (A * Z_B) %ₘ P = C (r * v i_last) * (X - C N) ∧
    (A * Z_V) /ₘ P = C (b i_last) * Q_AV ∧
    (A * Z_V) %ₘ P = C (r * b i_last) * Γ ∧
    Z_B * ((A * Z_V) /ₘ P) - Z_V * ((A * Z_B) /ₘ P) = C (z_lead * r) * Q_ΓB ∧
    (Z_B * ((A * Z_V) /ₘ P) - Z_V * ((A * Z_B) /ₘ P)).natDegree ≤ P.natDegree - 3 := by
  intro i_last A B V Γ Z_V Z_B z_lead
  have hZB_sys := codim_one_scaled_dual_poly_system hmonic (by omega) N r a b v Q_AB i_last hQ_AB
  have hsyz_codim := codim_one_multiplier_quotient_syzygy hmonic hdeg N r b v u A Q_AB Q_AV Q_ΓB hQ_AB hQ_AV hQ_ΓB
  have hBQAV : B * Q_AV - V * Q_AB = C r * Q_ΓB := hsyz_codim.1
  have hdeg_QΓB₀ : ((Γ * B) /ₘ P).natDegree ≤ P.natDegree - 3 := hsyz_codim.2.1
  have hQΓB_eq : Q_ΓB = C (v i_last) - (Γ * B) /ₘ P := hsyz_codim.2.2.2.1
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Γ : ∀ k : ℕ, Γ.coeff k = if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [Γ]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hZV_ZB_fin : ∀ i : Fin P.natDegree,
      Z_V.coeff (i : ℕ) = b i_last * v i ∧ Z_B.coeff (i : ℕ) = v i_last * b i := by
    intro i
    dsimp [Z_V, Z_B, V, B]
    rw [coeff_C_mul, coeff_C_mul, hcoeff_poly v (i : ℕ), hcoeff_poly b (i : ℕ),
      dif_pos i.isLt, dif_pos i.isLt]
    exact ⟨rfl, rfl⟩
  have hbound : ∀ m : ℕ,
      (B₁ : ℤ) ^ (P.natDegree - 2) * |Z_V.coeff m| ^ (P.natDegree - 1) ≤
        (C_P : ℤ) ^ P.natDegree * (1 + |N|) ^ (P.natDegree - 1) ∧
      (B₁ : ℤ) ^ (P.natDegree - 2) * |Z_B.coeff m| ^ (P.natDegree - 1) ≤
        (C_P : ℤ) ^ P.natDegree * (1 + |N|) ^ (P.natDegree - 1) := by
    intro m
    by_cases hm : m < P.natDegree
    · obtain ⟨h1, h2⟩ := hZV_ZB_fin ⟨m, hm⟩
      rw [h1, h2, mul_comm (b i_last) (v ⟨m, hm⟩)]
      exact ⟨codim_one_outer_product_bound (by omega) B₁ C_P N b v hb hv ⟨m, hm⟩ i_last,
        codim_one_outer_product_bound (by omega) B₁ C_P N b v hb hv i_last ⟨m, hm⟩⟩
    · dsimp [Z_V, Z_B, V, B]
      have hpow0 : (0 : ℤ) ^ (P.natDegree - 1) = 0 := zero_pow (by omega)
      rw [coeff_C_mul, coeff_C_mul, hcoeff_poly v m, hcoeff_poly b m, dif_neg hm, dif_neg hm,
        mul_zero, mul_zero, abs_zero, hpow0, mul_zero]
      have hnonneg : 0 ≤ (C_P : ℤ) ^ P.natDegree * (1 + |N|) ^ (P.natDegree - 1) := by positivity
      exact ⟨hnonneg, hnonneg⟩
  have hlead_V : Z_V.coeff (P.natDegree - 1) = z_lead := by
    have h1 := (hZV_ZB_fin i_last).1
    dsimp [i_last, z_lead] at h1 ⊢
    linarith
  have hlead_B : Z_B.coeff (P.natDegree - 1) = z_lead := by
    have h2 := (hZV_ZB_fin i_last).2
    dsimp [i_last, z_lead] at h2 ⊢
    exact h2
  have hdeg_Γ : Γ.natDegree ≤ P.natDegree - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hcoeff_Γ m, dif_neg (by omega)]
  let R_V : ℤ[X] := C (r * b i_last) * Γ
  have hAZV_rel : R_V + P * (C (b i_last) * Q_AV) = A * Z_V := by
    dsimp [R_V, Z_V]
    have hAV : A * V - C r * Γ = P * Q_AV := hQ_AV
    rw [C_mul]
    linear_combination - C (b i_last) * hAV
  have hdeg_RV_lt : R_V.degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero]
    by_cases hR0 : R_V = 0
    · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      have hle : R_V.natDegree ≤ P.natDegree - 2 :=
        (natDegree_C_mul_le _ _).trans hdeg_Γ
      omega
  have hAZV_div_mod := div_modByMonic_unique (C (b i_last) * Q_AV) R_V hmonic ⟨hAZV_rel, hdeg_RV_lt⟩
  have hAZB_div : (A * Z_B) /ₘ P = C (v i_last) * Q_AB := hZB_sys.2.2.1
  have hAZB_mod : (A * Z_B) %ₘ P = C (r * v i_last) * (X - C N) := hZB_sys.2.2.2.1
  have hAZV_div : (A * Z_V) /ₘ P = C (b i_last) * Q_AV := hAZV_div_mod.1
  have hAZV_mod : (A * Z_V) %ₘ P = C (r * b i_last) * Γ := hAZV_div_mod.2
  have hsyz_Z : Z_B * ((A * Z_V) /ₘ P) - Z_V * ((A * Z_B) /ₘ P) = C (z_lead * r) * Q_ΓB := by
    rw [hAZV_div, hAZB_div]
    dsimp [Z_B, Z_V, z_lead]
    rw [C_mul, C_mul]
    linear_combination C (v i_last) * C (b i_last) * hBQAV
  have hdeg_QΓB : Q_ΓB.natDegree ≤ P.natDegree - 3 := by
    rw [hQΓB_eq]
    refine (natDegree_sub_le _ _).trans (max_le ?_ hdeg_QΓB₀)
    rw [natDegree_C]; exact Nat.zero_le _
  have hdeg_syz_Z : (Z_B * ((A * Z_V) /ₘ P) - Z_V * ((A * Z_B) /ₘ P)).natDegree ≤ P.natDegree - 3 := by
    rw [hsyz_Z]
    exact (natDegree_C_mul_le _ _).trans hdeg_QΓB
  exact ⟨hZV_ZB_fin, hbound, hlead_V, hlead_B, hAZB_div, hAZB_mod, hAZV_div, hAZV_mod, hsyz_Z, hdeg_syz_Z⟩

/-- **Master Injective Codimension-1 Sublinear Scaled Parametrization of Divisors `(d, N)`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 2` with `IsDomain (AdjoinRoot P)`, there exists
a constant `C_P ≥ 1` such that every pair `(d, N)` with `d ≥ 1` and `(d : ℤ) ∣ P.eval N` is
injectively parametrized by a tuple `(r, a, z)` (`1 ≤ r.natAbs ≤ C_P`, `a, z : Fin g → ℤ`) where:
1. `1 ≤ B₁`, `B₁ ^ g ≤ d < (B₁ + 1) ^ g`, `(∃ i, a i ≠ 0)`, and `∀ i, |a i| ≤ B₁`,
2. `∀ j, (B₁ : ℤ) ^ (g - 2) * |z j| ^ (g - 1) ≤ (C_P : ℤ) ^ g * (1 + |N|) ^ (g - 1)`,
3. For `A = ∑ i, C (a i) * X ^ i` and `Z_B = ∑ j, C (z j) * X ^ j`, the remainder `R = (A * Z_B) %ₘ P`
   satisfies `R.coeff 1 ≠ 0`, `R.coeff 0 = - (R.coeff 1 * N)`, and `∀ k ≥ 2, R.coeff k = 0`,
4. `Algebra.norm ℤ (∑ i, a i • θ ^ i) = (d : ℤ) * r`, so `(r, a, z)` uniquely determines `(d, N)`. -/
theorem exists_injective_codim_one_scaled_system {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 2 ≤ P.natDegree) :
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B₁ : ℕ) (r : ℤ) (a z : Fin P.natDegree → ℤ),
        1 ≤ B₁ ∧ B₁ ^ P.natDegree ≤ d ∧ d < (B₁ + 1) ^ P.natDegree ∧
        1 ≤ r.natAbs ∧ r.natAbs ≤ C_P ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B₁ : ℤ)) ∧
        (∀ j, (B₁ : ℤ) ^ (P.natDegree - 2) * |z j| ^ (P.natDegree - 1) ≤
          (C_P : ℤ) ^ P.natDegree * (1 + |N|) ^ (P.natDegree - 1)) ∧
        Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r ∧
        let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
        let Z_B : ℤ[X] := ∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ)
        ((A * Z_B) %ₘ P).coeff 1 ≠ 0 ∧
        r ∣ ((A * Z_B) %ₘ P).coeff 1 ∧
        ((A * Z_B) %ₘ P).coeff 0 = - (((A * Z_B) %ₘ P).coeff 1 * N) ∧
        (∀ k : ℕ, 2 ≤ k → ((A * Z_B) %ₘ P).coeff k = 0) := by
  obtain ⟨C_P, hCP_pos, h_sys⟩ := exists_complete_order_ideal_system hmonic hdeg
  refine ⟨C_P, hCP_pos, fun d hd N hPN ↦ ?_⟩
  obtain ⟨B₁, B₂, a, b, v, u, r, hB₁_pos, hB₁_le, hd_lt₁, _, _, _, ha_ne, ha_le, hb_le, _,
    _, _, hv_ne, _, hv_pow_le, hr_pos, hr_le, _, _, hnorm_x, hmul_β, _, _⟩ := h_sys d hd N hPN
  rcases hv_ne with ⟨m, hvm_ne⟩
  let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
  let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
  have hmk_A : AdjoinRoot.mk P A = ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ) := by
    dsimp [A]; rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_B : AdjoinRoot.mk P B = ∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ) := by
    dsimp [B]; rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_diff : AdjoinRoot.mk P (A * B - C r * (X - C N)) = 0 := by
    rw [map_sub, map_mul, map_mul, map_sub, hmk_A, hmk_B, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C]
    have hr_smul : AdjoinRoot.of P r * (AdjoinRoot.root P - AdjoinRoot.of P N) =
        r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
      rw [Algebra.smul_def]; rfl
    rw [hr_smul, hmul_β, sub_self]
  rcases AdjoinRoot.mk_eq_zero.mp hmk_diff with ⟨Q_AB, hQ_AB⟩
  let z : Fin P.natDegree → ℤ := fun j ↦ v m * b j
  have hz_bound : ∀ j : Fin P.natDegree,
      (B₁ : ℤ) ^ (P.natDegree - 2) * |z j| ^ (P.natDegree - 1) ≤
        (C_P : ℤ) ^ P.natDegree * (1 + |N|) ^ (P.natDegree - 1) :=
    fun j ↦ codim_one_outer_product_bound hdeg B₁ C_P N b v hb_le hv_pow_le m j
  have hscaled := codim_one_scaled_dual_poly_system hmonic hdeg N r a b v Q_AB m hQ_AB
  let Z_B : ℤ[X] := ∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ)
  have hZB_eq : Z_B = C (v m) * B := by
    dsimp [Z_B, B, z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [← mul_assoc, ← C_mul]
  have hr_ne : r ≠ 0 := by omega
  have hrv_ne : r * v m ≠ 0 := mul_ne_zero hr_ne hvm_ne
  have hc1 : ((A * Z_B) %ₘ P).coeff 1 = r * v m := by
    rw [hZB_eq]; exact hscaled.2.2.2.2.1
  have hc0 : ((A * Z_B) %ₘ P).coeff 0 = - (r * v m * N) := by
    rw [hZB_eq]; exact hscaled.2.2.2.2.2.1
  have hck : ∀ k : ℕ, 2 ≤ k → ((A * Z_B) %ₘ P).coeff k = 0 := by
    intro k hk; rw [hZB_eq]; exact hscaled.2.2.2.2.2.2 k hk
  refine ⟨B₁, r, a, z, hB₁_pos, hB₁_le, hd_lt₁, hr_pos, hr_le, ha_ne, ha_le, hz_bound, hnorm_x,
    ?_, ?_, ?_, hck⟩
  · rw [hc1]; exact hrv_ne
  · rw [hc1]; exact dvd_mul_right r (v m)
  · rw [hc0, hc1]

/-- **Uniqueness of `(d, N)` from `(r, a, z)` in `exists_injective_codim_one_scaled_system`**:
If two divisor-root pairs `(d₁, N₁)` and `(d₂, N₂)` produce the same `(r, a, z)` satisfying the
conclusions of `exists_injective_codim_one_scaled_system`, then `d₁ = d₂` and `N₁ = N₂`. -/
theorem unique_d_N_of_codim_one_scaled_az {P : ℤ[X]}
    (d₁ d₂ : ℕ) (N₁ N₂ r : ℤ) (a z : Fin P.natDegree → ℤ)
    (hr : r ≠ 0)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d₂ : ℤ) * r)
    (hc1_ne : (((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ))) %ₘ P).coeff 1 ≠ 0)
    (hc0₁ : (((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ))) %ₘ P).coeff 0 =
      - ((((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
        (∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ))) %ₘ P).coeff 1 * N₁))
    (hc0₂ : (((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ))) %ₘ P).coeff 0 =
      - ((((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
        (∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ))) %ₘ P).coeff 1 * N₂)) :
    d₁ = d₂ ∧ N₁ = N₂ := by
  have hd_eq : d₁ = d₂ := by
    have h1 : (d₁ : ℤ) * r = (d₂ : ℤ) * r := hnorm₁.symm.trans hnorm₂
    exact_mod_cast mul_right_cancel₀ hr h1
  have hN_eq : N₁ = N₂ := by
    have h2 : - ((((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
        (∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ))) %ₘ P).coeff 1 * N₁) =
      - ((((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
        (∑ j : Fin P.natDegree, C (z j) * X ^ (j : ℕ))) %ₘ P).coeff 1 * N₂) :=
      hc0₁.symm.trans hc0₂
    exact mul_left_cancel₀ hc1_ne (neg_inj.mp h2)
  exact ⟨hd_eq, hN_eq⟩

/-- **`N`-Free Elimination of the Cross-Syzygy Remainder `(Γ * B) %ₘ P`**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` and any cross-syzygy
`(X - C N) * V - Γ * B = P * Q_{ΓB}` (where `V = ∑ i : Fin g, C (v i) * X ^ i`,
`B = ∑ i : Fin g, C (b i) * X ^ i`, `Γ = ∑ j : Fin (g - 1), C (u j) * X ^ j`, and
`W_V = X * V - C (v_{g-1}) * P`), for every `m, i, j : Fin g`:
1. `v m * N = W_V.coeff m - ((Γ * B) %ₘ P).coeff m`,
2. `C (v m) * ((Γ * B) %ₘ P) - C (((Γ * B) %ₘ P).coeff m) * V = C (v m) * W_V - C (W_V.coeff m) * V`,
3. `v j * ((Γ * B) %ₘ P).coeff i - v i * ((Γ * B) %ₘ P).coeff j = v j * W_V.coeff i - v i * W_V.coeff j`. -/
theorem codim_one_remainder_N_elimination {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg : 3 ≤ P.natDegree) (N : ℤ)
    (b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_ΓB : ℤ[X])
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB) :
    let i_last : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let W_V : ℤ[X] := X * V - C (v i_last) * P
    (∀ m : Fin P.natDegree, v m * N = W_V.coeff (m : ℕ) - ((Γ * B) %ₘ P).coeff (m : ℕ)) ∧
    (∀ m : Fin P.natDegree,
      C (v m) * ((Γ * B) %ₘ P) - C (((Γ * B) %ₘ P).coeff (m : ℕ)) * V =
        C (v m) * W_V - C (W_V.coeff (m : ℕ)) * V) ∧
    (∀ i j : Fin P.natDegree,
      v j * ((Γ * B) %ₘ P).coeff (i : ℕ) - v i * ((Γ * B) %ₘ P).coeff (j : ℕ) =
        v j * W_V.coeff (i : ℕ) - v i * W_V.coeff (j : ℕ)) := by
  intro i_last B V Γ W_V
  have hsyz := codim_one_multiplier_quotient_syzygy hmonic hdeg N 0 b v u 0 0 0 Q_ΓB
    (by simp) (by simp) hQ_ΓB
  have hmod_ΓB : (Γ * B) %ₘ P = W_V - C N * V := hsyz.2.2.2.2.2
  have hcoeff_V : ∀ k : ℕ, V.coeff k = if hk : k < P.natDegree then v ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [V]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hm_coeff : ∀ m : Fin P.natDegree,
      ((Γ * B) %ₘ P).coeff (m : ℕ) = W_V.coeff (m : ℕ) - N * v m := by
    intro m
    rw [hmod_ΓB, coeff_sub, coeff_C_mul, hcoeff_V (m : ℕ), dif_pos m.isLt]
  have h1 : ∀ m : Fin P.natDegree, v m * N = W_V.coeff (m : ℕ) - ((Γ * B) %ₘ P).coeff (m : ℕ) := by
    intro m
    have hm := hm_coeff m
    linarith
  have h2 : ∀ m : Fin P.natDegree,
      C (v m) * ((Γ * B) %ₘ P) - C (((Γ * B) %ₘ P).coeff (m : ℕ)) * V =
        C (v m) * W_V - C (W_V.coeff (m : ℕ)) * V := by
    intro m
    rw [hm_coeff m, hmod_ΓB, C_sub, C_mul]
    ring
  have h3 : ∀ i j : Fin P.natDegree,
      v j * ((Γ * B) %ₘ P).coeff (i : ℕ) - v i * ((Γ * B) %ₘ P).coeff (j : ℕ) =
        v j * W_V.coeff (i : ℕ) - v i * W_V.coeff (j : ℕ) := by
    intro i j
    rw [hm_coeff i, hm_coeff j]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Exact Root-Evaluation Identities at `X = N` for Primal, Dual, Adjugate, and Codimension-1 Quotients**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` with `IsDomain (AdjoinRoot P)`, let
`m_a = A.eval N / d`, `m_u = Γ.eval N / d`, and `d' = P.eval N / d`. Evaluating the polynomial
quotient and degree-drop identities at `X = N` and cancelling `d ≥ 1` yields unconditionally:
1. `m_a * Y₀.eval N - d' * Q_{AY₀}.eval N = r`,
2. `B.eval N = - s_last * d'` and `Q_{AB}.eval N = - s_last * m_a`,
3. `V.eval N = m_u * Y₀.eval N - d' * Q_{ΓY₀}.eval N`,
4. `Q_{AV}.eval N = m_u * Q_{AY₀}.eval N - m_a * Q_{ΓY₀}.eval N`,
5. `E_Y.eval N = s_last ^ 2 * d' + b_{g-1} * Y₀.eval N` and
   `E_Q.eval N = s_last ^ 2 * m_a + b_{g-1} * Q_{AY₀}.eval N`,
6. `Q_{ΓB}.eval N = m_u * s_last` and
   `s_last * v_{g-1} + Q_{ΓE_Y}.eval N = s_last ^ 2 * m_u + b_{g-1} * Q_{ΓY₀}.eval N`. -/
theorem codim_one_eval_at_root_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 3 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hPN : (d : ℤ) ∣ P.eval N)
    (ha_dvd : (d : ℤ) ∣ (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)).eval N)
    (hu_dvd : (d : ℤ) ∣ (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)).eval N)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let Q_ΓY₀ : ℤ[X] := (Γ * Y₀) /ₘ P
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    let E_Q : ℤ[X] := C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB
    let Q_ΓEY : ℤ[X] := (Γ * E_Y) /ₘ P
    let m_a : ℤ := A.eval N / (d : ℤ)
    let m_u : ℤ := Γ.eval N / (d : ℤ)
    let d' : ℤ := P.eval N / (d : ℤ)
    m_a * Y₀.eval N - d' * Q_AY₀.eval N = r ∧
    B.eval N = - s_last * d' ∧
    Q_AB.eval N = - s_last * m_a ∧
    V.eval N = m_u * Y₀.eval N - d' * Q_ΓY₀.eval N ∧
    Q_AV.eval N = m_u * Q_AY₀.eval N - m_a * Q_ΓY₀.eval N ∧
    E_Y.eval N = s_last ^ 2 * d' + b i_last_fin * Y₀.eval N ∧
    E_Q.eval N = s_last ^ 2 * m_a + b i_last_fin * Q_AY₀.eval N ∧
    Q_ΓB.eval N = m_u * s_last ∧
    s_last * v i_last_fin + Q_ΓEY.eval N = s_last ^ 2 * m_u + b i_last_fin * Q_ΓY₀.eval N := by
  intro pb x i₀ i_last i_last_fin M s_last A B V Γ Y₀ Q_AY₀ Q_ΓY₀ E_Y E_Q Q_ΓEY m_a m_u d'
  have hadj := adjugate_quotient_bezout_identities hmonic (by omega) d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hAY₀_eq : A * Y₀ - C ((d : ℤ) * r) = P * Q_AY₀ := hadj.1
  have hd_QAB : C (d : ℤ) * Q_AB = (X - C N) * Q_AY₀ - C s_last * A := hadj.2.2.2.2.1
  have hdrop := degree_drop_adjugate_elimination_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hd_EY : C (d : ℤ) * E_Y = C (s_last ^ 2) * P - (C s_last * X - C (M.adjugate i_last ⟨1, by change 1 < P.natDegree; omega⟩)) * Y₀ :=
    hdrop.2.2.2.2.2.2.2.1
  have hd_EQ : C (d : ℤ) * E_Q = C (s_last ^ 2) * A - (C s_last * X - C (M.adjugate i_last ⟨1, by change 1 < P.natDegree; omega⟩)) * Q_AY₀ :=
    hdrop.2.2.2.2.2.2.2.2
  have hplucker := codim_one_adjugate_plucker_identities hmonic hdeg d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hΓY₀_eq : Γ * Y₀ - C (d : ℤ) * V = P * Q_ΓY₀ := hplucker.2.2.2.2.1
  have hΓQAY₀ : Γ * Q_AY₀ - C (d : ℤ) * Q_AV = A * Q_ΓY₀ := hplucker.2.2.2.2.2.2.2.2.1
  have hdQΓB : C (d : ℤ) * Q_ΓB = C s_last * Γ - (X - C N) * Q_ΓY₀ := hplucker.2.2.2.2.2.2.2.2.2.1
  have hmat := degree_drop_codim_one_matrix_identities hmonic hdeg d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hd_det : C (d : ℤ) * (C (s_last * v i_last_fin) + Q_ΓEY) =
      C (s_last ^ 2) * Γ - (C s_last * X - C (M.adjugate i_last ⟨1, by change 1 < P.natDegree; omega⟩)) * Q_ΓY₀ :=
    hmat.2.2
  have hdB : C (d : ℤ) * B = (X - C N) * Y₀ - C s_last * P := by
    have hlin := linear_multiplier_poly_identities hmonic (by omega) d hd N 0 0 x hx b (fun _ ↦ 0)
      (by simp) hdb (fun _ ↦ by simp)
    exact hlin.2.1
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hAN : (d : ℤ) * m_a = A.eval N := Int.mul_ediv_cancel' ha_dvd
  have hΓN : (d : ℤ) * m_u = Γ.eval N := Int.mul_ediv_cancel' hu_dvd
  have hPN_eq : (d : ℤ) * d' = P.eval N := Int.mul_ediv_cancel' hPN
  have hdb_last := hdb i_last_fin
  change (d : ℤ) * b i_last_fin =
    M.adjugate i_last ⟨1, by change 1 < P.natDegree; omega⟩ - s_last * N at hdb_last
  have h1 : m_a * Y₀.eval N - d' * Q_AY₀.eval N = r := by
    apply mul_left_cancel₀ hd_ne
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hAY₀_eq
    simp only [eval_sub, eval_mul, eval_C] at hev
    linear_combination hev + Y₀.eval N * hAN - Q_AY₀.eval N * hPN_eq
  have h2 : B.eval N = - s_last * d' := by
    apply mul_left_cancel₀ hd_ne
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hdB
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hev
    linear_combination hev + s_last * hPN_eq
  have h3 : Q_AB.eval N = - s_last * m_a := by
    apply mul_left_cancel₀ hd_ne
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hd_QAB
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hev
    linear_combination hev + s_last * hAN
  have h4 : V.eval N = m_u * Y₀.eval N - d' * Q_ΓY₀.eval N := by
    apply mul_left_cancel₀ hd_ne
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hΓY₀_eq
    simp only [eval_sub, eval_mul, eval_C] at hev
    linear_combination - hev - Y₀.eval N * hΓN + Q_ΓY₀.eval N * hPN_eq
  have h5 : Q_AV.eval N = m_u * Q_AY₀.eval N - m_a * Q_ΓY₀.eval N := by
    apply mul_left_cancel₀ hd_ne
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hΓQAY₀
    simp only [eval_sub, eval_mul, eval_C] at hev
    linear_combination - hev - Q_AY₀.eval N * hΓN + Q_ΓY₀.eval N * hAN
  have h6 : E_Y.eval N = s_last ^ 2 * d' + b i_last_fin * Y₀.eval N := by
    dsimp [E_Y]
    simp only [eval_sub, eval_mul, eval_C]
    rw [h2]
    ring
  have h7 : E_Q.eval N = s_last ^ 2 * m_a + b i_last_fin * Q_AY₀.eval N := by
    dsimp [E_Q]
    simp only [eval_sub, eval_mul, eval_C]
    rw [h3]
    ring
  have h8 : Q_ΓB.eval N = m_u * s_last := by
    apply mul_left_cancel₀ hd_ne
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hdQΓB
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hev
    linear_combination hev - s_last * hΓN
  have h9 : s_last * v i_last_fin + Q_ΓEY.eval N = s_last ^ 2 * m_u + b i_last_fin * Q_ΓY₀.eval N := by
    apply mul_left_cancel₀ hd_ne
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hd_det
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at hev
    linear_combination hev - s_last ^ 2 * hΓN - Q_ΓY₀.eval N * hdb_last
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **General-Degree Degree-Drop Euclidean Remainder and Cross-Minor Identities**:
For any monic polynomial `P : ℤ[X]` of degree `g ≥ 3` and any degree-drop elimination polynomial
`E_Y = C b_{g-1} * Y₀ - C s_last * B` ($\deg E_Y \le g - 2$), the Euclidean remainder `(A * E_Y) %ₘ P`
collapses to the linear polynomial `C r * (C t_last - C s_last * X)`, yielding unconditionally:
1. `(A * E_Y) %ₘ P = C r * (C t_last - C s_last * X)`,
2. `((A * E_Y) %ₘ P).coeff 0 = r * t_last` and `((A * E_Y) %ₘ P).coeff 1 = - (r * s_last)`,
3. `∀ k : ℕ, 2 ≤ k → ((A * E_Y) %ₘ P).coeff k = 0`,
4. `((A * E_Y) %ₘ P).coeff 0 + ((A * E_Y) %ₘ P).coeff 1 * N = (d : ℤ) * r * b_{g-1}`,
5. `∀ i : Fin P.natDegree, E_Y.coeff (i : ℕ) = b_{g-1} * M.adjugate i i₀ - s_last * b i`. -/
theorem degree_drop_adjugate_modByMonic_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg : 3 ≤ P.natDegree) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let t_last : ℤ := M.adjugate i_last i₁
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    (A * E_Y) %ₘ P = C r * (C t_last - C s_last * X) ∧
    ((A * E_Y) %ₘ P).coeff 0 = r * t_last ∧
    ((A * E_Y) %ₘ P).coeff 1 = - (r * s_last) ∧
    (∀ k : ℕ, 2 ≤ k → ((A * E_Y) %ₘ P).coeff k = 0) ∧
    ((A * E_Y) %ₘ P).coeff 0 + ((A * E_Y) %ₘ P).coeff 1 * N = (d : ℤ) * r * b i_last_fin ∧
    (∀ i : Fin P.natDegree,
      E_Y.coeff (i : ℕ) =
        b i_last_fin * M.adjugate ⟨i.1, by change i.1 < P.natDegree; exact i.2⟩ i₀ - s_last * b i) := by
  intro pb x i₀ i₁ i_last i_last_fin M s_last t_last A B Y₀ E_Y
  have hdrop := degree_drop_adjugate_elimination_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hAEY_eq : A * E_Y + C r * (C s_last * X - C t_last) =
      P * (C (b i_last_fin) * ((A * Y₀) /ₘ P) - C s_last * Q_AB) := hdrop.2.2.1
  have hEQ_div : C (b i_last_fin) * ((A * Y₀) /ₘ P) - C s_last * Q_AB = (A * E_Y) /ₘ P := hdrop.2.2.2.1
  have hmod_add : (A * E_Y) %ₘ P + P * ((A * E_Y) /ₘ P) = A * E_Y := modByMonic_add_div (A * E_Y) P
  have h1 : (A * E_Y) %ₘ P = C r * (C t_last - C s_last * X) := by
    rw [hEQ_div] at hAEY_eq
    linear_combination hmod_add + hAEY_eq
  have h2 : ((A * E_Y) %ₘ P).coeff 0 = r * t_last := by
    rw [h1]
    simp
  have h3 : ((A * E_Y) %ₘ P).coeff 1 = - (r * s_last) := by
    rw [h1, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_one, mul_one,
      coeff_C_of_ne_zero one_ne_zero, zero_sub, mul_neg]
  have h4 : ∀ k : ℕ, 2 ≤ k → ((A * E_Y) %ₘ P).coeff k = 0 := by
    intro k hk
    rw [h1, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_of_ne_one (by omega),
      coeff_C_of_ne_zero (by omega)]
    ring
  have h5 : ((A * E_Y) %ₘ P).coeff 0 + ((A * E_Y) %ₘ P).coeff 1 * N = (d : ℤ) * r * b i_last_fin := by
    rw [h2, h3]
    have hdb_last := hdb i_last_fin
    change (d : ℤ) * b i_last_fin = t_last - s_last * N at hdb_last
    linear_combination - r * hdb_last
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have h6 : ∀ i : Fin P.natDegree,
      E_Y.coeff (i : ℕ) =
        b i_last_fin * M.adjugate ⟨i.1, by change i.1 < P.natDegree; exact i.2⟩ i₀ - s_last * b i := by
    intro i
    dsimp [E_Y, Y₀, B]
    let s : Fin P.natDegree → ℤ :=
      fun j ↦ M.adjugate ⟨j.1, by change j.1 < P.natDegree; exact j.2⟩ i₀
    change (C (b i_last_fin) * (∑ j : Fin P.natDegree, C (s j) * X ^ (j : ℕ)) -
      C s_last * (∑ j : Fin P.natDegree, C (b j) * X ^ (j : ℕ))).coeff (i : ℕ) =
      b i_last_fin * s i - s_last * b i
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, hcoeff_poly s (i : ℕ), hcoeff_poly b (i : ℕ),
      dif_pos i.2, dif_pos i.2]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Cubic (`g = 3`) Explicit Degree-Drop Coefficient, Discriminant, and Reciprocity Identities**:
When `P.natDegree = 3`, expanding the degree-drop elimination equations
`A * E_Y + C r * (C s_2 * X - C t_2) = P * C (a_2 * e_1)` and
`V * C (a_2 * e_1) - E_Y * Q_{AV} = C (r * s_2 * v_2)` together with the Plücker syzygies yields
unconditionally (for `e_0 = E_Y.coeff 0 = b_2 * s_0 - s_2 * b_0` and
`e_1 = E_Y.coeff 1 = b_2 * s_1 - s_2 * b_1`):
1. `E_Y = C e_1 * X + C e_0` and `Q_{AV} = C (a_2 * v_2) * X + C (Q_{AV}.coeff 0)`,
2. `a_2 * e_0 = (a_2 * P.coeff 2 - a_1) * e_1`,
3. `a_1 * e_0 + (a_0 - a_2 * P.coeff 1) * e_1 = - (r * s_2)` and
   `a_0 * e_0 - a_2 * P.coeff 0 * e_1 = r * t_2`,
4. `(a_1 ^ 2 - P.coeff 2 * a_1 * a_2 + P.coeff 1 * a_2 ^ 2 - a_2 * a_0) * e_1 = a_2 * r * s_2` and
   `(a_0 * (a_2 * P.coeff 2 - a_1) - a_2 ^ 2 * P.coeff 0) * e_1 = a_2 * r * t_2`,
5. `a_2 * v_2 * e_0 = (a_2 * v_1 - Q_{AV}.coeff 0) * e_1`,
   `a_2 * v_0 * e_1 - Q_{AV}.coeff 0 * e_0 = r * s_2 * v_2`, and
   `(a_2 ^ 2 * v_0 * v_2 - Q_{AV}.coeff 0 * (a_2 * v_1 - Q_{AV}.coeff 0)) * e_1 = a_2 * r * s_2 * v_2 ^ 2`,
6. `(d : ℤ) * (v_2 - u_1 * b_2) = s_2 * (u_0 + u_1 * N)`,
7. `C (v_2 - u_1 * b_2) * Y₀ = C s_2 * (V - C u_1 * B)` and
   `C (v_2 - u_1 * b_2) * Q_{AY₀} = C s_2 * (Q_{AV} - C u_1 * Q_{AB})`. -/
theorem cubic_elimination_coeff_and_reciprocity_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j₀ : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let t_last : ℤ := M.adjugate i_last i₁
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    let e_0 : ℤ := E_Y.coeff 0
    let e_1 : ℤ := E_Y.coeff 1
    E_Y = C e_1 * X + C e_0 ∧
    Q_AV = C (a i_last_fin * v i_last_fin) * X + C (Q_AV.coeff 0) ∧
    a i_last_fin * e_0 = (a i_last_fin * P.coeff 2 - a i1_fin) * e_1 ∧
    a i1_fin * e_0 + (a i0_fin - a i_last_fin * P.coeff 1) * e_1 = - (r * s_last) ∧
    a i0_fin * e_0 - a i_last_fin * P.coeff 0 * e_1 = r * t_last ∧
    (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin) * e_1 =
      a i_last_fin * r * s_last ∧
    (a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) - a i_last_fin ^ 2 * P.coeff 0) * e_1 =
      a i_last_fin * r * t_last ∧
    a i_last_fin * v i_last_fin * e_0 = (a i_last_fin * v i1_fin - Q_AV.coeff 0) * e_1 ∧
    a i_last_fin * v i0_fin * e_1 - Q_AV.coeff 0 * e_0 = r * s_last * v i_last_fin ∧
    (a i_last_fin ^ 2 * v i0_fin * v i_last_fin -
      Q_AV.coeff 0 * (a i_last_fin * v i1_fin - Q_AV.coeff 0)) * e_1 =
      a i_last_fin * r * s_last * v i_last_fin ^ 2 ∧
    (d : ℤ) * (v i_last_fin - u j_last * b i_last_fin) = s_last * (u j₀ + u j_last * N) ∧
    C (v i_last_fin - u j_last * b i_last_fin) * Y₀ = C s_last * (V - C (u j_last) * B) ∧
    C (v i_last_fin - u j_last * b i_last_fin) * Q_AY₀ = C s_last * (Q_AV - C (u j_last) * Q_AB) := by
  intro pb x i₀ i₁ i_last i0_fin i1_fin i_last_fin j₀ j_last M s_last t_last A B V Y₀ Q_AY₀ E_Y e_0 e_1
  have hdeg : 3 ≤ P.natDegree := by omega
  have hdrop := degree_drop_adjugate_elimination_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hdeg_EY : E_Y.natDegree ≤ P.natDegree - 2 := hdrop.1
  have hAEY_eq : A * E_Y + C r * (C s_last * X - C t_last) =
      P * (C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB) := hdrop.2.2.1
  have hplucker := codim_one_adjugate_plucker_identities hmonic hdeg d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hdeg_QAV : Q_AV.natDegree ≤ P.natDegree - 2 := hplucker.2.2.1
  have hcoeff_QAV : Q_AV.coeff (P.natDegree - 2) = a i_last_fin * v i_last_fin := hplucker.2.2.2.1
  have hdQΓB : C (d : ℤ) * Q_ΓB =
      C s_last * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) -
      (X - C N) * (((∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) * Y₀) /ₘ P) :=
    hplucker.2.2.2.2.2.2.2.2.2.1
  have hplucker1 : (((∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) * Y₀) /ₘ P) * B +
      Q_ΓB * Y₀ = C s_last * V :=
    hplucker.2.2.2.2.2.2.2.2.2.2.2.1
  have hplucker2 : (((∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) * Y₀) /ₘ P) * Q_AB +
      Q_ΓB * Q_AY₀ = C s_last * Q_AV :=
    hplucker.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcubic := cubic_degree_drop_codim_one_identities hmonic hdeg3 d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hQΓY₀_const : ((∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) * Y₀) /ₘ P =
      C (u j_last * s_last) := hcubic.2.1
  have hQΓB_const : Q_ΓB = C (v i_last_fin - u j_last * b i_last_fin) := hcubic.2.2.2.1
  have hEQ_const : C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB = C (a i_last_fin * e_1) := hcubic.2.2.2.2.1
  have hVEQ_eq : V * (C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB) - E_Y * Q_AV =
      C (r * s_last * v i_last_fin) := hcubic.2.2.2.2.2.1
  have hdeg_le_one_eq : ∀ F : ℤ[X], F.natDegree ≤ 1 → F = C (F.coeff 1) * X + C (F.coeff 0) := by
    intro F hF
    ext k
    rcases k with _ | _ | k
    · simp
    · have hk1 : 0 + 1 = 1 := rfl
      rw [hk1, coeff_add, coeff_C_mul, coeff_X_one, mul_one,
        coeff_C_of_ne_zero one_ne_zero, add_zero]
    · have hk0 : F.coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hk0, coeff_add, coeff_C_mul, coeff_X_of_ne_one (by omega),
        coeff_C_of_ne_zero (by omega)]
      ring
  have hEY_exp : E_Y = C e_1 * X + C e_0 := hdeg_le_one_eq E_Y (by omega)
  have hsub2 : P.natDegree - 2 = 1 := by omega
  have hQAV_exp : Q_AV = C (a i_last_fin * v i_last_fin) * X + C (Q_AV.coeff 0) := by
    have h1 := hdeg_le_one_eq Q_AV (by omega)
    rw [← hsub2, hcoeff_QAV] at h1
    exact h1
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Γ : ∀ k : ℕ,
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)).coeff k =
        if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hj_last_eq : j_last = ⟨1, by omega⟩ := by
    ext; change P.natDegree - 2 = 1; omega
  have hA_c0 : A.coeff 0 = a i0_fin := by dsimp [A]; rw [hcoeff_poly a 0, dif_pos (by omega)]
  have hA_c1 : A.coeff 1 = a i1_fin := by dsimp [A]; rw [hcoeff_poly a 1, dif_pos (by omega)]
  have hA_c2 : A.coeff 2 = a i_last_fin := by
    dsimp [A]; rw [hcoeff_poly a 2, dif_pos (by omega), hlast_eq]
  have hV_c0 : V.coeff 0 = v i0_fin := by dsimp [V]; rw [hcoeff_poly v 0, dif_pos (by omega)]
  have hV_c1 : V.coeff 1 = v i1_fin := by dsimp [V]; rw [hcoeff_poly v 1, dif_pos (by omega)]
  have hV_c2 : V.coeff 2 = v i_last_fin := by
    dsimp [V]; rw [hcoeff_poly v 2, dif_pos (by omega), hlast_eq]
  rw [hEQ_const] at hAEY_eq hVEQ_eq
  have hAEY_c2 : (A * (C e_1 * X + C e_0)).coeff 2 = a i1_fin * e_1 + a i_last_fin * e_0 := by
    rw [mul_add, coeff_add, ← mul_assoc, Polynomial.coeff_mul_X, coeff_mul_C,
      coeff_mul_C, hA_c1, hA_c2]
  have hAEY_c1 : (A * (C e_1 * X + C e_0)).coeff 1 = a i0_fin * e_1 + a i1_fin * e_0 := by
    rw [mul_add, coeff_add, ← mul_assoc, Polynomial.coeff_mul_X, coeff_mul_C,
      coeff_mul_C, hA_c0, hA_c1]
  have hAEY_c0 : (A * (C e_1 * X + C e_0)).coeff 0 = a i0_fin * e_0 := by
    rw [mul_add, coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_zero, zero_add,
      coeff_mul_C, hA_c0]
  have hc2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hAEY_eq
  rw [hEY_exp, coeff_add, hAEY_c2, coeff_C_mul, coeff_sub, coeff_C_mul,
    coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega), mul_zero, sub_zero,
    mul_zero, add_zero, coeff_mul_C] at hc2
  have h3 : a i_last_fin * e_0 = (a i_last_fin * P.coeff 2 - a i1_fin) * e_1 := by
    linear_combination hc2
  have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hAEY_eq
  rw [hEY_exp, coeff_add, hAEY_c1, coeff_C_mul, coeff_sub, coeff_C_mul,
    coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, coeff_mul_C] at hc1
  have h4 : a i1_fin * e_0 + (a i0_fin - a i_last_fin * P.coeff 1) * e_1 = - (r * s_last) := by
    linear_combination hc1
  have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hAEY_eq
  rw [hEY_exp, coeff_add, hAEY_c0, coeff_C_mul, coeff_sub, coeff_C_mul,
    coeff_X_zero, mul_zero, coeff_C_zero, zero_sub, mul_neg, coeff_mul_C] at hc0
  have h5 : a i0_fin * e_0 - a i_last_fin * P.coeff 0 * e_1 = r * t_last := by
    linear_combination hc0
  have h6 : (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin) * e_1 =
      a i_last_fin * r * s_last := by
    linear_combination a i1_fin * h3 - a i_last_fin * h4
  have h7 : (a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) - a i_last_fin ^ 2 * P.coeff 0) * e_1 =
      a i_last_fin * r * t_last := by
    linear_combination - a i0_fin * h3 + a i_last_fin * h5
  have hEYQAV_c1 : ((C e_1 * X + C e_0) * (C (a i_last_fin * v i_last_fin) * X + C (Q_AV.coeff 0))).coeff 1 =
      e_1 * Q_AV.coeff 0 + e_0 * (a i_last_fin * v i_last_fin) := by
    have hexp : (C e_1 * X + C e_0) * (C (a i_last_fin * v i_last_fin) * X + C (Q_AV.coeff 0)) =
        C (e_1 * (a i_last_fin * v i_last_fin)) * X ^ 2 +
        C (e_1 * Q_AV.coeff 0 + e_0 * (a i_last_fin * v i_last_fin)) * X +
        C (e_0 * Q_AV.coeff 0) := by
      simp only [C_add, C_mul]
      ring
    rw [hexp, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero,
      zero_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
  have hEYQAV_c0 : ((C e_1 * X + C e_0) * (C (a i_last_fin * v i_last_fin) * X + C (Q_AV.coeff 0))).coeff 0 =
      e_0 * Q_AV.coeff 0 := by
    rw [Polynomial.mul_coeff_zero, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero,
      zero_add, coeff_C_zero, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero,
      zero_add, coeff_C_zero]
  have hVc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hVEQ_eq
  rw [hEY_exp, hQAV_exp, coeff_sub, coeff_mul_C, hV_c1, hEYQAV_c1,
    coeff_C_of_ne_zero one_ne_zero] at hVc1
  have h8 : a i_last_fin * v i_last_fin * e_0 = (a i_last_fin * v i1_fin - Q_AV.coeff 0) * e_1 := by
    linear_combination - hVc1
  have hVc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hVEQ_eq
  rw [hEY_exp, hQAV_exp, coeff_sub, coeff_mul_C, hV_c0, hEYQAV_c0, coeff_C_zero] at hVc0
  have h9 : a i_last_fin * v i0_fin * e_1 - Q_AV.coeff 0 * e_0 = r * s_last * v i_last_fin := by
    linear_combination hVc0
  have h10 : (a i_last_fin ^ 2 * v i0_fin * v i_last_fin -
      Q_AV.coeff 0 * (a i_last_fin * v i1_fin - Q_AV.coeff 0)) * e_1 =
      a i_last_fin * r * s_last * v i_last_fin ^ 2 := by
    linear_combination Q_AV.coeff 0 * h8 + a i_last_fin * v i_last_fin * h9
  have h11 : (d : ℤ) * (v i_last_fin - u j_last * b i_last_fin) = s_last * (u j₀ + u j_last * N) := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hdQΓB
    rw [hQΓB_const, hQΓY₀_const, coeff_C_mul, coeff_C_zero, coeff_sub, coeff_C_mul,
      hcoeff_Γ 0, dif_pos (by omega), sub_mul, coeff_sub, Polynomial.coeff_X_mul_zero,
       zero_sub, ← C_mul, coeff_C_zero] at hev
    change (d : ℤ) * (v i_last_fin - u j_last * b i_last_fin) =
      s_last * u j₀ - - (N * (u j_last * s_last)) at hev
    linear_combination hev
  have h12 : C (v i_last_fin - u j_last * b i_last_fin) * Y₀ = C s_last * (V - C (u j_last) * B) := by
    rw [hQΓY₀_const, hQΓB_const, C_mul] at hplucker1
    linear_combination hplucker1
  have h13 : C (v i_last_fin - u j_last * b i_last_fin) * Q_AY₀ =
      C s_last * (Q_AV - C (u j_last) * Q_AB) := by
    rw [hQΓY₀_const, hQΓB_const, C_mul] at hplucker2
    linear_combination hplucker2
  exact ⟨hEY_exp, hQAV_exp, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **Cubic (`g = 3`) Universal Horner Multiplier Elimination Master Theorem**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), any `A = a_2 X^2 + a_1 X + a_0`,
and any polynomials `W, R_W, Q_W : ℤ[X]` satisfying `W.natDegree ≤ 2`, `R_W.natDegree ≤ 1`, and
`A * W - R_W = P * Q_W`:
Let `M_Y = C a_2 * X + C (a_2 * P.coeff 2 - a_1)`,
`S_2 = a_1 ^ 2 - P.coeff 2 * a_1 * a_2 + P.coeff 1 * a_2 ^ 2 - a_2 * a_0`, and
`T_2 = a_0 * (a_2 * P.coeff 2 - a_1) - P.coeff 0 * a_2 ^ 2`. Then unconditionally:
1. `A * M_Y + (C S_2 * X - C T_2) = P * C (a_2 ^ 2)`,
2. `C (a_2 ^ 2) * W - M_Y * Q_W = C (S_2 * W.coeff 2)`,
3. `M_Y * R_W + (C S_2 * X - C T_2) * W = C (S_2 * W.coeff 2) * P`. -/
theorem cubic_horner_multiplier_master {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (a : Fin P.natDegree → ℤ) (W R_W Q_W : ℤ[X])
    (hdeg_W : W.natDegree ≤ 2) (hdeg_RW : R_W.natDegree ≤ 1)
    (hQW : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) * W - R_W = P * Q_W) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let M_Y : ℤ[X] := C (a i_last_fin) * X + C (a i_last_fin * P.coeff 2 - a i1_fin)
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i_last_fin ^ 2
    A * M_Y + (C S_2 * X - C T_2) = P * C (a i_last_fin ^ 2) ∧
    C (a i_last_fin ^ 2) * W - M_Y * Q_W = C (S_2 * W.coeff 2) ∧
    M_Y * R_W + (C S_2 * X - C T_2) * W = C (S_2 * W.coeff 2) * P := by
  intro i0_fin i1_fin i_last_fin A M_Y S_2 T_2
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hA_exp : A = C (a i_last_fin) * X ^ 2 + C (a i1_fin) * X + C (a i0_fin) := by
    ext k
    rcases k with _ | _ | _ | k
    · dsimp [A]; rw [hcoeff_poly a 0, dif_pos (by omega)]; simp; rfl
    · have hk1 : 0 + 1 = 1 := rfl
      rw [hk1]
      dsimp [A]
      rw [hcoeff_poly a 1, dif_pos (by omega), coeff_add, coeff_add, coeff_C_mul,
        coeff_X_pow, if_neg (by omega), mul_zero, zero_add, coeff_C_mul, coeff_X_one,
        mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
    · have hk2 : 0 + 1 + 1 = 2 := rfl
      rw [hk2]
      dsimp [A]
      rw [hcoeff_poly a 2, dif_pos (by omega), hlast_eq, coeff_add, coeff_add,
        coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_C_mul,
        coeff_X_of_ne_one (by omega), mul_zero, add_zero,
        coeff_C_of_ne_zero (by omega), add_zero]
    · have hk3 : k + 1 + 1 + 1 = k + 3 := rfl
      rw [hk3]
      dsimp [A]
      rw [hcoeff_poly a (k + 3), dif_neg (by omega), coeff_add, coeff_add,
        coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, zero_add,
        coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, zero_add,
        coeff_C_of_ne_zero (by omega)]
  have hP_c3 : P.coeff 3 = 1 := by
    rw [← hdeg3, Polynomial.coeff_natDegree, hmonic.leadingCoeff]
  have hP_exp : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    ext k
    rcases k with _ | _ | _ | _ | k
    · simp
    · have hk1 : 0 + 1 = 1 := rfl
      rw [hk1, coeff_add, coeff_add, coeff_add, coeff_X_pow, if_neg (by omega),
        coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, add_zero, zero_add,
        coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
    · have hk2 : 0 + 1 + 1 = 2 := rfl
      rw [hk2, coeff_add, coeff_add, coeff_add, coeff_X_pow, if_neg (by omega),
        coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, zero_add, coeff_C_mul,
        coeff_X_of_ne_one (by omega), mul_zero, add_zero,
        coeff_C_of_ne_zero (by omega), add_zero]
    · have hk3 : 0 + 1 + 1 + 1 = 3 := rfl
      rw [hk3, hP_c3, coeff_add, coeff_add, coeff_add, coeff_X_pow, if_pos rfl,
        coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, add_zero,
        coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, add_zero,
        coeff_C_of_ne_zero (by omega), add_zero]
    · have hk4 : k + 1 + 1 + 1 + 1 = k + 4 := rfl
      rw [hk4, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_add, coeff_add, coeff_add, coeff_X_pow, if_neg (by omega),
        coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, add_zero,
        coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, add_zero,
        coeff_C_of_ne_zero (by omega)]
      ring
  have h1 : A * M_Y + (C S_2 * X - C T_2) = P * C (a i_last_fin ^ 2) := by
    rw [hA_exp, hP_exp]
    dsimp [M_Y, S_2, T_2]
    simp only [C_add, C_sub, C_mul, C_pow]
    ring
  let K : ℤ[X] := C (a i_last_fin ^ 2) * W - M_Y * Q_W
  have hPK : P * K = M_Y * R_W + (C S_2 * X - C T_2) * W := by
    dsimp [K]
    have hQW' : A * W - R_W = P * Q_W := hQW
    linear_combination - W * h1 + M_Y * hQW'
  have hdeg_MY : M_Y.natDegree ≤ 1 := by
    dsimp [M_Y]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
  have hdeg_MY_RW : (M_Y * R_W).natDegree ≤ 2 :=
    (Polynomial.natDegree_mul_le).trans (by omega)
  have hdeg_lin : (C S_2 * X - C T_2).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
  have hdeg_lin_W : ((C S_2 * X - C T_2) * W).natDegree ≤ 1 + 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_lin hdeg_W)
  have hdeg_RHS : (M_Y * R_W + (C S_2 * X - C T_2) * W).natDegree ≤ 3 :=
    (natDegree_add_le _ _).trans (max_le (by omega) hdeg_lin_W)
  have hdeg_K : K.natDegree = 0 := by
    by_cases hK0 : K = 0
    · rw [hK0, natDegree_zero]
    · have hmul := hmonic.natDegree_mul' hK0
      rw [hPK, hdeg3] at hmul
      omega
  have hK_const : K = C (K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_K
  have hc3 := congr_arg (fun p : ℤ[X] ↦ p.coeff 3) hPK
  have hLHS_c3 : (P * K).coeff 3 = K.coeff 0 := by
    nth_rw 1 [hK_const]
    rw [coeff_mul_C, hP_c3, one_mul]
  have hMY_RW_c3 : (M_Y * R_W).coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hlin_W_c3 : ((C S_2 * X - C T_2) * W).coeff (1 + 2) =
      (C S_2 * X - C T_2).coeff 1 * W.coeff 2 :=
    Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_lin hdeg_W
  have hlin_c1 : (C S_2 * X - C T_2).coeff 1 = S_2 := by
    rw [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, sub_zero]
  rw [hLHS_c3, coeff_add, hMY_RW_c3, zero_add] at hc3
  have h12 : (1 + 2 : ℕ) = 3 := rfl
  rw [h12, hlin_c1] at hlin_W_c3
  rw [hlin_W_c3] at hc3
  have h2 : C (a i_last_fin ^ 2) * W - M_Y * Q_W = C (S_2 * W.coeff 2) := by
    change K = C (S_2 * W.coeff 2)
    rw [hK_const, hc3]
  have h3 : M_Y * R_W + (C S_2 * X - C T_2) * W = C (S_2 * W.coeff 2) * P := by
    rw [← hPK]
    dsimp [K]
    rw [h2, mul_comm]
  exact ⟨h1, h2, h3⟩

/-- **Cubic (`g = 3`) Horner Multiplier Elimination for `B`, `V`, `Y₀`, and `E_Y`**:
Applying `cubic_horner_multiplier_master` to `(B, C r * (X - C N), Q_{AB})`,
`(V, C r * Γ, Q_{AV})`, and `(Y₀, C (d * r), Q_{AY₀})` yields unconditionally:
1. `C (a_2 ^ 2) * B - M_Y * Q_{AB} = C (S_2 * b_2)` and
   `M_Y * C r * (X - C N) + (C S_2 * X - C T_2) * B = C (S_2 * b_2) * P`,
2. `C (a_2 ^ 2) * V - M_Y * Q_{AV} = C (S_2 * v_2)` and
   `M_Y * C r * Γ + (C S_2 * X - C T_2) * V = C (S_2 * v_2) * P`,
3. `C (a_2 ^ 2) * Y₀ - M_Y * Q_{AY₀} = C (S_2 * s_2)` and
   `M_Y * C (d * r) + (C S_2 * X - C T_2) * Y₀ = C (S_2 * s_2) * P`,
4. `a_2 ^ 2 * b_0 - (a_2 * P.coeff 2 - a_1) * Q_{AB}.coeff 0 = S_2 * b_2`,
   `a_2 ^ 2 * v_0 - (a_2 * P.coeff 2 - a_1) * Q_{AV}.coeff 0 = S_2 * v_2`, and
   `a_2 ^ 2 * s_0 - (a_2 * P.coeff 2 - a_1) * Q_{AY₀}.coeff 0 = S_2 * s_2`,
5. `T_2 * (v_2 - u_1 * b_2) = S_2 * (b_2 * u_0 + v_2 * N)` and
   `S_2 * v_2 * N = T_2 * v_2 - (S_2 * u_0 + T_2 * u_1) * b_2`. -/
theorem cubic_horner_multiplier_elimination_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j₀ : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := ((∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) * Y₀) /ₘ P
    let M_Y : ℤ[X] := C (a i_last_fin) * X + C (a i_last_fin * P.coeff 2 - a i1_fin)
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i_last_fin ^ 2
    C (a i_last_fin ^ 2) * B - M_Y * Q_AB = C (S_2 * b i_last_fin) ∧
    M_Y * (C r * (X - C N)) + (C S_2 * X - C T_2) * B = C (S_2 * b i_last_fin) * P ∧
    C (a i_last_fin ^ 2) * V - M_Y * Q_AV = C (S_2 * v i_last_fin) ∧
    M_Y * (C r * Γ) + (C S_2 * X - C T_2) * V = C (S_2 * v i_last_fin) * P ∧
    C (a i_last_fin ^ 2) * Y₀ - M_Y * Q_AY₀ = C (S_2 * s_last) ∧
    M_Y * C ((d : ℤ) * r) + (C S_2 * X - C T_2) * Y₀ = C (S_2 * s_last) * P ∧
    a i_last_fin ^ 2 * b i0_fin - (a i_last_fin * P.coeff 2 - a i1_fin) * Q_AB.coeff 0 =
      S_2 * b i_last_fin ∧
    a i_last_fin ^ 2 * v i0_fin - (a i_last_fin * P.coeff 2 - a i1_fin) * Q_AV.coeff 0 =
      S_2 * v i_last_fin ∧
    a i_last_fin ^ 2 * M.adjugate i₀ i₀ - (a i_last_fin * P.coeff 2 - a i1_fin) * Q_AY₀.coeff 0 =
      S_2 * s_last ∧
    T_2 * (v i_last_fin - u j_last * b i_last_fin) =
      S_2 * (b i_last_fin * u j₀ + v i_last_fin * N) ∧
    S_2 * v i_last_fin * N =
      T_2 * v i_last_fin - (S_2 * u j₀ + T_2 * u j_last) * b i_last_fin := by
  intro pb x i₀ i_last i0_fin i1_fin i_last_fin j₀ j_last M s_last B V Γ Y₀ Q_AY₀ M_Y S_2 T_2
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Γ : ∀ k : ℕ, Γ.coeff k =
      if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [Γ]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  let s : Fin P.natDegree → ℤ :=
    fun i ↦ M.adjugate ⟨i.1, by change i.1 < P.natDegree; exact i.2⟩ i₀
  have hY₀_s : Y₀ = ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ) := rfl
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hdeg_B : B.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [B]; rw [hcoeff_poly b m, dif_neg (by omega)]
  have hdeg_V : V.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [V]; rw [hcoeff_poly v m, dif_neg (by omega)]
  have hdeg_Y₀ : Y₀.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hY₀_s, hcoeff_poly s m, dif_neg (by omega)]
  have hdeg_RB : (C r * (X - C N)).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X]) (by rw [natDegree_C]; omega))
  have hdeg_RV : (C r * Γ).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hcoeff_Γ m, dif_neg (by omega)]
  have hdeg_RY₀ : (C ((d : ℤ) * r)).natDegree ≤ 1 := by
    rw [natDegree_C]; omega
  have hadj := adjugate_quotient_bezout_identities hmonic (by omega) d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hAY₀_eq : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) * Y₀ - C ((d : ℤ) * r) = P * Q_AY₀ :=
    hadj.1
  have hmB := cubic_horner_multiplier_master hmonic hdeg3 a B (C r * (X - C N)) Q_AB hdeg_B hdeg_RB hQ_AB
  have hmV := cubic_horner_multiplier_master hmonic hdeg3 a V (C r * Γ) Q_AV hdeg_V hdeg_RV hQ_AV
  have hmY₀ := cubic_horner_multiplier_master hmonic hdeg3 a Y₀ (C ((d : ℤ) * r)) Q_AY₀ hdeg_Y₀ hdeg_RY₀ hAY₀_eq
  have hB_c2 : B.coeff 2 = b i_last_fin := by
    dsimp [B]; rw [hcoeff_poly b 2, dif_pos (by omega), hlast_eq]
  have hV_c2 : V.coeff 2 = v i_last_fin := by
    dsimp [V]; rw [hcoeff_poly v 2, dif_pos (by omega), hlast_eq]
  have hY₀_c2 : Y₀.coeff 2 = s_last := by
    rw [hY₀_s, hcoeff_poly s 2, dif_pos (by omega)]
    change M.adjugate ⟨2, _⟩ i₀ = M.adjugate i_last i₀
    have h2 : (⟨2, by change 2 < P.natDegree; omega⟩ : Fin pb.dim) = i_last := by
      ext; change 2 = P.natDegree - 1; omega
    rw [h2]
  have hB_c0 : B.coeff 0 = b i0_fin := by dsimp [B]; rw [hcoeff_poly b 0, dif_pos (by omega)]
  have hV_c0 : V.coeff 0 = v i0_fin := by dsimp [V]; rw [hcoeff_poly v 0, dif_pos (by omega)]
  have hY₀_c0 : Y₀.coeff 0 = M.adjugate i₀ i₀ := by
    rw [hY₀_s, hcoeff_poly s 0, dif_pos (by omega)]
  have hB1 : C (a i_last_fin ^ 2) * B - M_Y * Q_AB = C (S_2 * b i_last_fin) := by
    have h := hmB.2.1; rwa [hB_c2] at h
  have hB2 : M_Y * (C r * (X - C N)) + (C S_2 * X - C T_2) * B = C (S_2 * b i_last_fin) * P := by
    have h := hmB.2.2; rwa [hB_c2] at h
  have hV1 : C (a i_last_fin ^ 2) * V - M_Y * Q_AV = C (S_2 * v i_last_fin) := by
    have h := hmV.2.1; rwa [hV_c2] at h
  have hV2 : M_Y * (C r * Γ) + (C S_2 * X - C T_2) * V = C (S_2 * v i_last_fin) * P := by
    have h := hmV.2.2; rwa [hV_c2] at h
  have hY1 : C (a i_last_fin ^ 2) * Y₀ - M_Y * Q_AY₀ = C (S_2 * s_last) := by
    have h := hmY₀.2.1; rwa [hY₀_c2] at h
  have hY2 : M_Y * C ((d : ℤ) * r) + (C S_2 * X - C T_2) * Y₀ = C (S_2 * s_last) * P := by
    have h := hmY₀.2.2; rwa [hY₀_c2] at h
  have hMY_c0 : ∀ Q : ℤ[X], (M_Y * Q).coeff 0 = (a i_last_fin * P.coeff 2 - a i1_fin) * Q.coeff 0 := by
    intro Q
    dsimp [M_Y]
    rw [Polynomial.mul_coeff_zero, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero,
      zero_add, coeff_C_zero]
  have hc0_B := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hB1
  rw [coeff_sub, coeff_C_mul, hB_c0, hMY_c0 Q_AB, coeff_C_zero] at hc0_B
  have hc0_V := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hV1
  rw [coeff_sub, coeff_C_mul, hV_c0, hMY_c0 Q_AV, coeff_C_zero] at hc0_V
  have hc0_Y := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hY1
  rw [coeff_sub, coeff_C_mul, hY₀_c0, hMY_c0 Q_AY₀, coeff_C_zero] at hc0_Y
  have hcubic := cubic_degree_drop_codim_one_identities hmonic hdeg3 d hd N r a b v u Q_AB Q_AV Q_ΓB
    hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hQΓB_const : Q_ΓB = C (v i_last_fin - u j_last * b i_last_fin) := hcubic.2.2.2.1
  have hsyz_P : P * ((C S_2 * X - C T_2) * Q_ΓB) =
      P * (C (S_2 * v i_last_fin) * (X - C N) - C (S_2 * b i_last_fin) * Γ) := by
    have hΓB' : (X - C N) * V - Γ * B = P * Q_ΓB := hQ_ΓB
    linear_combination - (C S_2 * X - C T_2) * hΓB' + (X - C N) * hV2 - Γ * hB2
  have hsyz : (C S_2 * X - C T_2) * Q_ΓB =
      C (S_2 * v i_last_fin) * (X - C N) - C (S_2 * b i_last_fin) * Γ :=
    mul_left_cancel₀ hmonic.ne_zero hsyz_P
  have hc0_syz := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hsyz
  rw [hQΓB_const, coeff_mul_C, coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero,
    coeff_C_zero, zero_sub, coeff_sub, coeff_C_mul, coeff_sub, coeff_X_zero,
    coeff_C_zero, zero_sub, coeff_C_mul, hcoeff_Γ 0, dif_pos (by omega)] at hc0_syz
  have h10 : T_2 * (v i_last_fin - u j_last * b i_last_fin) =
      S_2 * (b i_last_fin * u j₀ + v i_last_fin * N) := by
    change - T_2 * (v i_last_fin - u j_last * b i_last_fin) =
      S_2 * v i_last_fin * - N - S_2 * b i_last_fin * u j₀ at hc0_syz
    linear_combination - hc0_syz
  have h11 : S_2 * v i_last_fin * N =
      T_2 * v i_last_fin - (S_2 * u j₀ + T_2 * u j_last) * b i_last_fin := by
    linear_combination - h10
  exact ⟨hB1, hB2, hV1, hV2, hY1, hY2, hc0_B, hc0_V, hc0_Y, h10, h11⟩

/-- **Cubic (`g = 3`) Primal-Dual Cross-Determinant and Sub-Leading Elimination Identities**:
Combining `cubic_horner_multiplier_elimination_identities` in both primal (`a`) and dual (`b`)
directions with the codimension-1 quotient syzygy yields unconditionally:
1. `C S_2 * (C b_2 * V - C v_2 * B) = C (r * (v_2 - u_1 * b_2)) * M_Y`,
2. `S_2 * (b_2 * v_1 - v_2 * b_1) = r * a_2 * (v_2 - u_1 * b_2)` and
   `S_2 * (b_2 * v_0 - v_2 * b_0) = r * (a_2 * P.coeff 2 - a_1) * (v_2 - u_1 * b_2)`,
3. `C S_2 * (C b_2 * Q_{AV} - C v_2 * Q_{AB}) = C (a_2 ^ 2 * r * (v_2 - u_1 * b_2))` and
   `S_2 * (b_2 * Q_{AV}.coeff 0 - v_2 * Q_{AB}.coeff 0) = a_2 ^ 2 * r * (v_2 - u_1 * b_2)`,
4. `(T_2 + P.coeff 2 * S_2) * b_2 - S_2 * b_1 = r * a_2` and
   `(T_2 + P.coeff 2 * S_2) * v_2 - S_2 * v_1 = r * a_2 * u_1`,
5. Dual Horner elimination (`M_Y^dual = C b_2 * X + C (b_2 * P.coeff 2 - b_1)`,
   `S_2^dual = b_1 ^ 2 - P.coeff 2 * b_1 * b_2 + P.coeff 1 * b_2 ^ 2 - b_2 * b_0`,
   `T_2^dual = b_0 * (b_2 * P.coeff 2 - b_1) - P.coeff 0 * b_2 ^ 2`):
   `C (b_2 ^ 2) * A - M_Y^dual * Q_{AB} = C (S_2^dual * a_2)`,
   `b_2 ^ 2 * a_0 - (b_2 * P.coeff 2 - b_1) * Q_{AB}.coeff 0 = S_2^dual * a_2`, and
   `(T_2^dual + P.coeff 2 * S_2^dual) * a_2 - S_2^dual * a_1 = r * b_2`. -/
theorem cubic_primal_dual_cross_determinant_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let M_Y : ℤ[X] := C (a i_last_fin) * X + C (a i_last_fin * P.coeff 2 - a i1_fin)
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i_last_fin ^ 2
    let M_Y_dual : ℤ[X] := C (b i_last_fin) * X + C (b i_last_fin * P.coeff 2 - b i1_fin)
    let S_2_dual : ℤ := b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i_last_fin +
      P.coeff 1 * b i_last_fin ^ 2 - b i_last_fin * b i0_fin
    let T_2_dual : ℤ := b i0_fin * (b i_last_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i_last_fin ^ 2
    C S_2 * (C (b i_last_fin) * V - C (v i_last_fin) * B) =
      C (r * (v i_last_fin - u j_last * b i_last_fin)) * M_Y ∧
    S_2 * (b i_last_fin * v i1_fin - v i_last_fin * b i1_fin) =
      r * a i_last_fin * (v i_last_fin - u j_last * b i_last_fin) ∧
    S_2 * (b i_last_fin * v i0_fin - v i_last_fin * b i0_fin) =
      r * (a i_last_fin * P.coeff 2 - a i1_fin) * (v i_last_fin - u j_last * b i_last_fin) ∧
    C S_2 * (C (b i_last_fin) * Q_AV - C (v i_last_fin) * Q_AB) =
      C (a i_last_fin ^ 2 * r * (v i_last_fin - u j_last * b i_last_fin)) ∧
    S_2 * (b i_last_fin * Q_AV.coeff 0 - v i_last_fin * Q_AB.coeff 0) =
      a i_last_fin ^ 2 * r * (v i_last_fin - u j_last * b i_last_fin) ∧
    (T_2 + P.coeff 2 * S_2) * b i_last_fin - S_2 * b i1_fin = r * a i_last_fin ∧
    (T_2 + P.coeff 2 * S_2) * v i_last_fin - S_2 * v i1_fin = r * a i_last_fin * u j_last ∧
    C (b i_last_fin ^ 2) * A - M_Y_dual * Q_AB = C (S_2_dual * a i_last_fin) ∧
    b i_last_fin ^ 2 * a i0_fin - (b i_last_fin * P.coeff 2 - b i1_fin) * Q_AB.coeff 0 =
      S_2_dual * a i_last_fin ∧
    (T_2_dual + P.coeff 2 * S_2_dual) * a i_last_fin - S_2_dual * a i1_fin =
      r * b i_last_fin := by
  intro i0_fin i1_fin i_last_fin j_last A B V M_Y S_2 T_2 M_Y_dual S_2_dual T_2_dual
  have hdeg : 3 ≤ P.natDegree := by omega
  have hhorner := cubic_horner_multiplier_elimination_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hB1 : C (a i_last_fin ^ 2) * B - M_Y * Q_AB = C (S_2 * b i_last_fin) := hhorner.1
  have hB2 : M_Y * (C r * (X - C N)) + (C S_2 * X - C T_2) * B = C (S_2 * b i_last_fin) * P :=
    hhorner.2.1
  have hV1 : C (a i_last_fin ^ 2) * V - M_Y * Q_AV = C (S_2 * v i_last_fin) := hhorner.2.2.1
  have hV2 : M_Y * (C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ))) +
      (C S_2 * X - C T_2) * V = C (S_2 * v i_last_fin) * P := hhorner.2.2.2.1
  have hcubic := cubic_degree_drop_codim_one_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hQΓB₀_const : ((∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) * B) /ₘ P =
      C (u j_last * b i_last_fin) := hcubic.2.2.1
  have hQΓB_const : Q_ΓB = C (v i_last_fin - u j_last * b i_last_fin) := hcubic.2.2.2.1
  have hsyz_codim := codim_one_multiplier_quotient_syzygy hmonic hdeg N r b v u A Q_AB Q_AV Q_ΓB
    hQ_AB hQ_AV hQ_ΓB
  have hBQAV_const : B * Q_AV - V * Q_AB +
      C r * (((∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) * B) /ₘ P) =
      C (r * v i_last_fin) := hsyz_codim.2.2.2.2.1
  have hBQAV_eq : B * Q_AV - V * Q_AB = C (r * (v i_last_fin - u j_last * b i_last_fin)) := by
    rw [hQΓB₀_const] at hBQAV_const
    simp only [C_sub, C_mul] at hBQAV_const ⊢
    linear_combination hBQAV_const
  have h1 : C S_2 * (C (b i_last_fin) * V - C (v i_last_fin) * B) =
      C (r * (v i_last_fin - u j_last * b i_last_fin)) * M_Y := by
    have h_comb : M_Y * (B * Q_AV - V * Q_AB) =
        C S_2 * (C (b i_last_fin) * V - C (v i_last_fin) * B) := by
      simp only [C_mul] at hB1 hV1
      linear_combination V * hB1 - B * hV1
    rw [hBQAV_eq] at h_comb
    linear_combination - h_comb
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Γ : ∀ k : ℕ,
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)).coeff k =
        if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hj_last_eq : j_last = ⟨1, by omega⟩ := by
    ext; change P.natDegree - 2 = 1; omega
  have hA_c0 : A.coeff 0 = a i0_fin := by dsimp [A]; rw [hcoeff_poly a 0, dif_pos (by omega)]
  have hA_c1 : A.coeff 1 = a i1_fin := by dsimp [A]; rw [hcoeff_poly a 1, dif_pos (by omega)]
  have hA_c2 : A.coeff 2 = a i_last_fin := by
    dsimp [A]; rw [hcoeff_poly a 2, dif_pos (by omega), hlast_eq]
  have hB_c0 : B.coeff 0 = b i0_fin := by dsimp [B]; rw [hcoeff_poly b 0, dif_pos (by omega)]
  have hB_c1 : B.coeff 1 = b i1_fin := by dsimp [B]; rw [hcoeff_poly b 1, dif_pos (by omega)]
  have hB_c2 : B.coeff 2 = b i_last_fin := by
    dsimp [B]; rw [hcoeff_poly b 2, dif_pos (by omega), hlast_eq]
  have hV_c0 : V.coeff 0 = v i0_fin := by dsimp [V]; rw [hcoeff_poly v 0, dif_pos (by omega)]
  have hV_c1 : V.coeff 1 = v i1_fin := by dsimp [V]; rw [hcoeff_poly v 1, dif_pos (by omega)]
  have hV_c2 : V.coeff 2 = v i_last_fin := by
    dsimp [V]; rw [hcoeff_poly v 2, dif_pos (by omega), hlast_eq]
  have h2 : S_2 * (b i_last_fin * v i1_fin - v i_last_fin * b i1_fin) =
      r * a i_last_fin * (v i_last_fin - u j_last * b i_last_fin) := by
    have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) h1
    dsimp [M_Y] at hc1
    rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, hV_c1, hB_c1,
      coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_one, mul_one,
      coeff_C_of_ne_zero one_ne_zero, add_zero] at hc1
    linear_combination hc1
  have h3 : S_2 * (b i_last_fin * v i0_fin - v i_last_fin * b i0_fin) =
      r * (a i_last_fin * P.coeff 2 - a i1_fin) * (v i_last_fin - u j_last * b i_last_fin) := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h1
    dsimp [M_Y] at hc0
    rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, hV_c0, hB_c0,
      coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, zero_add,
      coeff_C_zero] at hc0
    linear_combination hc0
  have h4 : C S_2 * (C (b i_last_fin) * Q_AV - C (v i_last_fin) * Q_AB) =
      C (a i_last_fin ^ 2 * r * (v i_last_fin - u j_last * b i_last_fin)) := by
    have h_comb : C (a i_last_fin ^ 2) * (B * Q_AV - V * Q_AB) =
        C S_2 * (C (b i_last_fin) * Q_AV - C (v i_last_fin) * Q_AB) := by
      simp only [C_mul] at hB1 hV1
      linear_combination Q_AV * hB1 - Q_AB * hV1
    rw [hBQAV_eq, ← C_mul, ← mul_assoc] at h_comb
    exact h_comb.symm
  have h5 : S_2 * (b i_last_fin * Q_AV.coeff 0 - v i_last_fin * Q_AB.coeff 0) =
      a i_last_fin ^ 2 * r * (v i_last_fin - u j_last * b i_last_fin) := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h4
    rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_zero] at hc0
    exact hc0
  have hlin_c2 : ∀ W : ℤ[X],
      ((C S_2 * X - C T_2) * W).coeff 2 = S_2 * W.coeff 1 - T_2 * W.coeff 2 := by
    intro W
    rw [sub_mul, coeff_sub, mul_comm (C S_2 * X) W, ← mul_assoc,
      Polynomial.coeff_mul_X, coeff_mul_C, coeff_C_mul]
    ring
  have hMY_X_c2 : (M_Y * (C r * (X - C N))).coeff 2 = r * a i_last_fin := by
    have hexp : M_Y * (C r * (X - C N)) =
        C (r * a i_last_fin) * X ^ 2 +
        C (r * (a i_last_fin * P.coeff 2 - a i1_fin - a i_last_fin * N)) * X -
        C (r * N * (a i_last_fin * P.coeff 2 - a i1_fin)) := by
      dsimp [M_Y]
      simp only [C_sub, C_mul]
      ring
    rw [hexp, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
      coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, add_zero,
      coeff_C_of_ne_zero (by omega), sub_zero]
  have h6 : (T_2 + P.coeff 2 * S_2) * b i_last_fin - S_2 * b i1_fin = r * a i_last_fin := by
    have hc2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hB2
    rw [coeff_add, hMY_X_c2, hlin_c2 B, hB_c1, hB_c2, coeff_C_mul] at hc2
    linear_combination - hc2
  have hΓ_exp : (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) =
      C (u j_last) * X + C (u ⟨0, by omega⟩) := by
    ext k
    rcases k with _ | _ | k
    · rw [hcoeff_Γ 0, dif_pos (by omega)]; simp
    · have hk1 : 0 + 1 = 1 := rfl
      rw [hk1, hcoeff_Γ 1, dif_pos (by omega), ← hj_last_eq,
        coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
    · rw [hcoeff_Γ (k + 2), dif_neg (by omega), coeff_add, coeff_C_mul,
        coeff_X_of_ne_one (by omega), mul_zero, zero_add, coeff_C_of_ne_zero (by omega)]
  have hMY_Γ_c2 : (M_Y * (C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)))).coeff 2 =
      r * a i_last_fin * u j_last := by
    rw [hΓ_exp]
    have hexp : M_Y * (C r * (C (u j_last) * X + C (u ⟨0, by omega⟩))) =
        C (r * a i_last_fin * u j_last) * X ^ 2 +
        C (r * (a i_last_fin * u ⟨0, by omega⟩ + (a i_last_fin * P.coeff 2 - a i1_fin) * u j_last)) * X +
        C (r * (a i_last_fin * P.coeff 2 - a i1_fin) * u ⟨0, by omega⟩) := by
      dsimp [M_Y]
      simp only [C_add, C_sub, C_mul]
      ring
    rw [hexp, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
      coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, add_zero,
      coeff_C_of_ne_zero (by omega), add_zero]
  have h7 : (T_2 + P.coeff 2 * S_2) * v i_last_fin - S_2 * v i1_fin = r * a i_last_fin * u j_last := by
    have hc2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hV2
    rw [coeff_add, hMY_Γ_c2, hlin_c2 V, hV_c1, hV_c2, coeff_C_mul] at hc2
    linear_combination - hc2
  have hdeg_A : A.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [A]; rw [hcoeff_poly a m, dif_neg (by omega)]
  have hdeg_RB : (C r * (X - C N)).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X]) (by rw [natDegree_C]; omega))
  have hQ_BA : B * A - C r * (X - C N) = P * Q_AB := by
    rw [mul_comm B A]; exact hQ_AB
  have hmA := cubic_horner_multiplier_master hmonic hdeg3 b A (C r * (X - C N)) Q_AB hdeg_A hdeg_RB hQ_BA
  have h8 : C (b i_last_fin ^ 2) * A - M_Y_dual * Q_AB = C (S_2_dual * a i_last_fin) := by
    have h := hmA.2.1; rwa [hA_c2] at h
  have hA2_eq : M_Y_dual * (C r * (X - C N)) + (C S_2_dual * X - C T_2_dual) * A =
      C (S_2_dual * a i_last_fin) * P := by
    have h := hmA.2.2; rwa [hA_c2] at h
  have h9 : b i_last_fin ^ 2 * a i0_fin - (b i_last_fin * P.coeff 2 - b i1_fin) * Q_AB.coeff 0 =
      S_2_dual * a i_last_fin := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h8
    dsimp [M_Y_dual] at hc0
    rw [coeff_sub, coeff_C_mul, hA_c0, Polynomial.mul_coeff_zero, coeff_add, coeff_C_mul,
      coeff_X_zero, mul_zero, zero_add, coeff_C_zero, coeff_C_zero] at hc0
    exact hc0
  have hlin_dual_c2 : ((C S_2_dual * X - C T_2_dual) * A).coeff 2 =
      S_2_dual * A.coeff 1 - T_2_dual * A.coeff 2 := by
    rw [sub_mul, coeff_sub, mul_comm (C S_2_dual * X) A, ← mul_assoc,
      Polynomial.coeff_mul_X, coeff_mul_C, coeff_C_mul]
    ring
  have hMY_dual_X_c2 : (M_Y_dual * (C r * (X - C N))).coeff 2 = r * b i_last_fin := by
    have hexp : M_Y_dual * (C r * (X - C N)) =
        C (r * b i_last_fin) * X ^ 2 +
        C (r * (b i_last_fin * P.coeff 2 - b i1_fin - b i_last_fin * N)) * X -
        C (r * N * (b i_last_fin * P.coeff 2 - b i1_fin)) := by
      dsimp [M_Y_dual]
      simp only [C_sub, C_mul]
      ring
    rw [hexp, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
      coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, add_zero,
      coeff_C_of_ne_zero (by omega), sub_zero]
  have h10 : (T_2_dual + P.coeff 2 * S_2_dual) * a i_last_fin - S_2_dual * a i1_fin =
      r * b i_last_fin := by
    have hc2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hA2_eq
    rw [coeff_add, hMY_dual_X_c2, hlin_dual_c2, hA_c1, hA_c2, coeff_C_mul] at hc2
    linear_combination - hc2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **Cubic (`g = 3`) `a_0, b_0`-Free Divisor Factorization and 4-Parameter Uniqueness Theorem**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), let
`F_P(u, v) = (u - P.coeff 2 * v) * (u ^ 2 - P.coeff 2 * u * v + P.coeff 1 * v ^ 2) + P.coeff 0 * v ^ 3`
be the shifted homogeneous cubic form (which depends only on `u, v` and is independent of `a_0, b_0`).
Eliminating `a_0` from `T_2 + P.coeff 2 * S_2` via
`a_2 * (T_2 + P.coeff 2 * S_2) = a_1 * S_2 - F_P(a_1, a_2)` yields unconditionally:
1. `(a_2 * b_1 - a_1 * b_2) * S_2 + F_P(a_1, a_2) * b_2 = - (r * a_2 ^ 2)`,
2. `(a_2 * v_1 - a_1 * v_2) * S_2 + F_P(a_1, a_2) * v_2 = - (r * a_2 ^ 2 * u_1)`,
3. `(b_2 * a_1 - b_1 * a_2) * S_2^dual + F_P(b_1, b_2) * a_2 = - (r * b_2 ^ 2)`,
4. `S_2 ∣ (r * a_2 ^ 2 + F_P(a_1, a_2) * b_2)` and
   `(a_2 * b_1 - a_1 * b_2) ∣ (r * a_2 ^ 2 + F_P(a_1, a_2) * b_2)`,
5. Moreover, whenever `r ≠ 0`, `a_2 ≠ 0`, and `S_2 ≠ 0`, the tuple `(r, a_1, a_2, b_2, S_2)` uniquely
   determines the entire system `(a, b, d, N)`. -/
theorem cubic_divisor_equation_and_uniqueness {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let S_2_dual : ℤ := b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i_last_fin +
      P.coeff 1 * b i_last_fin ^ 2 - b i_last_fin * b i0_fin
    let F_P : ℤ → ℤ → ℤ := fun U V ↦
      (U - P.coeff 2 * V) * (U ^ 2 - P.coeff 2 * U * V + P.coeff 1 * V ^ 2) +
      P.coeff 0 * V ^ 3
    (a i_last_fin * b i1_fin - a i1_fin * b i_last_fin) * S_2 +
      F_P (a i1_fin) (a i_last_fin) * b i_last_fin = - (r * a i_last_fin ^ 2) ∧
    (a i_last_fin * v i1_fin - a i1_fin * v i_last_fin) * S_2 +
      F_P (a i1_fin) (a i_last_fin) * v i_last_fin = - (r * a i_last_fin ^ 2 * u j_last) ∧
    (b i_last_fin * a i1_fin - b i1_fin * a i_last_fin) * S_2_dual +
      F_P (b i1_fin) (b i_last_fin) * a i_last_fin = - (r * b i_last_fin ^ 2) ∧
    S_2 ∣ (r * a i_last_fin ^ 2 + F_P (a i1_fin) (a i_last_fin) * b i_last_fin) ∧
    (a i_last_fin * b i1_fin - a i1_fin * b i_last_fin) ∣
      (r * a i_last_fin ^ 2 + F_P (a i1_fin) (a i_last_fin) * b i_last_fin) ∧
    (∀ (d' : ℕ) (N' : ℤ) (a' b' : Fin P.natDegree → ℤ) (Q_AB' : ℤ[X]),
      r ≠ 0 → a i_last_fin ≠ 0 → S_2 ≠ 0 →
      Algebra.norm ℤ (∑ i : Fin P.natDegree, a' i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d' : ℤ) * r →
      (∑ i : Fin P.natDegree, C (a' i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)) - C r * (X - C N') = P * Q_AB' →
      a' i1_fin = a i1_fin →
      a' i_last_fin = a i_last_fin →
      b' i_last_fin = b i_last_fin →
      a' i1_fin ^ 2 - P.coeff 2 * a' i1_fin * a' i_last_fin +
        P.coeff 1 * a' i_last_fin ^ 2 - a' i_last_fin * a' i0_fin = S_2 →
      a' = a ∧ b' = b ∧ d' = d ∧ N' = N) := by
  intro i0_fin i1_fin i_last_fin j_last S_2 S_2_dual F_P
  have hcross := cubic_primal_dual_cross_determinant_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have h6 := hcross.2.2.2.2.2.1
  have h7 := hcross.2.2.2.2.2.2.1
  have h10 := hcross.2.2.2.2.2.2.2.2.2
  have h1 : (a i_last_fin * b i1_fin - a i1_fin * b i_last_fin) * S_2 +
      F_P (a i1_fin) (a i_last_fin) * b i_last_fin = - (r * a i_last_fin ^ 2) := by
    dsimp [F_P, S_2] at h6 ⊢
    linear_combination - a i_last_fin * h6
  have h2 : (a i_last_fin * v i1_fin - a i1_fin * v i_last_fin) * S_2 +
      F_P (a i1_fin) (a i_last_fin) * v i_last_fin = - (r * a i_last_fin ^ 2 * u j_last) := by
    dsimp [F_P, S_2] at h7 ⊢
    linear_combination - a i_last_fin * h7
  have h3 : (b i_last_fin * a i1_fin - b i1_fin * a i_last_fin) * S_2_dual +
      F_P (b i1_fin) (b i_last_fin) * a i_last_fin = - (r * b i_last_fin ^ 2) := by
    dsimp [F_P, S_2_dual] at h10 ⊢
    linear_combination - b i_last_fin * h10
  have h4 : S_2 ∣ (r * a i_last_fin ^ 2 + F_P (a i1_fin) (a i_last_fin) * b i_last_fin) := by
    refine ⟨- (a i_last_fin * b i1_fin - a i1_fin * b i_last_fin), ?_⟩
    linear_combination h1
  have h5 : (a i_last_fin * b i1_fin - a i1_fin * b i_last_fin) ∣
      (r * a i_last_fin ^ 2 + F_P (a i1_fin) (a i_last_fin) * b i_last_fin) := by
    refine ⟨- S_2, ?_⟩
    linear_combination h1
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro d' N' a' b' Q_AB' hr_ne ha2_ne hS2_ne hnorm_x' hQ_AB' ha1_eq ha2_eq hb2_eq hS2_eq
  have ha0_eq : a' i0_fin = a i0_fin := by
    apply mul_left_cancel₀ ha2_ne
    have h_diff : a i_last_fin * a' i0_fin - a i_last_fin * a i0_fin = 0 := by
      dsimp [S_2] at hS2_eq
      rw [ha1_eq, ha2_eq] at hS2_eq
      linear_combination - hS2_eq
    linear_combination h_diff
  have ha_eq : a' = a := by
    funext i
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
    rcases hi with h0 | h1_idx | h2_idx
    · have hi_eq : i = i0_fin := Fin.ext h0
      rw [hi_eq, ha0_eq]
    · have hi_eq : i = i1_fin := Fin.ext h1_idx
      rw [hi_eq, ha1_eq]
    · have hi_eq : i = i_last_fin := by ext; change (i : ℕ) = P.natDegree - 1; omega
      rw [hi_eq, ha2_eq]
  rw [ha_eq] at hnorm_x' hQ_AB'
  have hdeg_B' : (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero (fun j _ ↦ ?_)
    have hne : m ≠ (j : ℕ) := by omega
    simp [hne]
  have hdeg_RB' : (C r * (X - C N')).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X]) (by rw [natDegree_C]; omega))
  have hmB' := cubic_horner_multiplier_master hmonic hdeg3 a
    (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)) (C r * (X - C N')) Q_AB'
    hdeg_B' hdeg_RB' hQ_AB'
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hB'_c2 : (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)).coeff 2 = b i_last_fin := by
    rw [hcoeff_poly b' 2, dif_pos (by omega), ← hlast_eq, hb2_eq]
  have hB'_c1 : (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)).coeff 1 = b' i1_fin := by
    rw [hcoeff_poly b' 1, dif_pos (by omega)]
  have hB'_c0 : (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)).coeff 0 = b' i0_fin := by
    rw [hcoeff_poly b' 0, dif_pos (by omega)]
  let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) - P.coeff 0 * a i_last_fin ^ 2
  let M_Y : ℤ[X] := C (a i_last_fin) * X + C (a i_last_fin * P.coeff 2 - a i1_fin)
  have hB2' : M_Y * (C r * (X - C N')) +
      (C S_2 * X - C T_2) * (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)) =
      C (S_2 * b i_last_fin) * P := by
    have h := hmB'.2.2; rwa [hB'_c2] at h
  have hMY_X_c2' : (M_Y * (C r * (X - C N'))).coeff 2 = r * a i_last_fin := by
    have hexp : M_Y * (C r * (X - C N')) =
        C (r * a i_last_fin) * X ^ 2 +
        C (r * (a i_last_fin * P.coeff 2 - a i1_fin - a i_last_fin * N')) * X -
        C (r * N' * (a i_last_fin * P.coeff 2 - a i1_fin)) := by
      dsimp [M_Y]
      simp only [C_sub, C_mul]
      ring
    rw [hexp, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
      coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, add_zero,
      coeff_C_of_ne_zero (by omega), sub_zero]
  have hlin_c2' : ((C S_2 * X - C T_2) * (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ))).coeff 2 =
      S_2 * b' i1_fin - T_2 * b i_last_fin := by
    rw [sub_mul, coeff_sub, mul_comm (C S_2 * X) _, ← mul_assoc,
      Polynomial.coeff_mul_X, coeff_mul_C, coeff_C_mul, hB'_c1, hB'_c2]
    ring
  have h6' : (T_2 + P.coeff 2 * S_2) * b i_last_fin - S_2 * b' i1_fin = r * a i_last_fin := by
    have hc2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hB2'
    rw [coeff_add, hMY_X_c2', hlin_c2', coeff_C_mul] at hc2
    linear_combination - hc2
  have hb1_eq : b' i1_fin = b i1_fin := by
    apply mul_left_cancel₀ hS2_ne
    linear_combination h6 - h6'
  have hsublead := poly_quotient_subleading_coeff_and_horner_lead hmonic (by omega) N r a b Q_AB hQ_AB
  have hsublead' := poly_quotient_subleading_coeff_and_horner_lead hmonic (by omega) N' r a b' Q_AB' hQ_AB'
  have hsub3 : P.natDegree - 3 = 0 := by omega
  have hpenult_eq : (⟨P.natDegree - 2, by omega⟩ : Fin P.natDegree) = i1_fin := by
    ext; change P.natDegree - 2 = 1; omega
  have hQ'_c0 : Q_AB'.coeff 0 = Q_AB.coeff 0 := by
    have h1_sub := hsublead.1
    have h2_sub := hsublead'.1
    change Q_AB.coeff (P.natDegree - 3) =
      a i_last_fin * b ⟨P.natDegree - 2, _⟩ + a ⟨P.natDegree - 2, _⟩ * b i_last_fin -
        P.coeff (P.natDegree - 1) * a i_last_fin * b i_last_fin at h1_sub
    change Q_AB'.coeff (P.natDegree - 3) =
      a i_last_fin * b' ⟨P.natDegree - 2, _⟩ + a ⟨P.natDegree - 2, _⟩ * b' i_last_fin -
        P.coeff (P.natDegree - 1) * a i_last_fin * b' i_last_fin at h2_sub
    rw [hsub3, hpenult_eq] at h1_sub h2_sub
    rw [h2_sub, h1_sub, hb1_eq, hb2_eq]
  have hhorner := cubic_horner_multiplier_elimination_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hc0_B : a i_last_fin ^ 2 * b i0_fin - (a i_last_fin * P.coeff 2 - a i1_fin) * Q_AB.coeff 0 =
      S_2 * b i_last_fin := hhorner.2.2.2.2.2.2.1
  have hB1' : C (a i_last_fin ^ 2) * (∑ i : Fin P.natDegree, C (b' i) * X ^ (i : ℕ)) - M_Y * Q_AB' =
      C (S_2 * b i_last_fin) := by
    have h := hmB'.2.1; rwa [hB'_c2] at h
  have hc0_B' : a i_last_fin ^ 2 * b' i0_fin - (a i_last_fin * P.coeff 2 - a i1_fin) * Q_AB.coeff 0 =
      S_2 * b i_last_fin := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hB1'
    dsimp [M_Y] at hc0
    rw [coeff_sub, coeff_C_mul, hB'_c0, Polynomial.mul_coeff_zero, coeff_add, coeff_C_mul,
      coeff_X_zero, mul_zero, zero_add, coeff_C_zero, hQ'_c0, coeff_C_zero] at hc0
    exact hc0
  have hb0_eq : b' i0_fin = b i0_fin := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha2_ne)
    linear_combination hc0_B' - hc0_B
  have hb_eq : b' = b := by
    funext i
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
    rcases hi with h0 | h1_idx | h2_idx
    · have hi_eq : i = i0_fin := Fin.ext h0
      rw [hi_eq, hb0_eq]
    · have hi_eq : i = i1_fin := Fin.ext h1_idx
      rw [hi_eq, hb1_eq]
    · have hi_eq : i = i_last_fin := by ext; change (i : ℕ) = P.natDegree - 1; omega
      rw [hi_eq, hb2_eq]
  rw [hb_eq] at hsublead'
  have hd_eq_z : (d' : ℤ) = (d : ℤ) := by
    apply mul_right_cancel₀ hr_ne
    rw [← hnorm_x', ← hnorm_x]
  have hd_eq : d' = d := Nat.cast_injective hd_eq_z
  have hrN := hsublead.2.2 hdeg3
  have hrN' := hsublead'.2.2 hdeg3
  have hN_eq : N' = N := by
    apply mul_left_cancel₀ hr_ne
    linear_combination hrN' - hrN
  exact ⟨ha_eq, hb_eq, hd_eq, hN_eq⟩

/-- **Cubic (`g = 3`) Adjugate-Horner Alignment and Primal-Dual Multiplier Product Identities**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), combining the Bézout identity
`B * Q_{AY₀} - Y₀ * Q_{AB} = C (r * s_last)` with the primal and dual Horner multiplier equations
yields unconditionally:
1. `C S_2 * E_Y = C (r * s_last) * M_Y` and `C S_2 * E_Q = C (a_2 ^ 2 * r * s_last)`,
2. `S_2 * (b_2 * M.adjugate i₁ i₀ - s_last * b_1) = r * s_last * a_2` and
   `S_2 * (b_2 * M.adjugate i₀ i₀ - s_last * b_0) = r * s_last * (a_2 * P.coeff 2 - a_1)`,
3. `S_2 * (b_2 * Q_{AY₀}.coeff 0 - s_last * Q_{AB}.coeff 0) = a_2 ^ 2 * r * s_last`,
4. `r * (S_2 * t_last - s_last * T_2) = 0` and
   `r * S_2 * (d : ℤ) * b_2 = r * s_last * (T_2 - S_2 * N)`,
5. `r * s_last * (S_2 * (b_1 - (N + P.coeff 2) * b_2) + r * a_2) = r * S_2 * (d : ℤ) * b_2 ^ 2`,
6. `a_2 * (S_2 * S_2_dual + r * (a_2 * b_2 * N + Q_{AB}.coeff 0)) = 0` and
   `b_2 * (S_2 * S_2_dual + r * (a_2 * b_2 * N + Q_{AB}.coeff 0)) = 0`,
7. `(T_2 + P.coeff 2 * S_2) * b_1 - S_2 * (b_0 + P.coeff 2 * b_1 - P.coeff 1 * b_2) =
     r * (a_2 * P.coeff 2 - a_1 - a_2 * N)` and
   `T_2 * b_0 + P.coeff 0 * S_2 * b_2 = - (r * (a_2 * P.coeff 2 - a_1) * N)`. -/
theorem cubic_adjugate_horner_and_dual_product_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let t_last : ℤ := M.adjugate i_last i₁
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let E_Y : ℤ[X] := C (b i_last_fin) * Y₀ - C s_last * B
    let E_Q : ℤ[X] := C (b i_last_fin) * Q_AY₀ - C s_last * Q_AB
    let M_Y : ℤ[X] := C (a i_last_fin) * X + C (a i_last_fin * P.coeff 2 - a i1_fin)
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i_last_fin ^ 2
    let S_2_dual : ℤ := b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i_last_fin +
      P.coeff 1 * b i_last_fin ^ 2 - b i_last_fin * b i0_fin
    C S_2 * E_Y = C (r * s_last) * M_Y ∧
    C S_2 * E_Q = C (a i_last_fin ^ 2 * r * s_last) ∧
    S_2 * (b i_last_fin * M.adjugate i₁ i₀ - s_last * b i1_fin) = r * s_last * a i_last_fin ∧
    S_2 * (b i_last_fin * M.adjugate i₀ i₀ - s_last * b i0_fin) =
      r * s_last * (a i_last_fin * P.coeff 2 - a i1_fin) ∧
    S_2 * (b i_last_fin * Q_AY₀.coeff 0 - s_last * Q_AB.coeff 0) =
      a i_last_fin ^ 2 * r * s_last ∧
    r * (S_2 * t_last - s_last * T_2) = 0 ∧
    r * S_2 * (d : ℤ) * b i_last_fin = r * s_last * (T_2 - S_2 * N) ∧
    r * s_last * (S_2 * (b i1_fin - (N + P.coeff 2) * b i_last_fin) + r * a i_last_fin) =
      r * S_2 * (d : ℤ) * b i_last_fin ^ 2 ∧
    a i_last_fin * (S_2 * S_2_dual + r * (a i_last_fin * b i_last_fin * N + Q_AB.coeff 0)) = 0 ∧
    b i_last_fin * (S_2 * S_2_dual + r * (a i_last_fin * b i_last_fin * N + Q_AB.coeff 0)) = 0 ∧
    T_2 * b i0_fin + P.coeff 0 * S_2 * b i_last_fin =
      - (r * (a i_last_fin * P.coeff 2 - a i1_fin) * N) := by
  intro pb x i₀ i₁ i_last i0_fin i1_fin i_last_fin M s_last t_last A B Y₀ Q_AY₀ E_Y E_Q M_Y S_2 T_2 S_2_dual
  have hdeg : 3 ≤ P.natDegree := by omega
  have hadj := adjugate_quotient_bezout_identities hmonic (by omega) d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hbezout : B * Q_AY₀ - Y₀ * Q_AB = C (r * s_last) := hadj.2.2.2.2.2
  have hhorner := cubic_horner_multiplier_elimination_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hB1 : C (a i_last_fin ^ 2) * B - M_Y * Q_AB = C (S_2 * b i_last_fin) := hhorner.1
  have hB2 : M_Y * (C r * (X - C N)) + (C S_2 * X - C T_2) * B = C (S_2 * b i_last_fin) * P :=
    hhorner.2.1
  have hY1 : C (a i_last_fin ^ 2) * Y₀ - M_Y * Q_AY₀ = C (S_2 * s_last) := hhorner.2.2.2.2.1
  have hc0_B : a i_last_fin ^ 2 * b i0_fin - (a i_last_fin * P.coeff 2 - a i1_fin) * Q_AB.coeff 0 =
      S_2 * b i_last_fin := hhorner.2.2.2.2.2.2.1
  have hcross := cubic_primal_dual_cross_determinant_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have h6 : (T_2 + P.coeff 2 * S_2) * b i_last_fin - S_2 * b i1_fin = r * a i_last_fin :=
    hcross.2.2.2.2.2.1
  have h9 : b i_last_fin ^ 2 * a i0_fin - (b i_last_fin * P.coeff 2 - b i1_fin) * Q_AB.coeff 0 =
      S_2_dual * a i_last_fin := hcross.2.2.2.2.2.2.2.2.1
  have h10 : (b i0_fin * (b i_last_fin * P.coeff 2 - b i1_fin) - P.coeff 0 * b i_last_fin ^ 2 +
      P.coeff 2 * S_2_dual) * a i_last_fin - S_2_dual * a i1_fin = r * b i_last_fin :=
    hcross.2.2.2.2.2.2.2.2.2
  have h1 : C S_2 * E_Y = C (r * s_last) * M_Y := by
    dsimp [E_Y]
    simp only [C_mul] at hB1 hY1 hbezout ⊢
    linear_combination - Y₀ * hB1 + B * hY1 + M_Y * hbezout
  have h2 : C S_2 * E_Q = C (a i_last_fin ^ 2 * r * s_last) := by
    dsimp [E_Q]
    simp only [C_mul] at hB1 hY1 hbezout ⊢
    linear_combination - Q_AY₀ * hB1 + Q_AB * hY1 + C (a i_last_fin ^ 2) * hbezout
  have hmod := degree_drop_adjugate_modByMonic_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hEY_coeff := hmod.2.2.2.2.2
  have hEY_c1 : E_Y.coeff 1 = b i_last_fin * M.adjugate i₁ i₀ - s_last * b i1_fin :=
    hEY_coeff i1_fin
  have hEY_c0 : E_Y.coeff 0 = b i_last_fin * M.adjugate i₀ i₀ - s_last * b i0_fin :=
    hEY_coeff i0_fin
  have h3 : S_2 * (b i_last_fin * M.adjugate i₁ i₀ - s_last * b i1_fin) =
      r * s_last * a i_last_fin := by
    have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) h1
    dsimp [M_Y] at hc1
    rw [coeff_C_mul, hEY_c1, coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_one, mul_one,
      coeff_C_of_ne_zero one_ne_zero, add_zero] at hc1
    exact hc1
  have h4 : S_2 * (b i_last_fin * M.adjugate i₀ i₀ - s_last * b i0_fin) =
      r * s_last * (a i_last_fin * P.coeff 2 - a i1_fin) := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h1
    dsimp [M_Y] at hc0
    rw [coeff_C_mul, hEY_c0, coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero,
      zero_add, coeff_C_zero] at hc0
    exact hc0
  have h5 : S_2 * (b i_last_fin * Q_AY₀.coeff 0 - s_last * Q_AB.coeff 0) =
      a i_last_fin ^ 2 * r * s_last := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h2
    dsimp [E_Q] at hc0
    rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_zero] at hc0
    exact hc0
  have hdrop := degree_drop_adjugate_elimination_identities hmonic hdeg d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hAEY_eq : A * E_Y + C r * (C s_last * X - C t_last) = P * E_Q := hdrop.2.2.1
  have hdeg_B : B.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    dsimp [B]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero (fun j _ ↦ ?_)
    have hne : m ≠ (j : ℕ) := by omega
    simp [hne]
  have hdeg_RB : (C r * (X - C N)).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X]) (by rw [natDegree_C]; omega))
  have hmB := cubic_horner_multiplier_master hmonic hdeg3 a B (C r * (X - C N)) Q_AB hdeg_B hdeg_RB hQ_AB
  have hAMY : A * M_Y + (C S_2 * X - C T_2) = P * C (a i_last_fin ^ 2) := hmB.1
  have h_lin : C S_2 * (C r * (C s_last * X - C t_last)) -
      C (r * s_last) * (C S_2 * X - C T_2) = 0 := by
    simp only [C_mul] at h1 h2 hAMY ⊢
    linear_combination C S_2 * hAEY_eq - A * h1 + P * h2 - C r * C s_last * hAMY
  have h6_id : r * (S_2 * t_last - s_last * T_2) = 0 := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h_lin
    simp only [coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, zero_sub, coeff_C_zero,
      coeff_zero] at hc0
    linear_combination - hc0
  have hdb_last := hdb i_last_fin
  change (d : ℤ) * b i_last_fin = t_last - s_last * N at hdb_last
  have h7_id : r * S_2 * (d : ℤ) * b i_last_fin = r * s_last * (T_2 - S_2 * N) := by
    linear_combination r * S_2 * hdb_last + h6_id
  have h8_id : r * s_last * (S_2 * (b i1_fin - (N + P.coeff 2) * b i_last_fin) + r * a i_last_fin) =
      r * S_2 * (d : ℤ) * b i_last_fin ^ 2 := by
    linear_combination - b i_last_fin * h7_id - r * s_last * h6
  have hsublead := poly_quotient_subleading_coeff_and_horner_lead hmonic (by omega) N r a b Q_AB hQ_AB
  have hsub3 : P.natDegree - 3 = 0 := by omega
  have hpenult_eq : (⟨P.natDegree - 2, by omega⟩ : Fin P.natDegree) = i1_fin := by
    ext; change P.natDegree - 2 = 1; omega
  have hlast_eq_sub : (⟨P.natDegree - 1, by omega⟩ : Fin P.natDegree) = i_last_fin := rfl
  have h1_sub := hsublead.1
  change Q_AB.coeff (P.natDegree - 3) =
    a i_last_fin * b ⟨P.natDegree - 2, _⟩ + a ⟨P.natDegree - 2, _⟩ * b i_last_fin -
      P.coeff (P.natDegree - 1) * a i_last_fin * b i_last_fin at h1_sub
  have hrN := hsublead.2.2 hdeg3
  change r * N = P.coeff 0 *
    (a i_last_fin * b ⟨P.natDegree - 2, _⟩ + a ⟨P.natDegree - 2, _⟩ * b i_last_fin -
      P.coeff (P.natDegree - 1) * a i_last_fin * b i_last_fin) - a i0_fin * b i0_fin at hrN
  rw [hsub3, hpenult_eq] at h1_sub
  rw [hpenult_eq, ← h1_sub] at hrN
  have h9_id : a i_last_fin * (S_2 * S_2_dual + r * (a i_last_fin * b i_last_fin * N + Q_AB.coeff 0)) = 0 := by
    dsimp [T_2] at h6
    linear_combination - S_2 * h9 - a i0_fin * b i_last_fin * hc0_B - Q_AB.coeff 0 * h6 +
      a i_last_fin ^ 2 * b i_last_fin * hrN
  have h10_id : b i_last_fin * (S_2 * S_2_dual + r * (a i_last_fin * b i_last_fin * N + Q_AB.coeff 0)) = 0 := by
    linear_combination - S_2_dual * hc0_B - b i0_fin * a i_last_fin * h9 - Q_AB.coeff 0 * h10 +
      b i_last_fin ^ 2 * a i_last_fin * hrN
  have h11_id : T_2 * b i0_fin + P.coeff 0 * S_2 * b i_last_fin =
      - (r * (a i_last_fin * P.coeff 2 - a i1_fin) * N) := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hB2
    have hB_c0 : B.coeff 0 = b i0_fin := by
      dsimp [B]
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i0_fin]
      · simp [i0_fin]
      · intro j _ hj; have hne : (0 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    dsimp [M_Y] at hc0
    rw [coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, zero_add, coeff_C_zero,
      coeff_C_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
      coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub,
      hB_c0] at hc0
    linear_combination - hc0
  exact ⟨h1, h2, h3, h4, h5, h6_id, h7_id, h8_id, h9_id, h10_id, h11_id⟩

/-- **Universal Cubic (`g = 3`) Horner Quotient Elimination Master Theorem**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), any `a : Fin P.natDegree → ℤ`, and any
polynomials `W, R_W, Q_W : ℤ[X]` with `W.natDegree ≤ 2`, `R_W.natDegree ≤ 1`, and
`A * W - R_W = P * Q_W`, eliminating `P` and `W` via `cubic_horner_multiplier_master` yields:
1. `C (a_2 ^ 2) * R_W + (C S_2 * X - C T_2) * Q_W = C (S_2 * W.coeff 2) * A`,
2. `Q_W.coeff 1 = a_2 * W.coeff 2`,
3. `a_2 ^ 2 * R_W.coeff 0 - T_2 * Q_W.coeff 0 = S_2 * W.coeff 2 * a_0`,
4. `a_2 ^ 2 * R_W.coeff 1 + S_2 * Q_W.coeff 0 - T_2 * a_2 * W.coeff 2 = S_2 * W.coeff 2 * a_1`,
5. `a_2 ^ 2 * (T_2 * R_W.coeff 1 + S_2 * R_W.coeff 0) =
     W.coeff 2 * (a_2 * T_2 ^ 2 + a_1 * T_2 * S_2 + a_0 * S_2 ^ 2)`. -/
theorem cubic_horner_quotient_elimination_master {P : ℤ[X]} (hmonic : P.Monic)
    (hdeg3 : P.natDegree = 3) (a : Fin P.natDegree → ℤ)
    (W R_W Q_W : ℤ[X]) (hdeg_W : W.natDegree ≤ 2) (hdeg_RW : R_W.natDegree ≤ 1)
    (hQW : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) * W - R_W = P * Q_W) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i_last_fin ^ 2
    C (a i_last_fin ^ 2) * R_W + (C S_2 * X - C T_2) * Q_W = C (S_2 * W.coeff 2) * A ∧
    Q_W.coeff 1 = a i_last_fin * W.coeff 2 ∧
    a i_last_fin ^ 2 * R_W.coeff 0 - T_2 * Q_W.coeff 0 = S_2 * W.coeff 2 * a i0_fin ∧
    a i_last_fin ^ 2 * R_W.coeff 1 + S_2 * Q_W.coeff 0 - T_2 * a i_last_fin * W.coeff 2 =
      S_2 * W.coeff 2 * a i1_fin ∧
    a i_last_fin ^ 2 * (T_2 * R_W.coeff 1 + S_2 * R_W.coeff 0) =
      W.coeff 2 * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) := by
  intro i0_fin i1_fin i_last_fin A S_2 T_2
  have hm := cubic_horner_multiplier_master hmonic hdeg3 a W R_W Q_W hdeg_W hdeg_RW hQW
  have hm1 := hm.1
  have hm2 := hm.2.1
  have h1 : C (a i_last_fin ^ 2) * R_W + (C S_2 * X - C T_2) * Q_W = C (S_2 * W.coeff 2) * A := by
    linear_combination - C (a i_last_fin ^ 2) * hQW + Q_W * hm1 + A * hm2
  have hcoeff_A : ∀ k : ℕ, A.coeff k = if hk : k < P.natDegree then a ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [A]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hA_c2 : A.coeff 2 = a i_last_fin := by
    rw [hcoeff_A 2, dif_pos (by omega), hlast_eq]
  have hA_c1 : A.coeff 1 = a i1_fin := by
    rw [hcoeff_A 1, dif_pos (by omega)]
  have hA_c0 : A.coeff 0 = a i0_fin := by
    rw [hcoeff_A 0, dif_pos (by omega)]
  have hdeg_A : A.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hcoeff_A m, dif_neg (by omega)]
  have hdeg_AW : (A * W).natDegree ≤ 2 + 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_A hdeg_W)
  have hdeg_PQW : (P * Q_W).natDegree ≤ 4 := by
    rw [← hQW]
    exact (natDegree_sub_le _ _).trans (max_le hdeg_AW (by omega))
  have hdeg_QW : Q_W.natDegree ≤ 1 := by
    by_cases hQ0 : Q_W = 0
    · rw [hQ0, natDegree_zero]; omega
    · have hmul := hmonic.natDegree_mul' hQ0
      rw [hmul, hdeg3] at hdeg_PQW
      omega
  have hdeg_P : P.natDegree ≤ 3 := by omega
  have hP_c3 : P.coeff 3 = 1 := by
    rw [← hdeg3, Polynomial.coeff_natDegree, hmonic.leadingCoeff]
  have h2 : Q_W.coeff 1 = a i_last_fin * W.coeff 2 := by
    have hc4 := congr_arg (fun p : ℤ[X] ↦ p.coeff 4) hQW
    have hAW_c4 : (A * W).coeff (2 + 2) = A.coeff 2 * W.coeff 2 :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_A hdeg_W
    have hPQW_c4 : (P * Q_W).coeff (3 + 1) = P.coeff 3 * Q_W.coeff 1 :=
      Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg_P hdeg_QW
    have hRW_c4 : R_W.coeff 4 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h22 : (2 + 2 : ℕ) = 4 := rfl
    have h31 : (3 + 1 : ℕ) = 4 := rfl
    rw [h22, hA_c2] at hAW_c4
    rw [h31, hP_c3, one_mul] at hPQW_c4
    rw [coeff_sub, hAW_c4, hRW_c4, sub_zero, hPQW_c4] at hc4
    exact hc4.symm
  have h3 : a i_last_fin ^ 2 * R_W.coeff 0 - T_2 * Q_W.coeff 0 = S_2 * W.coeff 2 * a i0_fin := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h1
    rw [coeff_add, coeff_C_mul, Polynomial.mul_coeff_zero, coeff_sub, coeff_C_mul,
      coeff_X_zero, mul_zero, coeff_C_zero, zero_sub, coeff_C_mul, hA_c0] at hc0
    linear_combination hc0
  have hlin_QW_c1 : ((C S_2 * X - C T_2) * Q_W).coeff 1 = S_2 * Q_W.coeff 0 - T_2 * Q_W.coeff 1 := by
    rw [sub_mul, coeff_sub, mul_comm (C S_2 * X) Q_W, ← mul_assoc,
      Polynomial.coeff_mul_X, coeff_mul_C, coeff_C_mul]
    ring
  have h4 : a i_last_fin ^ 2 * R_W.coeff 1 + S_2 * Q_W.coeff 0 - T_2 * a i_last_fin * W.coeff 2 =
      S_2 * W.coeff 2 * a i1_fin := by
    have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) h1
    rw [coeff_add, coeff_C_mul, hlin_QW_c1, h2, coeff_C_mul, hA_c1] at hc1
    linear_combination hc1
  have h5 : a i_last_fin ^ 2 * (T_2 * R_W.coeff 1 + S_2 * R_W.coeff 0) =
      W.coeff 2 * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) := by
    linear_combination T_2 * h4 + S_2 * h3
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Cubic (`g = 3`) Horner Quotient Elimination and Resultant Evaluation Identities**:
Applying `cubic_horner_quotient_elimination_master` to `(B, C r * (X - C N), Q_{AB})`,
`(V, C r * Γ, Q_{AV})`, and `(Y₀, C (d * r), Q_{AY₀})` yields unconditionally:
1. `C (a_2 ^ 2 * r) * (X - C N) + (C S_2 * X - C T_2) * Q_{AB} = C (S_2 * b_2) * A`,
2. `C (a_2 ^ 2 * r) * Γ + (C S_2 * X - C T_2) * Q_{AV} = C (S_2 * v_2) * A`,
3. `C (a_2 ^ 2 * (d : ℤ) * r) + (C S_2 * X - C T_2) * Q_{AY₀} = C (S_2 * s_last) * A`,
4. `a_2 ^ 2 * r * N + T_2 * Q_{AB}.coeff 0 + S_2 * b_2 * a_0 = 0`,
5. `a_2 ^ 2 * r * u_0 - T_2 * Q_{AV}.coeff 0 = S_2 * v_2 * a_0`,
6. `a_2 ^ 2 * (d : ℤ) * r - T_2 * Q_{AY₀}.coeff 0 = S_2 * s_last * a_0`,
7. `a_2 ^ 2 * r * (T_2 - S_2 * N) = b_2 * (a_2 * T_2 ^ 2 + a_1 * T_2 * S_2 + a_0 * S_2 ^ 2)`,
8. `a_2 ^ 2 * r * (T_2 * u_1 + S_2 * u_0) = v_2 * (a_2 * T_2 ^ 2 + a_1 * T_2 * S_2 + a_0 * S_2 ^ 2)`,
9. `a_2 ^ 2 * (d : ℤ) * r * S_2 = s_last * (a_2 * T_2 ^ 2 + a_1 * T_2 * S_2 + a_0 * S_2 ^ 2)`. -/
theorem cubic_horner_quotient_elimination_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (_hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j₀ : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Y₀ : ℤ[X] := ∑ i : Fin P.natDegree, C (M.adjugate i i₀) * X ^ (i : ℕ)
    let Q_AY₀ : ℤ[X] := (A * Y₀) /ₘ P
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i_last_fin ^ 2
    C (a i_last_fin ^ 2 * r) * (X - C N) + (C S_2 * X - C T_2) * Q_AB =
      C (S_2 * b i_last_fin) * A ∧
    C (a i_last_fin ^ 2 * r) * Γ + (C S_2 * X - C T_2) * Q_AV =
      C (S_2 * v i_last_fin) * A ∧
    C (a i_last_fin ^ 2 * (d : ℤ) * r) + (C S_2 * X - C T_2) * Q_AY₀ =
      C (S_2 * s_last) * A ∧
    a i_last_fin ^ 2 * r * N + T_2 * Q_AB.coeff 0 + S_2 * b i_last_fin * a i0_fin = 0 ∧
    a i_last_fin ^ 2 * r * u j₀ - T_2 * Q_AV.coeff 0 = S_2 * v i_last_fin * a i0_fin ∧
    a i_last_fin ^ 2 * (d : ℤ) * r - T_2 * Q_AY₀.coeff 0 = S_2 * s_last * a i0_fin ∧
    a i_last_fin ^ 2 * r * (T_2 - S_2 * N) =
      b i_last_fin * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) ∧
    a i_last_fin ^ 2 * r * (T_2 * u j_last + S_2 * u j₀) =
      v i_last_fin * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) ∧
    a i_last_fin ^ 2 * (d : ℤ) * r * S_2 =
      s_last * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) := by
  intro pb x i₀ i_last i0_fin i1_fin i_last_fin j₀ j_last M s_last A Γ Y₀ Q_AY₀ S_2 T_2
  let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
  let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hcoeff_Γ : ∀ k : ℕ, Γ.coeff k =
      if hk : k < P.natDegree - 1 then u ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [Γ]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  let s : Fin P.natDegree → ℤ :=
    fun i ↦ M.adjugate ⟨i.1, by change i.1 < P.natDegree; exact i.2⟩ i₀
  have hY₀_s : Y₀ = ∑ i : Fin P.natDegree, C (s i) * X ^ (i : ℕ) := rfl
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hjlast_eq : j_last = ⟨1, by omega⟩ := by
    ext; change P.natDegree - 2 = 1; omega
  have hdeg_B : B.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [B]; rw [hcoeff_poly b m, dif_neg (by omega)]
  have hdeg_V : V.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [V]; rw [hcoeff_poly v m, dif_neg (by omega)]
  have hdeg_Y₀ : Y₀.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hY₀_s, hcoeff_poly s m, dif_neg (by omega)]
  have hdeg_RB : (C r * (X - C N)).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X]) (by rw [natDegree_C]; omega))
  have hdeg_RV : (C r * Γ).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; rw [hcoeff_Γ m, dif_neg (by omega)]
  have hdeg_RY₀ : (C ((d : ℤ) * r)).natDegree ≤ 1 := by
    rw [natDegree_C]; omega
  have hadj := adjugate_quotient_bezout_identities hmonic (by omega) d hd N r a b Q_AB hx hnorm_x hQ_AB hdb
  have hAY₀_eq : A * Y₀ - C ((d : ℤ) * r) = P * Q_AY₀ := hadj.1
  have hmB := cubic_horner_quotient_elimination_master hmonic hdeg3 a B (C r * (X - C N)) Q_AB
    hdeg_B hdeg_RB hQ_AB
  have hmV := cubic_horner_quotient_elimination_master hmonic hdeg3 a V (C r * Γ) Q_AV
    hdeg_V hdeg_RV hQ_AV
  have hmY₀ := cubic_horner_quotient_elimination_master hmonic hdeg3 a Y₀ (C ((d : ℤ) * r)) Q_AY₀
    hdeg_Y₀ hdeg_RY₀ hAY₀_eq
  have hB_c2 : B.coeff 2 = b i_last_fin := by
    dsimp [B]; rw [hcoeff_poly b 2, dif_pos (by omega), hlast_eq]
  have hV_c2 : V.coeff 2 = v i_last_fin := by
    dsimp [V]; rw [hcoeff_poly v 2, dif_pos (by omega), hlast_eq]
  have hY₀_c2 : Y₀.coeff 2 = s_last := by
    rw [hY₀_s, hcoeff_poly s 2, dif_pos (by omega)]
    change M.adjugate ⟨2, _⟩ i₀ = M.adjugate i_last i₀
    have h2 : (⟨2, by change 2 < P.natDegree; omega⟩ : Fin pb.dim) = i_last := by
      ext; change 2 = P.natDegree - 1; omega
    rw [h2]
  have hRB_c0 : (C r * (X - C N)).coeff 0 = - (r * N) := by
    rw [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg]
  have hRB_c1 : (C r * (X - C N)).coeff 1 = r := by
    rw [coeff_C_mul, coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, mul_one]
  have hRV_c0 : (C r * Γ).coeff 0 = r * u j₀ := by
    rw [coeff_C_mul, hcoeff_Γ 0, dif_pos (by omega)]
  have hRV_c1 : (C r * Γ).coeff 1 = r * u j_last := by
    rw [coeff_C_mul, hcoeff_Γ 1, dif_pos (by omega), hjlast_eq]
  have hRY₀_c0 : (C ((d : ℤ) * r)).coeff 0 = (d : ℤ) * r := coeff_C_zero
  have hRY₀_c1 : (C ((d : ℤ) * r)).coeff 1 = 0 := coeff_C_of_ne_zero one_ne_zero
  have h1 : C (a i_last_fin ^ 2 * r) * (X - C N) + (C S_2 * X - C T_2) * Q_AB =
      C (S_2 * b i_last_fin) * A := by
    have h := hmB.1
    rw [hB_c2, ← mul_assoc, ← C_mul] at h
    exact h
  have h2 : C (a i_last_fin ^ 2 * r) * Γ + (C S_2 * X - C T_2) * Q_AV =
      C (S_2 * v i_last_fin) * A := by
    have h := hmV.1
    rw [hV_c2, ← mul_assoc, ← C_mul] at h
    exact h
  have h3 : C (a i_last_fin ^ 2 * (d : ℤ) * r) + (C S_2 * X - C T_2) * Q_AY₀ =
      C (S_2 * s_last) * A := by
    have h := hmY₀.1
    rw [hY₀_c2, ← C_mul, ← mul_assoc] at h
    exact h
  have h4 : a i_last_fin ^ 2 * r * N + T_2 * Q_AB.coeff 0 + S_2 * b i_last_fin * a i0_fin = 0 := by
    have h := hmB.2.2.1
    rw [hB_c2, hRB_c0] at h
    linear_combination - h
  have h5 : a i_last_fin ^ 2 * r * u j₀ - T_2 * Q_AV.coeff 0 = S_2 * v i_last_fin * a i0_fin := by
    have h := hmV.2.2.1
    rw [hV_c2, hRV_c0] at h
    linear_combination h
  have h6 : a i_last_fin ^ 2 * (d : ℤ) * r - T_2 * Q_AY₀.coeff 0 = S_2 * s_last * a i0_fin := by
    have h := hmY₀.2.2.1
    rw [hY₀_c2, hRY₀_c0] at h
    linear_combination h
  have h7 : a i_last_fin ^ 2 * r * (T_2 - S_2 * N) =
      b i_last_fin * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) := by
    have h := hmB.2.2.2.2
    rw [hB_c2, hRB_c1, hRB_c0] at h
    linear_combination h
  have h8 : a i_last_fin ^ 2 * r * (T_2 * u j_last + S_2 * u j₀) =
      v i_last_fin * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) := by
    have h := hmV.2.2.2.2
    rw [hV_c2, hRV_c1, hRV_c0] at h
    linear_combination h
  have h9 : a i_last_fin ^ 2 * (d : ℤ) * r * S_2 =
      s_last * (a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2) := by
    have h := hmY₀.2.2.2.2
    rw [hY₀_c2, hRY₀_c1, hRY₀_c0] at h
    linear_combination h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **Cubic (`g = 3`) Explicit Norm Form Factorization and Root Evaluation Identities**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), let
`N_P(u_0, u_1, u_2) = u_1 ^ 2 * (P.coeff 1 * u_0 - P.coeff 0 * u_1) - 2 * u_0 * u_1 * U - u_1 * U * V + u_0 * V ^ 2 + u_2 * U ^ 2`
(where `U = P.coeff 2 * u_0 - P.coeff 0 * u_2` and `V = P.coeff 2 * u_1 + u_0 - P.coeff 1 * u_2`)
be the explicit cubic norm form, and let
`F_P(u_1, u_2) = (u_1 - P.coeff 2 * u_2) * (u_1 ^ 2 - P.coeff 2 * u_1 * u_2 + P.coeff 1 * u_2 ^ 2) + P.coeff 0 * u_2 ^ 3`.
Then unconditionally:
1. `a_2 * T_2 ^ 2 + a_1 * T_2 * S_2 + a_0 * S_2 ^ 2 = a_2 ^ 2 * N_P(a_0, a_1, a_2)`,
2. `T_2 ^ 3 + P.coeff 2 * T_2 ^ 2 * S_2 + P.coeff 1 * T_2 * S_2 ^ 2 + P.coeff 0 * S_2 ^ 3 =
     - F_P(a_1, a_2) * N_P(a_0, a_1, a_2)`,
3. `a_2 ^ 2 * (r * (T_2 - S_2 * N) - b_2 * N_P(a_0, a_1, a_2)) = 0`,
4. `a_2 ^ 2 * (r * (T_2 * u_1 + S_2 * u_0) - v_2 * N_P(a_0, a_1, a_2)) = 0`,
5. `a_2 ^ 2 * ((d : ℤ) * r * S_2 - s_last * N_P(a_0, a_1, a_2)) = 0`,
6. `(S_2 * N - T_2) * B.eval N = S_2 * b_2 * P.eval N` and
   `(S_2 * N - T_2) * Q_{AB}.eval N = S_2 * b_2 * A.eval N`,
7. `Q_{AB}.eval N = a_2 * b_2 * N + Q_{AB}.coeff 0`,
8. `a_2 ^ 2 * b_2 * (N_P(a_0, a_1, a_2) * B.eval N + r * S_2 * P.eval N) = 0` and
   `a_2 ^ 2 * b_2 * (N_P(a_0, a_1, a_2) * Q_{AB}.eval N + r * S_2 * A.eval N) = 0`,
9. `a_2 ^ 2 * b_2 * S_2 * (N_P(a_0, a_1, a_2) * S_2_dual - r ^ 2 * A.eval N) = 0`,
   `a_2 * b_2 ^ 2 * S_2_dual * (N_P(b_0, b_1, b_2) * S_2 - r ^ 2 * B.eval N) = 0`, and
   `a_2 ^ 2 * b_2 ^ 2 * S_2 * S_2_dual * (N_P(a_0, a_1, a_2) * N_P(b_0, b_1, b_2) + r ^ 3 * P.eval N) = 0`. -/
theorem cubic_norm_form_and_root_eval_identities {P : ℤ[X]} (hmonic : P.Monic)
    [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) (d : ℕ) (hd : 1 ≤ d) (N r : ℤ)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV Q_ΓB : ℤ[X])
    (hx : (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) ≠ 0)
    (hnorm_x : Algebra.norm ℤ (∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)) = (d : ℤ) * r)
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hQ_ΓB : (X - C N) * (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) *
        (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) = P * Q_ΓB)
    (hdb : ∀ i : Fin P.natDegree,
      let pb := AdjoinRoot.powerBasis' hmonic
      let x := ∑ k : Fin P.natDegree, a k • (AdjoinRoot.root P) ^ (k : ℕ)
      let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
      let i₁ : Fin pb.dim := ⟨1, by change 1 < P.natDegree; omega⟩
      let M := Algebra.leftMulMatrix pb.basis x
      (d : ℤ) * b i = M.adjugate i i₁ - M.adjugate i i₀ * N) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let x : AdjoinRoot P := ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ)
    let i₀ : Fin pb.dim := ⟨0, by change 0 < P.natDegree; omega⟩
    let i_last : Fin pb.dim := ⟨P.natDegree - 1, by change P.natDegree - 1 < P.natDegree; omega⟩
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i_last_fin : Fin P.natDegree := ⟨P.natDegree - 1, by omega⟩
    let j₀ : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j_last : Fin (P.natDegree - 1) := ⟨P.natDegree - 2, by omega⟩
    let M := Algebra.leftMulMatrix pb.basis x
    let s_last : ℤ := M.adjugate i_last i₀
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let S_2 : ℤ := a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i_last_fin +
      P.coeff 1 * a i_last_fin ^ 2 - a i_last_fin * a i0_fin
    let T_2 : ℤ := a i0_fin * (a i_last_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i_last_fin ^ 2
    let S_2_dual : ℤ := b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i_last_fin +
      P.coeff 1 * b i_last_fin ^ 2 - b i_last_fin * b i0_fin
    let F_P : ℤ → ℤ → ℤ := fun U V ↦
      (U - P.coeff 2 * V) * (U ^ 2 - P.coeff 2 * U * V + P.coeff 1 * V ^ 2) +
      P.coeff 0 * V ^ 3
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      let U := P.coeff 2 * u0 - P.coeff 0 * u2
      let V := P.coeff 2 * u1 + u0 - P.coeff 1 * u2
      u1 ^ 2 * (P.coeff 1 * u0 - P.coeff 0 * u1) - 2 * u0 * u1 * U - u1 * U * V +
        u0 * V ^ 2 + u2 * U ^ 2
    a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2 =
      a i_last_fin ^ 2 * N_P (a i0_fin) (a i1_fin) (a i_last_fin) ∧
    T_2 ^ 3 + P.coeff 2 * T_2 ^ 2 * S_2 + P.coeff 1 * T_2 * S_2 ^ 2 + P.coeff 0 * S_2 ^ 3 =
      - F_P (a i1_fin) (a i_last_fin) * N_P (a i0_fin) (a i1_fin) (a i_last_fin) ∧
    a i_last_fin ^ 2 * (r * (T_2 - S_2 * N) -
      b i_last_fin * N_P (a i0_fin) (a i1_fin) (a i_last_fin)) = 0 ∧
    a i_last_fin ^ 2 * (r * (T_2 * u j_last + S_2 * u j₀) -
      v i_last_fin * N_P (a i0_fin) (a i1_fin) (a i_last_fin)) = 0 ∧
    a i_last_fin ^ 2 * ((d : ℤ) * r * S_2 -
      s_last * N_P (a i0_fin) (a i1_fin) (a i_last_fin)) = 0 ∧
    (S_2 * N - T_2) * B.eval N = S_2 * b i_last_fin * P.eval N ∧
    (S_2 * N - T_2) * Q_AB.eval N = S_2 * b i_last_fin * A.eval N ∧
    Q_AB.eval N = a i_last_fin * b i_last_fin * N + Q_AB.coeff 0 ∧
    a i_last_fin ^ 2 * b i_last_fin *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * B.eval N + r * S_2 * P.eval N) = 0 ∧
    a i_last_fin ^ 2 * b i_last_fin *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * Q_AB.eval N + r * S_2 * A.eval N) = 0 ∧
    a i_last_fin ^ 2 * b i_last_fin * S_2 *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * S_2_dual - r ^ 2 * A.eval N) = 0 ∧
    a i_last_fin * b i_last_fin ^ 2 * S_2_dual *
      (N_P (b i0_fin) (b i1_fin) (b i_last_fin) * S_2 - r ^ 2 * B.eval N) = 0 ∧
    a i_last_fin ^ 2 * b i_last_fin ^ 2 * S_2 * S_2_dual *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * N_P (b i0_fin) (b i1_fin) (b i_last_fin) +
        r ^ 3 * P.eval N) = 0 := by
  intro pb x i₀ i_last i0_fin i1_fin i_last_fin j₀ j_last M s_last A B S_2 T_2 S_2_dual F_P N_P
  have h1 : a i_last_fin * T_2 ^ 2 + a i1_fin * T_2 * S_2 + a i0_fin * S_2 ^ 2 =
      a i_last_fin ^ 2 * N_P (a i0_fin) (a i1_fin) (a i_last_fin) := by
    dsimp [S_2, T_2, N_P]
    ring
  have h2 : T_2 ^ 3 + P.coeff 2 * T_2 ^ 2 * S_2 + P.coeff 1 * T_2 * S_2 ^ 2 + P.coeff 0 * S_2 ^ 3 =
      - F_P (a i1_fin) (a i_last_fin) * N_P (a i0_fin) (a i1_fin) (a i_last_fin) := by
    dsimp [S_2, T_2, F_P, N_P]
    ring
  have hqelim := cubic_horner_quotient_elimination_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hq1 := hqelim.1
  have hq7 := hqelim.2.2.2.2.2.2.1
  have hq8 := hqelim.2.2.2.2.2.2.2.1
  have hq9 := hqelim.2.2.2.2.2.2.2.2
  have h3 : a i_last_fin ^ 2 * (r * (T_2 - S_2 * N) -
      b i_last_fin * N_P (a i0_fin) (a i1_fin) (a i_last_fin)) = 0 := by
    linear_combination hq7 - b i_last_fin * h1
  have h4 : a i_last_fin ^ 2 * (r * (T_2 * u j_last + S_2 * u j₀) -
      v i_last_fin * N_P (a i0_fin) (a i1_fin) (a i_last_fin)) = 0 := by
    linear_combination hq8 - v i_last_fin * h1
  have h5 : a i_last_fin ^ 2 * ((d : ℤ) * r * S_2 -
      s_last * N_P (a i0_fin) (a i1_fin) (a i_last_fin)) = 0 := by
    linear_combination hq9 - s_last * h1
  have hhorner := cubic_horner_multiplier_elimination_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hB2 := hhorner.2.1
  have h6 : (S_2 * N - T_2) * B.eval N = S_2 * b i_last_fin * P.eval N := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hB2
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at hev
    linear_combination hev
  have h7 : (S_2 * N - T_2) * Q_AB.eval N = S_2 * b i_last_fin * A.eval N := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hq1
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at hev
    linear_combination hev
  have hcoeff_poly : ∀ (f : Fin P.natDegree → ℤ) (k : ℕ),
      (∑ i : Fin P.natDegree, C (f i) * X ^ (i : ℕ)).coeff k =
        if hk : k < P.natDegree then f ⟨k, hk⟩ else 0 := by
    intro f k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [hne]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    · refine Finset.sum_eq_zero (fun j _ ↦ ?_)
      have hne : k ≠ (j : ℕ) := by omega
      simp [hne]
  have hlast_eq : i_last_fin = ⟨2, by omega⟩ := by
    ext; change P.natDegree - 1 = 2; omega
  have hdeg_A : A.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [A]; rw [hcoeff_poly a m, dif_neg (by omega)]
  have hdeg_B : B.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm; dsimp [B]; rw [hcoeff_poly b m, dif_neg (by omega)]
  have hdeg_RB : (C r * (X - C N)).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_X]) (by rw [natDegree_C]; omega))
  have hmB_q := cubic_horner_quotient_elimination_master hmonic hdeg3 a B (C r * (X - C N)) Q_AB
    hdeg_B hdeg_RB hQ_AB
  have hB_c2 : B.coeff 2 = b i_last_fin := by
    dsimp [B]; rw [hcoeff_poly b 2, dif_pos (by omega), hlast_eq]
  have hA_c2 : A.coeff 2 = a i_last_fin := by
    dsimp [A]; rw [hcoeff_poly a 2, dif_pos (by omega), hlast_eq]
  have hQAB_c1 : Q_AB.coeff 1 = a i_last_fin * b i_last_fin := by
    have h := hmB_q.2.1; rwa [hB_c2] at h
  have hdeg_AB : (A * B).natDegree ≤ 2 + 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_A hdeg_B)
  have hdeg_PQAB : (P * Q_AB).natDegree ≤ 4 := by
    rw [← hQ_AB]
    exact (natDegree_sub_le _ _).trans (max_le hdeg_AB (by omega))
  have hdeg_QAB : Q_AB.natDegree ≤ 1 := by
    by_cases hQ0 : Q_AB = 0
    · rw [hQ0, natDegree_zero]; omega
    · have hmul := hmonic.natDegree_mul' hQ0
      rw [hmul, hdeg3] at hdeg_PQAB
      omega
  have hQAB_exp : Q_AB = C (Q_AB.coeff 1) * X + C (Q_AB.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · have hk1 : 0 + 1 = 1 := rfl
      rw [hk1, coeff_add, coeff_C_mul, coeff_X_one, mul_one,
        coeff_C_of_ne_zero one_ne_zero, add_zero]
    · have hk0 : Q_AB.coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hk0, coeff_add, coeff_C_mul, coeff_X_of_ne_one (by omega),
        coeff_C_of_ne_zero (by omega)]
      ring
  have h8 : Q_AB.eval N = a i_last_fin * b i_last_fin * N + Q_AB.coeff 0 := by
    conv_lhs => rw [hQAB_exp, hQAB_c1]
    simp only [eval_add, eval_mul, eval_C, eval_X]
  have h9 : a i_last_fin ^ 2 * b i_last_fin *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * B.eval N + r * S_2 * P.eval N) = 0 := by
    linear_combination - B.eval N * h3 - a i_last_fin ^ 2 * r * h6
  have h10 : a i_last_fin ^ 2 * b i_last_fin *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * Q_AB.eval N + r * S_2 * A.eval N) = 0 := by
    linear_combination - Q_AB.eval N * h3 - a i_last_fin ^ 2 * r * h7
  have hadj_prod := cubic_adjugate_horner_and_dual_product_identities hmonic hdeg3 d hd N r a b v u
    Q_AB Q_AV Q_ΓB hx hnorm_x hQ_AB hQ_AV hQ_ΓB hdb
  have hprod_a := hadj_prod.2.2.2.2.2.2.2.2.1
  rw [← h8] at hprod_a
  have h11 : a i_last_fin ^ 2 * b i_last_fin * S_2 *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * S_2_dual - r ^ 2 * A.eval N) = 0 := by
    linear_combination a i_last_fin * b i_last_fin * N_P (a i0_fin) (a i1_fin) (a i_last_fin) * hprod_a -
      r * h10
  have hQ_BA : B * A - C r * (X - C N) = P * Q_AB := by
    rw [mul_comm B A]; exact hQ_AB
  have hmA_q := cubic_horner_quotient_elimination_master hmonic hdeg3 b A (C r * (X - C N)) Q_AB
    hdeg_A hdeg_RB hQ_BA
  let T_2_dual : ℤ := b i0_fin * (b i_last_fin * P.coeff 2 - b i1_fin) -
    P.coeff 0 * b i_last_fin ^ 2
  have h1_dual : b i_last_fin * T_2_dual ^ 2 + b i1_fin * T_2_dual * S_2_dual + b i0_fin * S_2_dual ^ 2 =
      b i_last_fin ^ 2 * N_P (b i0_fin) (b i1_fin) (b i_last_fin) := by
    dsimp [S_2_dual, T_2_dual, N_P]
    ring
  have hRB_c0 : (C r * (X - C N)).coeff 0 = - (r * N) := by
    rw [coeff_C_mul, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg]
  have hRB_c1 : (C r * (X - C N)).coeff 1 = r := by
    rw [coeff_C_mul, coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, mul_one]
  have hq7_dual : b i_last_fin ^ 2 * r * (T_2_dual - S_2_dual * N) =
      a i_last_fin * (b i_last_fin * T_2_dual ^ 2 + b i1_fin * T_2_dual * S_2_dual + b i0_fin * S_2_dual ^ 2) := by
    have h := hmA_q.2.2.2.2
    rw [hA_c2, hRB_c1, hRB_c0] at h
    linear_combination h
  have h3_dual : b i_last_fin ^ 2 * (r * (T_2_dual - S_2_dual * N) -
      a i_last_fin * N_P (b i0_fin) (b i1_fin) (b i_last_fin)) = 0 := by
    linear_combination hq7_dual - a i_last_fin * h1_dual
  have h7_dual : (S_2_dual * N - T_2_dual) * Q_AB.eval N = S_2_dual * a i_last_fin * B.eval N := by
    have h := hmA_q.1
    rw [hA_c2] at h
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) h
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at hev
    linear_combination hev
  have h10_dual : b i_last_fin ^ 2 * a i_last_fin *
      (N_P (b i0_fin) (b i1_fin) (b i_last_fin) * Q_AB.eval N + r * S_2_dual * B.eval N) = 0 := by
    linear_combination - Q_AB.eval N * h3_dual - b i_last_fin ^ 2 * r * h7_dual
  have hprod_b := hadj_prod.2.2.2.2.2.2.2.2.2.1
  rw [← h8] at hprod_b
  have h12 : a i_last_fin * b i_last_fin ^ 2 * S_2_dual *
      (N_P (b i0_fin) (b i1_fin) (b i_last_fin) * S_2 - r ^ 2 * B.eval N) = 0 := by
    linear_combination a i_last_fin * b i_last_fin * N_P (b i0_fin) (b i1_fin) (b i_last_fin) * hprod_b -
      r * h10_dual
  have h13 : a i_last_fin ^ 2 * b i_last_fin ^ 2 * S_2 * S_2_dual *
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin) * N_P (b i0_fin) (b i1_fin) (b i_last_fin) +
        r ^ 3 * P.eval N) = 0 := by
    have h_alg : ∀ (a2 b2 s2 s2d Na Nb BN PN : ℤ),
        a2 ^ 2 * b2 * (Na * BN + r * s2 * PN) = 0 →
        a2 * b2 ^ 2 * s2d * (Nb * s2 - r ^ 2 * BN) = 0 →
        a2 ^ 2 * b2 ^ 2 * s2 * s2d * (Na * Nb + r ^ 3 * PN) = 0 := by
      intro a2 b2 s2 s2d Na Nb BN PN hA hB
      linear_combination a2 * Na * hB + b2 * s2d * r ^ 2 * hA
    exact h_alg (a i_last_fin) (b i_last_fin) S_2 S_2_dual
      (N_P (a i0_fin) (a i1_fin) (a i_last_fin)) (N_P (b i0_fin) (b i1_fin) (b i_last_fin))
      (B.eval N) (P.eval N) h9 h12
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **Explicit `3 × 3` Left-Multiplication Matrix, Adjugate Columns, and Norm Form (`g = 3`)**:
For a monic cubic polynomial `P = X^3 + c₂ X^2 + c₁ X + c₀` and any element
`x = a₀ + a₁ θ + a₂ θ^2 ∈ AdjoinRoot P`, the left-multiplication matrix
`M = Algebra.leftMulMatrix pb.basis x` with respect to the power basis `(1, θ, θ^2)` has
explicit columns `(a₀, a₁, a₂)`, `(c1_0, c1_1, c1_2)`, `(c2_0, c2_1, c2_2)`, its adjugate
has columns 0 and 1 equal to `(S_0, S_1, S_2)` and `(T_0, T_1, T_2)`, and its determinant
`M.det = Algebra.norm ℤ x` is identically equal to the ternary cubic norm form `N_P(a₀, a₁, a₂)`. -/
lemma cubic_leftMulMatrix_and_norm
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (a : Fin P.natDegree → ℤ) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i₀ : Fin pb.dim := ⟨0, by omega⟩
    let i₁ : Fin pb.dim := ⟨1, by omega⟩
    let i₂ : Fin pb.dim := ⟨2, by omega⟩
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let c1_0 : ℤ := - P.coeff 0 * a i2_fin
    let c1_1 : ℤ := a i0_fin - P.coeff 1 * a i2_fin
    let c1_2 : ℤ := a i1_fin - P.coeff 2 * a i2_fin
    let c2_0 : ℤ := - P.coeff 0 * c1_2
    let c2_1 : ℤ := c1_0 - P.coeff 1 * c1_2
    let c2_2 : ℤ := c1_1 - P.coeff 2 * c1_2
    let S_0 : ℤ := c1_1 * c2_2 - c1_2 * c2_1
    let S_1 : ℤ := a i2_fin * c2_1 - a i1_fin * c2_2
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_0 : ℤ := c1_2 * c2_0 - c1_0 * c2_2
    let T_1 : ℤ := a i0_fin * c2_2 - a i2_fin * c2_0
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let N_P : ℤ := a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * a i0_fin ^ 2 * a i2_fin +
      P.coeff 1 * a i0_fin * a i1_fin ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * a i0_fin * a i1_fin * a i2_fin +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * a i0_fin * a i2_fin ^ 2 -
      P.coeff 0 * a i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * a i1_fin ^ 2 * a i2_fin -
      P.coeff 0 * P.coeff 1 * a i1_fin * a i2_fin ^ 2 + P.coeff 0 ^ 2 * a i2_fin ^ 3
    M i₀ i₀ = a i0_fin ∧
    M i₁ i₀ = a i1_fin ∧
    M i₂ i₀ = a i2_fin ∧
    M i₀ i₁ = c1_0 ∧
    M i₁ i₁ = c1_1 ∧
    M i₂ i₁ = c1_2 ∧
    M i₀ i₂ = c2_0 ∧
    M i₁ i₂ = c2_1 ∧
    M i₂ i₂ = c2_2 ∧
    M.adjugate i₀ i₀ = S_0 ∧
    M.adjugate i₁ i₀ = S_1 ∧
    M.adjugate i₂ i₀ = S_2 ∧
    M.adjugate i₀ i₁ = T_0 ∧
    M.adjugate i₁ i₁ = T_1 ∧
    M.adjugate i₂ i₁ = T_2 ∧
    M.det = N_P ∧
    Algebra.norm ℤ x = N_P := by
  intro pb hdim x M i₀ i₁ i₂ i0_fin i1_fin i2_fin c1_0 c1_1 c1_2 c2_0 c2_1 c2_2 S_0 S_1 S_2 T_0 T_1 T_2 N_P
  have hdim3 : pb.dim = 3 := hdim.trans hdeg3
  let e : Fin 3 ≃ Fin pb.dim := finCongr hdim3.symm
  have he0 : e 0 = i₀ := by ext; rfl
  have he1 : e 1 = i₁ := by ext; rfl
  have he2 : e 2 = i₂ := by ext; rfl
  have h10 : i₁ ≠ i₀ := by intro h; have h' : (1 : ℕ) = 0 := congr_arg Fin.val h; omega
  have h20 : i₂ ≠ i₀ := by intro h; have h' : (2 : ℕ) = 0 := congr_arg Fin.val h; omega
  have h21 : i₂ ≠ i₁ := by intro h; have h' : (2 : ℕ) = 1 := congr_arg Fin.val h; omega
  have hsum3_pb : ∀ f : Fin pb.dim → AdjoinRoot P,
      ∑ i : Fin pb.dim, f i = f i₀ + f i₁ + f i₂ := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hrepr_sum : ∀ (c : Fin pb.dim → ℤ) (r : Fin pb.dim),
      pb.basis.repr (∑ i : Fin pb.dim, c i • pb.basis i) r = c r := by
    intro c r
    change pb.basis.equivFun (∑ i : Fin pb.dim, c i • pb.basis i) r = c r
    rw [← Module.Basis.equivFun_symm_apply pb.basis c]
    exact congr_fun (LinearEquiv.apply_symm_apply pb.basis.equivFun c) r
  have hMk : ∀ r k : Fin pb.dim, M r k = pb.basis.repr (x * pb.basis k) r := by
    intro r k
    dsimp [M]
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  let θ : AdjoinRoot P := AdjoinRoot.root P
  have hgen : pb.gen = θ := AdjoinRoot.powerBasis'_gen hmonic
  have hb0 : pb.basis i₀ = 1 := by rw [PowerBasis.basis_eq_pow, pow_zero]
  have hb1 : pb.basis i₁ = θ := by rw [PowerBasis.basis_eq_pow, hgen, pow_one]
  have hb2 : pb.basis i₂ = θ ^ 2 := by rw [PowerBasis.basis_eq_pow, hgen]
  have hM0 : ∀ i : Fin pb.dim, M i i₀ = a (i.cast hdim) := by
    intro i
    rw [hMk, hb0, mul_one]
    exact hrepr_sum (fun j ↦ a (j.cast hdim)) i
  have hM00 : M i₀ i₀ = a i0_fin := hM0 i₀
  have hM10 : M i₁ i₀ = a i1_fin := hM0 i₁
  have hM20 : M i₂ i₀ = a i2_fin := hM0 i₂
  have hθ3 : θ ^ 3 = (- P.coeff 0) • pb.basis i₀ + (- P.coeff 1) • pb.basis i₁ +
      (- P.coeff 2) • pb.basis i₂ := by
    have hP_exp : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
      ext k
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      rcases lt_or_ge k 3 with hk | hk
      · interval_cases k <;> simp
      · rcases eq_or_lt_of_le hk with rfl | hk'
        · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
          simp [hlead]
        · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
    have hroot' : AdjoinRoot.mk P
        (X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0)) = 0 := by
      rw [← hP_exp]
      exact AdjoinRoot.mk_self
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hroot'
    rw [hb0, hb1, hb2]
    simp only [Algebra.smul_def, map_neg, AdjoinRoot.algebraMap_eq]
    linear_combination hroot'
  have hmul_θ : ∀ (u0 u1 u2 : ℤ),
      (u0 • pb.basis i₀ + u1 • pb.basis i₁ + u2 • pb.basis i₂) * θ =
      (- P.coeff 0 * u2) • pb.basis i₀ +
      (u0 - P.coeff 1 * u2) • pb.basis i₁ +
      (u1 - P.coeff 2 * u2) • pb.basis i₂ := by
    intro u0 u1 u2
    rw [hb0, hb1, hb2]
    have h1 : (u0 • (1 : AdjoinRoot P) + u1 • θ + u2 • θ ^ 2) * θ =
        u0 • θ + u1 • θ ^ 2 + u2 • θ ^ 3 := by
      simp only [zsmul_eq_mul]
      ring
    rw [h1, hθ3, hb0, hb1, hb2]
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_neg]
    ring
  have hx_exp : x = a i0_fin • pb.basis i₀ + a i1_fin • pb.basis i₁ + a i2_fin • pb.basis i₂ := by
    dsimp [x]
    rw [hsum3_pb]
    rfl
  have hxθ : x * pb.basis i₁ =
      c1_0 • pb.basis i₀ + c1_1 • pb.basis i₁ + c1_2 • pb.basis i₂ := by
    conv_lhs => rw [hb1, hx_exp]
    exact hmul_θ (a i0_fin) (a i1_fin) (a i2_fin)
  have hxθ2 : x * pb.basis i₂ =
      c2_0 • pb.basis i₀ + c2_1 • pb.basis i₁ + c2_2 • pb.basis i₂ := by
    have hb2_eq : pb.basis i₂ = pb.basis i₁ * θ := by rw [hb1, hb2, sq]
    conv_lhs => rw [hb2_eq, ← mul_assoc, hxθ]
    exact hmul_θ c1_0 c1_1 c1_2
  let c1 : Fin pb.dim → ℤ := fun i ↦
    if i = i₀ then c1_0 else if i = i₁ then c1_1 else c1_2
  have hc1_0 : c1 i₀ = c1_0 := if_pos rfl
  have hc1_1 : c1 i₁ = c1_1 := by
    change (if i₁ = i₀ then _ else if i₁ = i₁ then _ else _) = _
    rw [if_neg h10, if_pos rfl]
  have hc1_2 : c1 i₂ = c1_2 := by
    change (if i₂ = i₀ then _ else if i₂ = i₁ then _ else _) = _
    rw [if_neg h20, if_neg h21]
  have hxθ_eq : x * pb.basis i₁ = ∑ i : Fin pb.dim, c1 i • pb.basis i := by
    rw [hsum3_pb, hc1_0, hc1_1, hc1_2, hxθ]
  have hM1 : ∀ i : Fin pb.dim, M i i₁ = c1 i := by
    intro i; rw [hMk, hxθ_eq]; exact hrepr_sum c1 i
  have hM01 : M i₀ i₁ = c1_0 := (hM1 i₀).trans hc1_0
  have hM11 : M i₁ i₁ = c1_1 := (hM1 i₁).trans hc1_1
  have hM21 : M i₂ i₁ = c1_2 := (hM1 i₂).trans hc1_2
  let c2 : Fin pb.dim → ℤ := fun i ↦
    if i = i₀ then c2_0 else if i = i₁ then c2_1 else c2_2
  have hc2_0 : c2 i₀ = c2_0 := if_pos rfl
  have hc2_1 : c2 i₁ = c2_1 := by
    change (if i₁ = i₀ then _ else if i₁ = i₁ then _ else _) = _
    rw [if_neg h10, if_pos rfl]
  have hc2_2 : c2 i₂ = c2_2 := by
    change (if i₂ = i₀ then _ else if i₂ = i₁ then _ else _) = _
    rw [if_neg h20, if_neg h21]
  have hxθ2_eq : x * pb.basis i₂ = ∑ i : Fin pb.dim, c2 i • pb.basis i := by
    rw [hsum3_pb, hc2_0, hc2_1, hc2_2, hxθ2]
  have hM2 : ∀ i : Fin pb.dim, M i i₂ = c2 i := by
    intro i; rw [hMk, hxθ2_eq]; exact hrepr_sum c2 i
  have hM02 : M i₀ i₂ = c2_0 := (hM2 i₀).trans hc2_0
  have hM12 : M i₁ i₂ = c2_1 := (hM2 i₁).trans hc2_1
  have hM22 : M i₂ i₂ = c2_2 := (hM2 i₂).trans hc2_2
  have hadj_sub : M.adjugate.submatrix e e = (M.submatrix e e).adjugate :=
    (Matrix.adjugate_submatrix_equiv_self e M).symm
  have hadj00 : M.adjugate i₀ i₀ = S_0 := by
    have h1 := congr_fun (congr_fun hadj_sub 0) 0
    simp only [Matrix.submatrix_apply, he0] at h1
    rw [h1, Matrix.adjugate_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.submatrix_apply, he1, he2, hM11, hM21, hM12, hM22]
    dsimp [S_0]
    ring
  have hadj10 : M.adjugate i₁ i₀ = S_1 := by
    have h1 := congr_fun (congr_fun hadj_sub 1) 0
    simp only [Matrix.submatrix_apply, he1, he0] at h1
    rw [h1, Matrix.adjugate_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.submatrix_apply, he0, he1, he2, hM10, hM20, hM12, hM22]
    dsimp [S_1]
    ring
  have hadj20 : M.adjugate i₂ i₀ = S_2 := by
    have h1 := congr_fun (congr_fun hadj_sub 2) 0
    simp only [Matrix.submatrix_apply, he2, he0] at h1
    rw [h1, Matrix.adjugate_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.submatrix_apply,
      he0, he1, he2, hM00, hM10, hM20, hM01, hM11, hM21]
    dsimp [S_2, c1_0, c1_1, c1_2]
    ring
  have hadj01 : M.adjugate i₀ i₁ = T_0 := by
    have h1 := congr_fun (congr_fun hadj_sub 0) 1
    simp only [Matrix.submatrix_apply, he0, he1] at h1
    rw [h1, Matrix.adjugate_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.submatrix_apply, he0, he1, he2, hM01, hM21, hM02, hM22]
    dsimp [T_0]
    ring
  have hadj11 : M.adjugate i₁ i₁ = T_1 := by
    have h1 := congr_fun (congr_fun hadj_sub 1) 1
    simp only [Matrix.submatrix_apply, he1] at h1
    rw [h1, Matrix.adjugate_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.submatrix_apply, he0, he2, hM00, hM20, hM02, hM22]
    dsimp [T_1]
    ring
  have hadj21 : M.adjugate i₂ i₁ = T_2 := by
    have h1 := congr_fun (congr_fun hadj_sub 2) 1
    simp only [Matrix.submatrix_apply, he2, he1] at h1
    rw [h1, Matrix.adjugate_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.submatrix_apply,
      he0, he1, he2, hM00, hM10, hM20, hM01, hM11, hM21]
    dsimp [T_2, c1_0, c1_1, c1_2]
    ring
  have hdet : M.det = N_P := by
    rw [← Matrix.det_submatrix_equiv_self e M, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, he0, he1, he2,
      hM00, hM10, hM20, hM01, hM11, hM21, hM02, hM12, hM22]
    dsimp [N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]
    ring
  have hnorm : Algebra.norm ℤ x = N_P := by
    rw [Algebra.norm_eq_matrix_det pb.basis, hdet]
  exact ⟨hM00, hM10, hM20, hM01, hM11, hM21, hM02, hM12, hM22,
    hadj00, hadj10, hadj20, hadj01, hadj11, hadj21, hdet, hnorm⟩

/-- **Unconditional Unscaled Cubic Adjugate, Jacobi Cross-Product, and Norm Identities (`g = 3`)**:
Combining `cubic_leftMulMatrix_and_norm` with `b_i * d = t_i - s_i * N` and `Algebra.norm ℤ x = d * r`
eliminates all `S_2` and `a_2` prefactors from the cubic norm and adjugate identities, yielding
the exact unscaled norm equation `d * r = N_P(a₀, a₁, a₂)`, the Jacobi `2 × 2` minor identities
for `(S_0, S_1, S_2) × (T_0, T_1, T_2)`, the 3D cross-product identities `(S_0, S_1, S_2) × b`,
and the unscaled quadratic cofactor equations for `(d, N, b₁, b₂)`. -/
lemma cubic_unscaled_adjugate_and_norm_identities
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N : ℤ) (r : ℤ)
    (a b : Fin P.natDegree → ℤ) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let c1_0 : ℤ := - P.coeff 0 * a i2_fin
    let c1_1 : ℤ := a i0_fin - P.coeff 1 * a i2_fin
    let c1_2 : ℤ := a i1_fin - P.coeff 2 * a i2_fin
    let c2_0 : ℤ := - P.coeff 0 * c1_2
    let c2_1 : ℤ := c1_0 - P.coeff 1 * c1_2
    let c2_2 : ℤ := c1_1 - P.coeff 2 * c1_2
    let S_0 : ℤ := c1_1 * c2_2 - c1_2 * c2_1
    let S_1 : ℤ := a i2_fin * c2_1 - a i1_fin * c2_2
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_0 : ℤ := c1_2 * c2_0 - c1_0 * c2_2
    let T_1 : ℤ := a i0_fin * c2_2 - a i2_fin * c2_0
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let F_P : ℤ := a i1_fin ^ 3 - 2 * P.coeff 2 * a i1_fin ^ 2 * a i2_fin +
      (P.coeff 2 ^ 2 + P.coeff 1) * a i1_fin * a i2_fin ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 3
    let N_P : ℤ := a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * a i0_fin ^ 2 * a i2_fin +
      P.coeff 1 * a i0_fin * a i1_fin ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * a i0_fin * a i1_fin * a i2_fin +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * a i0_fin * a i2_fin ^ 2 -
      P.coeff 0 * a i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * a i1_fin ^ 2 * a i2_fin -
      P.coeff 0 * P.coeff 1 * a i1_fin * a i2_fin ^ 2 + P.coeff 0 ^ 2 * a i2_fin ^ 3
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    (d : ℤ) * r = N_P ∧
    T_2 = S_1 - P.coeff 2 * S_2 ∧
    T_1 = S_0 - P.coeff 1 * S_2 ∧
    T_0 = - P.coeff 0 * S_2 ∧
    a i2_fin * S_1 - a i1_fin * S_2 = - F_P ∧
    S_1 * T_2 - S_2 * T_1 = a i2_fin * N_P ∧
    S_0 * T_2 - S_2 * T_0 = - c1_2 * N_P ∧
    S_0 * T_1 - S_1 * T_0 = c2_2 * N_P ∧
    (d : ℤ) * b i2_fin = T_2 - S_2 * N ∧
    (d : ℤ) * b i2_fin = S_1 - (N + P.coeff 2) * S_2 ∧
    (d : ℤ) * b i1_fin = T_1 - S_1 * N ∧
    (d : ℤ) * b i0_fin = T_0 - S_0 * N ∧
    (a i2_fin * N - a i1_fin + P.coeff 2 * a i2_fin) * S_2 + a i2_fin * (d : ℤ) * b i2_fin = - F_P ∧
    S_1 * b i2_fin - S_2 * b i1_fin = r * a i2_fin ∧
    S_0 * b i2_fin - S_2 * b i0_fin = - r * c1_2 ∧
    S_0 * b i1_fin - S_1 * b i0_fin = r * c2_2 ∧
    S_2 * (b i1_fin - (N + P.coeff 2) * b i2_fin) + r * a i2_fin = (d : ℤ) * b i2_fin ^ 2 := by
  intro pb hdim x M i0_fin i1_fin i2_fin c1_0 c1_1 c1_2 c2_0 c2_1 c2_2 S_0 S_1 S_2 T_0 T_1 T_2 F_P N_P hnorm_x hdb
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let i₁ : Fin pb.dim := ⟨1, by omega⟩
  let i₂ : Fin pb.dim := ⟨2, by omega⟩
  have hM := cubic_leftMulMatrix_and_norm hmonic hdeg3 a
  have hadj00 : M.adjugate i₀ i₀ = S_0 := hM.2.2.2.2.2.2.2.2.2.1
  have hadj10 : M.adjugate i₁ i₀ = S_1 := hM.2.2.2.2.2.2.2.2.2.2.1
  have hadj20 : M.adjugate i₂ i₀ = S_2 := hM.2.2.2.2.2.2.2.2.2.2.2.1
  have hadj01 : M.adjugate i₀ i₁ = T_0 := hM.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadj11 : M.adjugate i₁ i₁ = T_1 := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadj21 : M.adjugate i₂ i₁ = T_2 := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnorm_NP : Algebra.norm ℤ x = N_P := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1 : (d : ℤ) * r = N_P := hnorm_x.symm.trans hnorm_NP
  have h2 : T_2 = S_1 - P.coeff 2 * S_2 := by
    dsimp [T_2, S_1, S_2, c2_1, c2_2, c1_0, c1_1, c1_2]; ring
  have h3 : T_1 = S_0 - P.coeff 1 * S_2 := by
    dsimp [T_1, S_0, S_2, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]; ring
  have h4 : T_0 = - P.coeff 0 * S_2 := by
    dsimp [T_0, S_2, c2_0, c2_2, c1_0, c1_1, c1_2]; ring
  have h5 : a i2_fin * S_1 - a i1_fin * S_2 = - F_P := by
    dsimp [S_1, S_2, F_P, c2_1, c2_2, c1_0, c1_1, c1_2]; ring
  have h6 : S_1 * T_2 - S_2 * T_1 = a i2_fin * N_P := by
    dsimp [S_1, S_2, T_1, T_2, N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]; ring
  have h6_1 : S_0 * T_2 - S_2 * T_0 = - c1_2 * N_P := by
    dsimp [S_0, S_2, T_0, T_2, N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]; ring
  have h6_2 : S_0 * T_1 - S_1 * T_0 = c2_2 * N_P := by
    dsimp [S_0, S_1, T_0, T_1, N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]; ring
  have h7 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := by
    have hdb2 := hdb i₂
    change b i2_fin * (d : ℤ) = M.adjugate i₂ i₁ - M.adjugate i₂ i₀ * N at hdb2
    rw [hadj21, hadj20] at hdb2
    linear_combination hdb2
  have h8 : (d : ℤ) * b i2_fin = S_1 - (N + P.coeff 2) * S_2 := by
    linear_combination h7 + h2
  have h9 : (d : ℤ) * b i1_fin = T_1 - S_1 * N := by
    have hdb1 := hdb i₁
    change b i1_fin * (d : ℤ) = M.adjugate i₁ i₁ - M.adjugate i₁ i₀ * N at hdb1
    rw [hadj11, hadj10] at hdb1
    linear_combination hdb1
  have h9_0 : (d : ℤ) * b i0_fin = T_0 - S_0 * N := by
    have hdb0 := hdb i₀
    change b i0_fin * (d : ℤ) = M.adjugate i₀ i₁ - M.adjugate i₀ i₀ * N at hdb0
    rw [hadj01, hadj00] at hdb0
    linear_combination hdb0
  have h10 : (a i2_fin * N - a i1_fin + P.coeff 2 * a i2_fin) * S_2 + a i2_fin * (d : ℤ) * b i2_fin = - F_P := by
    linear_combination a i2_fin * h8 + h5
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h11 : S_1 * b i2_fin - S_2 * b i1_fin = r * a i2_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_1 * h7 - S_2 * h9 + h6 - a i2_fin * h1
  have h11_1 : S_0 * b i2_fin - S_2 * b i0_fin = - r * c1_2 := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_0 * h7 - S_2 * h9_0 + h6_1 + c1_2 * h1
  have h11_2 : S_0 * b i1_fin - S_1 * b i0_fin = r * c2_2 := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_0 * h9 - S_1 * h9_0 + h6_2 - c2_2 * h1
  have h12 : S_2 * (b i1_fin - (N + P.coeff 2) * b i2_fin) + r * a i2_fin = (d : ℤ) * b i2_fin ^ 2 := by
    linear_combination - b i2_fin * h8 - h11
  exact ⟨h1, h2, h3, h4, h5, h6, h6_1, h6_2, h7, h8, h9, h9_0, h10, h11, h11_1, h11_2, h12⟩

/-- **Unconditional Unscaled Primal-Dual Norm, Evaluation, and Quotient Identities (`g = 3`)**:
For any monic cubic polynomial `P` and any root factorization `A * B - C r * (X - C N) = P * Q_AB`
constructed from `b_i * d = t_i - s_i * N` with `Algebra.norm ℤ x = d * r`, all primal-dual
evaluation, norm, and quadratic form identities hold unconditionally without any `a_2`, `b_2`,
`S_2`, or `S_2_dual` prefactors:
1. `(d : ℤ) * B.eval N = - S_2 * P.eval N` and `N_P(a) * B.eval N = - r * S_2 * P.eval N`.
2. `(d : ℤ) * S_2_dual = r * A.eval N` and `N_P(a) * S_2_dual = r ^ 2 * A.eval N`.
3. `(d : ℤ) * (T_2_dual - S_2_dual * N) = - r * a_2 * P.eval N`.
4. `(d : ℤ) * N_P(b) = - r ^ 2 * P.eval N`, `N_P(a) * N_P(b) = - r ^ 3 * P.eval N`, and
   `N_P(b) * S_2 = r ^ 2 * B.eval N`.
5. `Q_AB.coeff 0 = a_2 * b_1 + a_1 * b_2 - P.coeff 2 * a_2 * b_2` and
   `Q_AB.eval N = a_2 * b_1 + a_1 * b_2 + a_2 * b_2 * (N - P.coeff 2)`.
6. `(d : ℤ) * Q_AB.eval N = - S_2 * A.eval N`, `N_P(a) * Q_AB.eval N = - r * S_2 * A.eval N`, and
   `S_2 * S_2_dual = - r * Q_AB.eval N = - r * (a_2 * b_1 + a_1 * b_2 + a_2 * b_2 * (N - P.coeff 2))`. -/
lemma cubic_unscaled_dual_and_eval_identities
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N : ℤ) (r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    (d : ℤ) * B.eval N = - S_2 * P.eval N ∧
    N_P (a i0_fin) (a i1_fin) (a i2_fin) * B.eval N = - r * S_2 * P.eval N ∧
    (d : ℤ) * S_2_dual = r * A.eval N ∧
    N_P (a i0_fin) (a i1_fin) (a i2_fin) * S_2_dual = r ^ 2 * A.eval N ∧
    (d : ℤ) * (T_2_dual - S_2_dual * N) = - r * a i2_fin * P.eval N ∧
    (d : ℤ) * N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * P.eval N ∧
    N_P (a i0_fin) (a i1_fin) (a i2_fin) * N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 3 * P.eval N ∧
    N_P (b i0_fin) (b i1_fin) (b i2_fin) * S_2 = r ^ 2 * B.eval N ∧
    Q_AB.coeff 0 = a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin ∧
    Q_AB.eval N = a i2_fin * b i1_fin + a i1_fin * b i2_fin + a i2_fin * b i2_fin * (N - P.coeff 2) ∧
    (d : ℤ) * Q_AB.eval N = - S_2 * A.eval N ∧
    N_P (a i0_fin) (a i1_fin) (a i2_fin) * Q_AB.eval N = - r * S_2 * A.eval N ∧
    S_2 * S_2_dual = - r * Q_AB.eval N ∧
    S_2 * S_2_dual = - r * (a i2_fin * b i1_fin + a i1_fin * b i2_fin + a i2_fin * b i2_fin * (N - P.coeff 2)) := by
  intro pb hdim x M i0_fin i1_fin i2_fin A B S_2 S_2_dual T_2_dual N_P hnorm_x hdb
  have h9 : Q_AB.coeff 0 = a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin := by
    have hsublead := (poly_quotient_subleading_coeff_and_horner_lead hmonic (by omega) N r a b Q_AB hQ_AB).1
    have hsub3 : P.natDegree - 3 = 0 := by omega
    have hsub1 : P.natDegree - 1 = 2 := by omega
    have hlast_eq : (⟨P.natDegree - 1, by omega⟩ : Fin P.natDegree) = i2_fin := by
      ext; change P.natDegree - 1 = 2; omega
    have hpenult_eq : (⟨P.natDegree - 2, by omega⟩ : Fin P.natDegree) = i1_fin := by
      ext; change P.natDegree - 2 = 1; omega
    change Q_AB.coeff (P.natDegree - 3) =
      a ⟨P.natDegree - 1, _⟩ * b ⟨P.natDegree - 2, _⟩ + a ⟨P.natDegree - 2, _⟩ * b ⟨P.natDegree - 1, _⟩ -
        P.coeff (P.natDegree - 1) * a ⟨P.natDegree - 1, _⟩ * b ⟨P.natDegree - 1, _⟩ at hsublead
    rw [hsub3, hlast_eq, hpenult_eq, hsub1] at hsublead
    exact hsublead
  let e : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he0 : e 0 = i0_fin := by ext; rfl
  have he1 : e 1 = i1_fin := by ext; rfl
  have he2 : e 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ[X],
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hA_exp : A = C (a i0_fin) + C (a i1_fin) * X + C (a i2_fin) * X ^ 2 := by
    dsimp [A]; rw [hsum3]
    change C (a i0_fin) * X ^ 0 + C (a i1_fin) * X ^ 1 + C (a i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hB_exp : B = C (b i0_fin) + C (b i1_fin) * X + C (b i2_fin) * X ^ 2 := by
    dsimp [B]; rw [hsum3]
    change C (b i0_fin) * X ^ 0 + C (b i1_fin) * X ^ 1 + C (b i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hP_exp : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp
    · rcases eq_or_lt_of_le hk with rfl | hk'
      · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
        simp [hlead]
      · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  have hdeg_A : A.natDegree ≤ 2 := by
    rw [hA_exp, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hdeg_B : B.natDegree ≤ 2 := by
    rw [hB_exp, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hdeg_R : (C r * (X - C N)).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_C_mul, coeff_sub, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega)]
    ring
  have hQAB_c1 : Q_AB.coeff 1 = a i2_fin * b i2_fin := by
    have h := (cubic_horner_quotient_elimination_master hmonic hdeg3 a B (C r * (X - C N)) Q_AB
      hdeg_B hdeg_R hQ_AB).2.1
    have hB_c2 : B.coeff 2 = b i2_fin := by
      rw [hB_exp]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hlast_eq : (⟨P.natDegree - 1, by omega⟩ : Fin P.natDegree) = i2_fin := by
      ext; change P.natDegree - 1 = 2; omega
    change Q_AB.coeff 1 = a ⟨P.natDegree - 1, _⟩ * B.coeff 2 at h
    rw [hlast_eq, hB_c2] at h; exact h
  have hdeg_AB : (A * B).natDegree ≤ 2 + 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_A hdeg_B)
  have hdeg_PQAB : (P * Q_AB).natDegree ≤ 4 := by
    rw [← hQ_AB]
    exact (natDegree_sub_le _ _).trans (max_le hdeg_AB (by omega))
  have hQAB_deg : Q_AB.natDegree ≤ 1 := by
    by_cases hQ0 : Q_AB = 0
    · rw [hQ0, natDegree_zero]; omega
    · have hmul := hmonic.natDegree_mul' hQ0
      rw [hmul, hdeg3] at hdeg_PQAB
      omega
  have hQAB_exp : Q_AB = C (Q_AB.coeff 1) * X + C (Q_AB.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · have hk1 : 0 + 1 = 1 := rfl
      rw [hk1, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, add_zero]
    · have hk0 : Q_AB.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hk0, coeff_add, coeff_C_mul, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega)]
      ring
  have h10 : Q_AB.eval N = a i2_fin * b i1_fin + a i1_fin * b i2_fin + a i2_fin * b i2_fin * (N - P.coeff 2) := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hQAB_exp
    simp only [eval_add, eval_mul, eval_C, eval_X] at hev
    rw [hQAB_c1, h9] at hev
    linear_combination hev
  have hA_eval : A.eval N = a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hA_exp
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
    exact hev
  have hB_eval : B.eval N = b i0_fin + b i1_fin * N + b i2_fin * N ^ 2 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hB_exp
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
    exact hev
  have hP_eval : P.eval N = N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hP_exp
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    exact hev
  let c1_0 : ℤ := - P.coeff 0 * a i2_fin
  let c1_1 : ℤ := a i0_fin - P.coeff 1 * a i2_fin
  let c1_2 : ℤ := a i1_fin - P.coeff 2 * a i2_fin
  let c2_0 : ℤ := - P.coeff 0 * c1_2
  let c2_1 : ℤ := c1_0 - P.coeff 1 * c1_2
  let c2_2 : ℤ := c1_1 - P.coeff 2 * c1_2
  let S_0 : ℤ := c1_1 * c2_2 - c1_2 * c2_1
  let S_1 : ℤ := a i2_fin * c2_1 - a i1_fin * c2_2
  let T_0 : ℤ := c1_2 * c2_0 - c1_0 * c2_2
  let T_1 : ℤ := a i0_fin * c2_2 - a i2_fin * c2_0
  let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) - P.coeff 0 * a i2_fin ^ 2
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hT2 : T_2 = S_1 - P.coeff 2 * S_2 := hun.2.1
  have hT1 : T_1 = S_0 - P.coeff 1 * S_2 := hun.2.2.1
  have hT0 : T_0 = - P.coeff 0 * S_2 := hun.2.2.2.1
  have hdb2 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := hun.2.2.2.2.2.2.2.2.1
  have hdb1 : (d : ℤ) * b i1_fin = T_1 - S_1 * N := hun.2.2.2.2.2.2.2.2.2.2.1
  have hdb0 : (d : ℤ) * b i0_fin = T_0 - S_0 * N := hun.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h1 : (d : ℤ) * B.eval N = - S_2 * P.eval N := by
    rw [hB_eval, hP_eval]
    linear_combination hdb0 + N * hdb1 + N ^ 2 * hdb2 + hT0 + N * hT1 + N ^ 2 * hT2
  have h2 : N_P (a i0_fin) (a i1_fin) (a i2_fin) * B.eval N = - r * S_2 * P.eval N := by
    linear_combination - B.eval N * hdr + r * h1
  have h3_aux : (T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
      (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N)) =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]
    ring
  have h3 : (d : ℤ) * S_2_dual = r * A.eval N := by
    apply mul_left_cancel₀ hd_ne
    rw [hA_eval]
    have hS2d : (d : ℤ) * ((d : ℤ) * S_2_dual) =
        ((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
        ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin)) := by
      dsimp [S_2_dual]; ring
    rw [hS2d, hdb0, hdb1, hdb2, h3_aux, ← hdr]
    ring
  have h4 : N_P (a i0_fin) (a i1_fin) (a i2_fin) * S_2_dual = r ^ 2 * A.eval N := by
    linear_combination - S_2_dual * hdr + r * h3
  have h5_aux : (T_0 - S_0 * N) * ((T_2 - S_2 * N) * P.coeff 2 - (T_1 - S_1 * N)) -
      P.coeff 0 * (T_2 - S_2 * N) ^ 2 -
      ((T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
        (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N))) * N =
      - N_P (a i0_fin) (a i1_fin) (a i2_fin) * a i2_fin *
        (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]
    ring
  have h5 : (d : ℤ) * (T_2_dual - S_2_dual * N) = - r * a i2_fin * P.eval N := by
    apply mul_left_cancel₀ hd_ne
    rw [hP_eval]
    have hT2d : (d : ℤ) * ((d : ℤ) * (T_2_dual - S_2_dual * N)) =
        ((d : ℤ) * b i0_fin) * (((d : ℤ) * b i2_fin) * P.coeff 2 - ((d : ℤ) * b i1_fin)) -
        P.coeff 0 * ((d : ℤ) * b i2_fin) ^ 2 -
        (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
          ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin))) * N := by
      dsimp [T_2_dual, S_2_dual]; ring
    rw [hT2d, hdb0, hdb1, hdb2, h5_aux, ← hdr]
    ring
  have h6_aux : N_P (T_0 - S_0 * N) (T_1 - S_1 * N) (T_2 - S_2 * N) =
      - (N_P (a i0_fin) (a i1_fin) (a i2_fin)) ^ 2 *
        (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]
    ring
  have h6 : (d : ℤ) * N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * P.eval N := by
    have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    apply mul_left_cancel₀ hd2_ne
    rw [hP_eval]
    have hNP_scale : (d : ℤ) ^ 2 * ((d : ℤ) * N_P (b i0_fin) (b i1_fin) (b i2_fin)) =
        N_P ((d : ℤ) * b i0_fin) ((d : ℤ) * b i1_fin) ((d : ℤ) * b i2_fin) := by
      dsimp [N_P]; ring
    rw [hNP_scale, hdb0, hdb1, hdb2, h6_aux, ← hdr]
    ring
  have h7 : N_P (a i0_fin) (a i1_fin) (a i2_fin) * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      - r ^ 3 * P.eval N := by
    linear_combination - N_P (b i0_fin) (b i1_fin) (b i2_fin) * hdr + r * h6
  have h8 : N_P (b i0_fin) (b i1_fin) (b i2_fin) * S_2 = r ^ 2 * B.eval N := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_2 * h6 - r ^ 2 * h1
  have h11_aux : a i2_fin * (T_1 - S_1 * N) +
      (a i1_fin + a i2_fin * (N - P.coeff 2)) * (T_2 - S_2 * N) =
      - S_2 * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) := by
    dsimp [S_0, S_1, S_2, T_1, T_2, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]
    ring
  have h11 : (d : ℤ) * Q_AB.eval N = - S_2 * A.eval N := by
    rw [h10, hA_eval]
    linear_combination a i2_fin * hdb1 + (a i1_fin + a i2_fin * (N - P.coeff 2)) * hdb2 + h11_aux
  have h12 : N_P (a i0_fin) (a i1_fin) (a i2_fin) * Q_AB.eval N = - r * S_2 * A.eval N := by
    linear_combination - Q_AB.eval N * hdr + r * h11
  have h13 : S_2 * S_2_dual = - r * Q_AB.eval N := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_2 * h3 + r * h11
  have h14 : S_2 * S_2_dual = - r * (a i2_fin * b i1_fin + a i1_fin * b i2_fin + a i2_fin * b i2_fin * (N - P.coeff 2)) := by
    rw [h13, h10]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **Unconditional Complementary-Divisor Symmetry and Plücker Cross-Syzygies (`g = 3`)**:
When `P.eval N = d * d'` with `d ≠ 0`, the complementary divisor `d'` satisfies the exact
dual symmetry system with `(b, S_2_dual, T_2_dual, -r * d')` dual to `(a, S_2, T_2, d)`:
1. `B.eval N = - S_2 * d'` and `N_P(b₀, b₁, b₂) = - r ^ 2 * d'`.
2. `T_2_dual - S_2_dual * N = - r * d' * a₂`.
3. `(b₂ * N - b₁ + P.coeff 2 * b₂) * S_2_dual - r * d' * a₂ * b₂ = - F_P(b₁, b₂)`.
4. `(T_2_dual + P.coeff 2 * S_2_dual) * a₂ - S_2_dual * a₁ = r * b₂`,
   `S_2_dual * (a₁ - (N + P.coeff 2) * a₂) + r * b₂ = - r * d' * a₂ ^ 2`, and
   `(b₂ * a₁ - b₁ * a₂) * S_2_dual + F_P(b₁, b₂) * a₂ = - r * b₂ ^ 2`.
5. The degree-drop evaluation difference `b₂ * A.eval N - a₂ * B.eval N` is linear in `N`:
   `b₂ * A.eval N - a₂ * B.eval N = (a₁ * b₂ - a₂ * b₁) * N + (a₀ * b₂ - a₂ * b₀)`.
6. Eliminating `N` between `T_2 - S_2 * N = d * b₂` and `T_2_dual - S_2_dual * N = - r * d' * a₂`
   yields the Plücker determinant identity:
   `S_2_dual * T_2 - S_2 * T_2_dual = d * b₂ * S_2_dual + r * d' * a₂ * S_2`
   `= r * ((a₁ * b₂ - a₂ * b₁) * N + (a₀ * b₂ - a₂ * b₀))`,
   and eliminating `N` against `S_2 * S_2_dual = - r * Q_AB.eval N` yields the `d, d', N`-free
   Plücker syzygy:
   `a₂ * b₂ * (S_2_dual * T_2 - S_2 * T_2_dual - r * (a₀ * b₂ - a₂ * b₀)) =`
   `(a₂ * b₁ - a₁ * b₂) * (S_2 * S_2_dual + r * (a₂ * b₁ + a₁ * b₂ - P.coeff 2 * a₂ * b₂))`. -/
lemma cubic_complementary_divisor_and_plucker_syzygies
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (d' N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hP_eval_dd' : P.eval N = (d : ℤ) * d')
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    B.eval N = - S_2 * d' ∧
    N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * d' ∧
    T_2_dual - S_2_dual * N = - r * d' * a i2_fin ∧
    (b i2_fin * N - b i1_fin + P.coeff 2 * b i2_fin) * S_2_dual -
      r * d' * a i2_fin * b i2_fin = - F_P (b i1_fin) (b i2_fin) ∧
    (T_2_dual + P.coeff 2 * S_2_dual) * a i2_fin - S_2_dual * a i1_fin = r * b i2_fin ∧
    S_2_dual * (a i1_fin - (N + P.coeff 2) * a i2_fin) + r * b i2_fin =
      - r * d' * a i2_fin ^ 2 ∧
    (b i2_fin * a i1_fin - b i1_fin * a i2_fin) * S_2_dual + F_P (b i1_fin) (b i2_fin) * a i2_fin =
      - r * b i2_fin ^ 2 ∧
    b i2_fin * A.eval N - a i2_fin * B.eval N =
      (a i1_fin * b i2_fin - a i2_fin * b i1_fin) * N +
        (a i0_fin * b i2_fin - a i2_fin * b i0_fin) ∧
    S_2_dual * T_2 - S_2 * T_2_dual =
      (d : ℤ) * b i2_fin * S_2_dual + r * d' * a i2_fin * S_2 ∧
    S_2_dual * T_2 - S_2 * T_2_dual =
      r * ((a i1_fin * b i2_fin - a i2_fin * b i1_fin) * N +
        (a i0_fin * b i2_fin - a i2_fin * b i0_fin)) ∧
    a i2_fin * b i2_fin * (S_2_dual * T_2 - S_2 * T_2_dual - r * (a i0_fin * b i2_fin - a i2_fin * b i0_fin)) =
      (a i2_fin * b i1_fin - a i1_fin * b i2_fin) *
        (S_2 * S_2_dual + r * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin)) := by
  intro pb hdim x M i0_fin i1_fin i2_fin A B S_2 T_2 S_2_dual T_2_dual F_P N_P hnorm_x hdb
  let c1_0 : ℤ := - P.coeff 0 * a i2_fin
  let c1_1 : ℤ := a i0_fin - P.coeff 1 * a i2_fin
  let c1_2 : ℤ := a i1_fin - P.coeff 2 * a i2_fin
  let c2_0 : ℤ := - P.coeff 0 * c1_2
  let c2_1 : ℤ := c1_0 - P.coeff 1 * c1_2
  let c2_2 : ℤ := c1_1 - P.coeff 2 * c1_2
  let S_0 : ℤ := c1_1 * c2_2 - c1_2 * c2_1
  let S_1 : ℤ := a i2_fin * c2_1 - a i1_fin * c2_2
  let T_0 : ℤ := c1_2 * c2_0 - c1_0 * c2_2
  let T_1 : ℤ := a i0_fin * c2_2 - a i2_fin * c2_0
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hdb2 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := hun.2.2.2.2.2.2.2.2.1
  have hdb1 : (d : ℤ) * b i1_fin = T_1 - S_1 * N := hun.2.2.2.2.2.2.2.2.2.2.1
  have hdb0 : (d : ℤ) * b i0_fin = T_0 - S_0 * N := hun.2.2.2.2.2.2.2.2.2.2.2.1
  have hdual := cubic_unscaled_dual_and_eval_identities hmonic hdeg3 d hd N r a b Q_AB hQ_AB hnorm_x hdb
  have hdB : (d : ℤ) * B.eval N = - S_2 * P.eval N := hdual.1
  have hdS2d : (d : ℤ) * S_2_dual = r * A.eval N := hdual.2.2.1
  have hdT2d : (d : ℤ) * (T_2_dual - S_2_dual * N) = - r * a i2_fin * P.eval N := hdual.2.2.2.2.1
  have hdNb : (d : ℤ) * N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * P.eval N := hdual.2.2.2.2.2.1
  have hS2_prod : S_2 * S_2_dual =
      - r * (a i2_fin * b i1_fin + a i1_fin * b i2_fin + a i2_fin * b i2_fin * (N - P.coeff 2)) :=
    hdual.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h1 : B.eval N = - S_2 * d' := by
    apply mul_left_cancel₀ hd_ne
    rw [hdB, hP_eval_dd']
    ring
  have h2 : N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * d' := by
    apply mul_left_cancel₀ hd_ne
    rw [hdNb, hP_eval_dd']
    ring
  have h3 : T_2_dual - S_2_dual * N = - r * d' * a i2_fin := by
    apply mul_left_cancel₀ hd_ne
    rw [hdT2d, hP_eval_dd']
    ring
  have h4_id : b i2_fin * (T_2_dual + P.coeff 2 * S_2_dual) - b i1_fin * S_2_dual =
      - F_P (b i1_fin) (b i2_fin) := by
    dsimp [T_2_dual, S_2_dual, F_P]; ring
  have h4 : (b i2_fin * N - b i1_fin + P.coeff 2 * b i2_fin) * S_2_dual -
      r * d' * a i2_fin * b i2_fin = - F_P (b i1_fin) (b i2_fin) := by
    linear_combination - b i2_fin * h3 + h4_id
  have h5_aux : ((T_0 - S_0 * N) * ((T_2 - S_2 * N) * P.coeff 2 - (T_1 - S_1 * N)) -
      P.coeff 0 * (T_2 - S_2 * N) ^ 2 +
      P.coeff 2 * ((T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
        (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N)))) * a i2_fin -
      ((T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
        (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N))) * a i1_fin =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * (T_2 - S_2 * N) := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, c2_0, c2_1, c2_2, c1_0, c1_1, c1_2]
    ring
  have h5_cross : (T_2_dual + P.coeff 2 * S_2_dual) * a i2_fin - S_2_dual * a i1_fin = r * b i2_fin := by
    have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    apply mul_left_cancel₀ hd2_ne
    have hscale : (d : ℤ) ^ 2 * ((T_2_dual + P.coeff 2 * S_2_dual) * a i2_fin - S_2_dual * a i1_fin) =
        (((d : ℤ) * b i0_fin) * (((d : ℤ) * b i2_fin) * P.coeff 2 - ((d : ℤ) * b i1_fin)) -
          P.coeff 0 * ((d : ℤ) * b i2_fin) ^ 2 +
          P.coeff 2 * (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
            ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin)))) * a i2_fin -
        (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
          ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin))) * a i1_fin := by
      dsimp [T_2_dual, S_2_dual]; ring
    rw [hscale, hdb0, hdb1, hdb2, h5_aux, ← hdr, ← hdb2]
    ring
  have h5 : S_2_dual * (a i1_fin - (N + P.coeff 2) * a i2_fin) + r * b i2_fin =
      - r * d' * a i2_fin ^ 2 := by
    linear_combination a i2_fin * h3 - h5_cross
  have h5_div : (b i2_fin * a i1_fin - b i1_fin * a i2_fin) * S_2_dual +
      F_P (b i1_fin) (b i2_fin) * a i2_fin = - r * b i2_fin ^ 2 := by
    linear_combination a i2_fin * h4_id - b i2_fin * h5_cross
  let e : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he0 : e 0 = i0_fin := by ext; rfl
  have he1 : e 1 = i1_fin := by ext; rfl
  have he2 : e 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ[X],
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hA_exp : A = C (a i0_fin) + C (a i1_fin) * X + C (a i2_fin) * X ^ 2 := by
    dsimp [A]; rw [hsum3]
    change C (a i0_fin) * X ^ 0 + C (a i1_fin) * X ^ 1 + C (a i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hB_exp : B = C (b i0_fin) + C (b i1_fin) * X + C (b i2_fin) * X ^ 2 := by
    dsimp [B]; rw [hsum3]
    change C (b i0_fin) * X ^ 0 + C (b i1_fin) * X ^ 1 + C (b i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hA_eval : A.eval N = a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hA_exp
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
    exact hev
  have hB_eval : B.eval N = b i0_fin + b i1_fin * N + b i2_fin * N ^ 2 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hB_exp
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
    exact hev
  have h6 : b i2_fin * A.eval N - a i2_fin * B.eval N =
      (a i1_fin * b i2_fin - a i2_fin * b i1_fin) * N +
        (a i0_fin * b i2_fin - a i2_fin * b i0_fin) := by
    rw [hA_eval, hB_eval]; ring
  have h7 : S_2_dual * T_2 - S_2 * T_2_dual =
      (d : ℤ) * b i2_fin * S_2_dual + r * d' * a i2_fin * S_2 := by
    linear_combination - S_2_dual * hdb2 - S_2 * h3
  have h8 : S_2_dual * T_2 - S_2 * T_2_dual =
      r * ((a i1_fin * b i2_fin - a i2_fin * b i1_fin) * N +
        (a i0_fin * b i2_fin - a i2_fin * b i0_fin)) := by
    linear_combination h7 + b i2_fin * hdS2d + r * a i2_fin * h1 + r * h6
  have h9 : a i2_fin * b i2_fin * (S_2_dual * T_2 - S_2 * T_2_dual - r * (a i0_fin * b i2_fin - a i2_fin * b i0_fin)) =
      (a i2_fin * b i1_fin - a i1_fin * b i2_fin) *
        (S_2 * S_2_dual + r * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin)) := by
    linear_combination a i2_fin * b i2_fin * h8 - (a i2_fin * b i1_fin - a i1_fin * b i2_fin) * hS2_prod
  exact ⟨h1, h2, h3, h4, h5_cross, h5, h5_div, h6, h7, h8, h9⟩

/-- **Unconditional `2 × 2` Cramer Matrix, Polar Cubic Norm Factorization, and `(N, d)` Elimination (`g = 3`)**:
For any solution `(a, b, r, N, d)` of the cubic reduction with `d ≠ 0`, let `Δ = a₂ b₁ - a₁ b₂`.
Without assuming `a₂ ≠ 0`, `b₂ ≠ 0`, `Δ ≠ 0`, or factoring `P.eval N`, all degree-0 coordinates
`(a₀, b₀)`, quadratic cofactors `(S₁, S₂, S₁_dual, S₂_dual)`, root `N`, and norms `(d * r, N_P(b))`
are unconditionally governed by `(a₁, a₂, b₁, b₂, r)` via the binary cubic form `F_P`, its first
polar `DF_P(u₁, u₂; v₁, v₂) = v₁ ∂₁ F_P(u₁, u₂) + v₂ ∂₂ F_P(u₁, u₂)`, and the symmetric quartic
form `G_P(a₁, a₂, b₁, b₂)`:
1. `S_2_dual * T_2 - S_2 * T_2_dual = S_2_dual * S_1 - S_2 * S_1_dual = r * (- Δ * N + (a₀ * b₂ - a₂ * b₀))`.
2. `a₀ * b₀ + r * N = P.coeff 0 * (a₂ * b₁ + a₁ * b₂ - P.coeff 2 * a₂ * b₂)` and
   `a₀ * b₁ + a₁ * b₀ - r = P.coeff 1 * (a₂ * b₁ + a₁ * b₂ - P.coeff 2 * a₂ * b₂) + P.coeff 0 * a₂ * b₂`.
3. `Δ * a₀ = b₁ * (a₁ ^ 2 - P.coeff 2 * a₁ * a₂ + P.coeff 1 * a₂ ^ 2) - b₂ * (P.coeff 2 * a₁ ^ 2 - P.coeff 2 ^ 2 * a₁ * a₂ + (P.coeff 1 * P.coeff 2 - P.coeff 0) * a₂ ^ 2) + r * a₂`
   and `Δ * b₀ = - a₁ * (b₁ ^ 2 - P.coeff 2 * b₁ * b₂ + P.coeff 1 * b₂ ^ 2) + a₂ * (P.coeff 2 * b₁ ^ 2 - P.coeff 2 ^ 2 * b₁ * b₂ + (P.coeff 1 * P.coeff 2 - P.coeff 0) * b₂ ^ 2) - r * b₂`.
4. `Δ * (a₀ * b₂ - a₂ * b₀) = G_P(a₁, a₂, b₁, b₂) + P.coeff 2 * Δ ^ 2 + 2 * r * a₂ * b₂`.
5. `Δ * S_1 = - F_P(a₁, a₂) * b₁ - r * a₁ * a₂`, `Δ * S_2 = - F_P(a₁, a₂) * b₂ - r * a₂ ^ 2`,
   `Δ * S_1_dual = F_P(b₁, b₂) * a₁ + r * b₁ * b₂`, `Δ * S_2_dual = F_P(b₁, b₂) * a₂ + r * b₂ ^ 2`.
6. `r * Δ ^ 2 * (N - P.coeff 2) = F_P(a₁, a₂) * F_P(b₁, b₂) + r * G_P(a₁, a₂, b₁, b₂) + r ^ 2 * a₂ * b₂`
   and `Δ * (S_2 * T_2_dual - T_2 * S_2_dual) = F_P(a₁, a₂) * F_P(b₁, b₂) - r ^ 2 * a₂ * b₂`.
7. `Δ ^ 3 * (d : ℤ) * r = F_P(a₁, a₂) ^ 2 * F_P(b₁, b₂) + r * a₂ * F_P(a₁, a₂) * DF_P(b₁, b₂, a₁, a₂) + r ^ 2 * a₂ ^ 2 * DF_P(a₁, a₂, b₁, b₂) + r ^ 3 * a₂ ^ 3`
   and `F_P(F_P(a₁, a₂) * b₁ + r * a₁ * a₂, F_P(a₁, a₂) * b₂ + r * a₂ ^ 2) = F_P(a₁, a₂) * (Δ ^ 3 * (d : ℤ) * r)`.
8. `Δ ^ 3 * N_P(b₀, b₁, b₂) = - (F_P(b₁, b₂) ^ 2 * F_P(a₁, a₂) + r * b₂ * F_P(b₁, b₂) * DF_P(a₁, a₂, b₁, b₂) + r ^ 2 * b₂ ^ 2 * DF_P(b₁, b₂, a₁, a₂) + r ^ 3 * b₂ ^ 3)`.
9. `Δ * (d : ℤ) * b₂ = r * a₂ * ((N + P.coeff 2) * a₂ - a₁) + F_P(a₁, a₂) * ((N + P.coeff 2) * b₂ - b₁)`
   and `- Δ * (T_2_dual - S_2_dual * N) = F_P(b₁, b₂) * ((N + P.coeff 2) * a₂ - a₁) + r * b₂ * ((N + P.coeff 2) * b₂ - b₁)`. -/
lemma cubic_two_by_two_cramer_and_norm_elimination
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let Δ : ℤ := a i2_fin * b i1_fin - a i1_fin * b i2_fin
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let S_1_dual : ℤ := T_2_dual + P.coeff 2 * S_2_dual
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let DF_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      v1 * (3 * u1 ^ 2 - 4 * P.coeff 2 * u1 * u2 + (P.coeff 2 ^ 2 + P.coeff 1) * u2 ^ 2) +
      v2 * (- 2 * P.coeff 2 * u1 ^ 2 + 2 * (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 -
        3 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2)
    let G_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      u1 * v1 * (u2 * v1 + u1 * v2) -
      2 * P.coeff 2 * (u1 ^ 2 * v2 ^ 2 + u2 ^ 2 * v1 ^ 2) +
      (P.coeff 2 ^ 2 + P.coeff 1) * u2 * v2 * (u2 * v1 + u1 * v2) -
      2 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2 * v2 ^ 2
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    S_2_dual * T_2 - S_2 * T_2_dual =
      r * (- Δ * N + (a i0_fin * b i2_fin - a i2_fin * b i0_fin)) ∧
    a i0_fin * b i0_fin + r * N =
      P.coeff 0 * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin) ∧
    a i0_fin * b i1_fin + a i1_fin * b i0_fin - r =
      P.coeff 1 * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin) +
        P.coeff 0 * a i2_fin * b i2_fin ∧
    Δ * a i0_fin =
      b i1_fin * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) -
        b i2_fin * (P.coeff 2 * a i1_fin ^ 2 - P.coeff 2 ^ 2 * a i1_fin * a i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2) + r * a i2_fin ∧
    Δ * b i0_fin =
      - a i1_fin * (b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i2_fin + P.coeff 1 * b i2_fin ^ 2) +
        a i2_fin * (P.coeff 2 * b i1_fin ^ 2 - P.coeff 2 ^ 2 * b i1_fin * b i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * b i2_fin ^ 2) - r * b i2_fin ∧
    Δ * (a i0_fin * b i2_fin - a i2_fin * b i0_fin) =
      G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) + P.coeff 2 * Δ ^ 2 +
        2 * r * a i2_fin * b i2_fin ∧
    Δ * S_1 = - F_P (a i1_fin) (a i2_fin) * b i1_fin - r * a i1_fin * a i2_fin ∧
    Δ * S_2 = - F_P (a i1_fin) (a i2_fin) * b i2_fin - r * a i2_fin ^ 2 ∧
    Δ * S_1_dual = F_P (b i1_fin) (b i2_fin) * a i1_fin + r * b i1_fin * b i2_fin ∧
    Δ * S_2_dual = F_P (b i1_fin) (b i2_fin) * a i2_fin + r * b i2_fin ^ 2 ∧
    r * Δ ^ 2 * (N - P.coeff 2) =
      F_P (a i1_fin) (a i2_fin) * F_P (b i1_fin) (b i2_fin) +
        r * G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) +
        r ^ 2 * a i2_fin * b i2_fin ∧
    Δ * (S_2 * T_2_dual - T_2 * S_2_dual) =
      F_P (a i1_fin) (a i2_fin) * F_P (b i1_fin) (b i2_fin) - r ^ 2 * a i2_fin * b i2_fin ∧
    Δ ^ 3 * (d : ℤ) * r =
      F_P (a i1_fin) (a i2_fin) ^ 2 * F_P (b i1_fin) (b i2_fin) +
        r * a i2_fin * F_P (a i1_fin) (a i2_fin) * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 2 * a i2_fin ^ 2 * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) +
        r ^ 3 * a i2_fin ^ 3 ∧
    F_P (F_P (a i1_fin) (a i2_fin) * b i1_fin + r * a i1_fin * a i2_fin)
        (F_P (a i1_fin) (a i2_fin) * b i2_fin + r * a i2_fin ^ 2) =
      F_P (a i1_fin) (a i2_fin) * (Δ ^ 3 * (d : ℤ) * r) ∧
    Δ ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      - (F_P (b i1_fin) (b i2_fin) ^ 2 * F_P (a i1_fin) (a i2_fin) +
        r * b i2_fin * F_P (b i1_fin) (b i2_fin) * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) +
        r ^ 2 * b i2_fin ^ 2 * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 3 * b i2_fin ^ 3) ∧
    Δ * (d : ℤ) * b i2_fin =
      r * a i2_fin * ((N + P.coeff 2) * a i2_fin - a i1_fin) +
        F_P (a i1_fin) (a i2_fin) * ((N + P.coeff 2) * b i2_fin - b i1_fin) ∧
    - Δ * (T_2_dual - S_2_dual * N) =
      F_P (b i1_fin) (b i2_fin) * ((N + P.coeff 2) * a i2_fin - a i1_fin) +
        r * b i2_fin * ((N + P.coeff 2) * b i2_fin - b i1_fin) := by
  intro pb hdim x M i0_fin i1_fin i2_fin Δ S_2 T_2 S_1 S_2_dual T_2_dual S_1_dual F_P DF_P G_P N_P hnorm_x hdb
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hT2_S1 : T_2 = (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      P.coeff 2 * S_2 := hun.2.1
  have haS1 : a i2_fin * S_1 - a i1_fin * S_2 = - F_P (a i1_fin) (a i2_fin) := by
    dsimp [S_1, T_2, S_2, F_P]; ring
  have hbS1d : b i2_fin * S_1_dual - b i1_fin * S_2_dual = - F_P (b i1_fin) (b i2_fin) := by
    dsimp [S_1_dual, T_2_dual, S_2_dual, F_P]; ring
  have hdb2 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := hun.2.2.2.2.2.2.2.2.1
  have hdb1 : (d : ℤ) * b i1_fin =
      (a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N :=
    hun.2.2.2.2.2.2.2.2.2.2.1
  have hdb0 : (d : ℤ) * b i0_fin =
      ((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) * N :=
    hun.2.2.2.2.2.2.2.2.2.2.2.1
  have hcross_a : S_1 * b i2_fin - S_2 * b i1_fin = r * a i2_fin := by
    have hcr := hun.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linear_combination hcr + b i2_fin * hT2_S1
  let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
  let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
  have hdual := cubic_unscaled_dual_and_eval_identities hmonic hdeg3 d hd N r a b Q_AB hQ_AB hnorm_x hdb
  have hdB : (d : ℤ) * B.eval N = - S_2 * P.eval N := hdual.1
  have hdS2d : (d : ℤ) * S_2_dual = r * A.eval N := hdual.2.2.1
  have hdT2d : (d : ℤ) * (T_2_dual - S_2_dual * N) = - r * a i2_fin * P.eval N := hdual.2.2.2.2.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let e : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he0 : e 0 = i0_fin := by ext; rfl
  have he1 : e 1 = i1_fin := by ext; rfl
  have he2 : e 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ[X],
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hA_exp : A = C (a i0_fin) + C (a i1_fin) * X + C (a i2_fin) * X ^ 2 := by
    dsimp [A]; rw [hsum3]
    change C (a i0_fin) * X ^ 0 + C (a i1_fin) * X ^ 1 + C (a i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hB_exp : B = C (b i0_fin) + C (b i1_fin) * X + C (b i2_fin) * X ^ 2 := by
    dsimp [B]; rw [hsum3]
    change C (b i0_fin) * X ^ 0 + C (b i1_fin) * X ^ 1 + C (b i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hP_exp : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 + X ^ 3 := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp
    · rcases eq_or_lt_of_le hk with rfl | hk'
      · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
        simp [hlead]
      · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  have hdeg_A : A.natDegree ≤ 2 := by
    rw [hA_exp, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hdeg_B : B.natDegree ≤ 2 := by
    rw [hB_exp, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hdeg_R : (C r * (X - C N)).natDegree ≤ 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_C_mul, coeff_sub, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega)]
    ring
  have hQAB_c0 : Q_AB.coeff 0 = a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin :=
    hdual.2.2.2.2.2.2.2.2.1
  have hQAB_c1 : Q_AB.coeff 1 = a i2_fin * b i2_fin := by
    have h := (cubic_horner_quotient_elimination_master hmonic hdeg3 a B (C r * (X - C N)) Q_AB
      hdeg_B hdeg_R hQ_AB).2.1
    have hB_c2 : B.coeff 2 = b i2_fin := by
      rw [hB_exp]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hlast_eq : (⟨P.natDegree - 1, by omega⟩ : Fin P.natDegree) = i2_fin := by
      ext; change P.natDegree - 1 = 2; omega
    change Q_AB.coeff 1 = a ⟨P.natDegree - 1, _⟩ * B.coeff 2 at h
    rw [hlast_eq, hB_c2] at h; exact h
  have hdeg_AB : (A * B).natDegree ≤ 2 + 2 :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdeg_A hdeg_B)
  have hdeg_PQAB : (P * Q_AB).natDegree ≤ 4 := by
    rw [← hQ_AB]
    exact (natDegree_sub_le _ _).trans (max_le hdeg_AB (by omega))
  have hQAB_deg : Q_AB.natDegree ≤ 1 := by
    by_cases hQ0 : Q_AB = 0
    · rw [hQ0, natDegree_zero]; omega
    · have hmul := hmonic.natDegree_mul' hQ0
      rw [hmul, hdeg3] at hdeg_PQAB
      omega
  have hQ_AB_exp : Q_AB = C (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin) +
      C (a i2_fin * b i2_fin) * X := by
    rw [← hQAB_c0, ← hQAB_c1]
    ext k
    rcases k with _ | _ | k
    · simp
    · have hk1 : 0 + 1 = 1 := rfl
      rw [hk1, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_of_ne_zero one_ne_zero, zero_add]
    · have hk0 : Q_AB.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hk0, coeff_add, coeff_C_mul, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega)]
      ring
  have hA_eval : A.eval N = a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hA_exp
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
    exact hev
  have hB_eval : B.eval N = b i0_fin + b i1_fin * N + b i2_fin * N ^ 2 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hB_exp
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
    exact hev
  have heval_diff : b i2_fin * A.eval N - a i2_fin * B.eval N =
      - Δ * N + (a i0_fin * b i2_fin - a i2_fin * b i0_fin) := by
    rw [hA_eval, hB_eval]; dsimp [Δ]; ring
  have h1 : S_2_dual * T_2 - S_2 * T_2_dual =
      r * (- Δ * N + (a i0_fin * b i2_fin - a i2_fin * b i0_fin)) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - (d : ℤ) * S_2_dual * hdb2 - S_2 * hdT2d +
      (d : ℤ) * b i2_fin * hdS2d + r * a i2_fin * hdB + (d : ℤ) * r * heval_diff
  have hQ_AB' : A * B - C r * (X - C N) = P * Q_AB := hQ_AB
  rw [hA_exp, hB_exp, hP_exp, hQ_AB_exp] at hQ_AB'
  have h2 : a i0_fin * b i0_fin + r * N =
      P.coeff 0 * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin) := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hQ_AB'
    simp only [coeff_sub, coeff_add, coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Prod.mk_zero_zero, coeff_C, coeff_X_pow, coeff_X] at hc0
    norm_num at hc0
    linarith
  have h3 : a i0_fin * b i1_fin + a i1_fin * b i0_fin - r =
      P.coeff 1 * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin) +
        P.coeff 0 * a i2_fin * b i2_fin := by
    have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hQ_AB'
    have hant1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
    simp only [coeff_sub, coeff_add, coeff_mul, hant1, Finset.sum_insert,
      Finset.mem_singleton, Prod.mk.injEq, one_ne_zero, and_false, not_false_eq_true,
      Finset.sum_singleton, coeff_C, coeff_X_pow, coeff_X] at hc1
    norm_num at hc1
    linarith
  have hcross_b_aux :
      ((((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
          (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
        ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
          (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) * N) *
        ((T_2 - S_2 * N) * P.coeff 2 -
          ((a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))) -
          (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N)) -
        P.coeff 0 * (T_2 - S_2 * N) ^ 2 +
        P.coeff 2 * ((((a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))) -
          (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N) *
          (((a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))) -
          (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N) -
            P.coeff 2 * (T_2 - S_2 * N)) -
          (T_2 - S_2 * N) * ((((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
              (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
            ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
              (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) * N) -
            P.coeff 1 * (T_2 - S_2 * N))))) * a i2_fin -
      ((((a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
          a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))) -
        (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
          a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N) *
        (((a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
          a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))) -
        (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
          a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N) -
          P.coeff 2 * (T_2 - S_2 * N)) -
        (T_2 - S_2 * N) * ((((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
          ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
            (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) * N) -
          P.coeff 1 * (T_2 - S_2 * N)))) * a i1_fin =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * (T_2 - S_2 * N) := by
    dsimp [T_2, S_2, N_P]; ring
  have hcross_b : S_1_dual * a i2_fin - S_2_dual * a i1_fin = r * b i2_fin := by
    have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    apply mul_left_cancel₀ hd2_ne
    have hscale : (d : ℤ) ^ 2 * (S_1_dual * a i2_fin - S_2_dual * a i1_fin) =
        (((d : ℤ) * b i0_fin) * (((d : ℤ) * b i2_fin) * P.coeff 2 - ((d : ℤ) * b i1_fin)) -
          P.coeff 0 * ((d : ℤ) * b i2_fin) ^ 2 +
          P.coeff 2 * (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
            ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin)))) * a i2_fin -
        (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
          ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin))) * a i1_fin := by
      dsimp [S_1_dual, T_2_dual, S_2_dual]; ring
    rw [hscale, hdb0, hdb1, hdb2, hcross_b_aux, ← hdr, ← hdb2]
    ring
  have h4_id : S_1 * b i2_fin - S_2 * b i1_fin =
      Δ * a i0_fin -
        b i1_fin * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) +
        b i2_fin * (P.coeff 2 * a i1_fin ^ 2 - P.coeff 2 ^ 2 * a i1_fin * a i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2) := by
    dsimp [S_1, T_2, S_2, Δ]; ring
  have h4 : Δ * a i0_fin =
      b i1_fin * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) -
        b i2_fin * (P.coeff 2 * a i1_fin ^ 2 - P.coeff 2 ^ 2 * a i1_fin * a i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2) + r * a i2_fin := by
    linear_combination hcross_a - h4_id
  have h5_id : S_1_dual * a i2_fin - S_2_dual * a i1_fin =
      - Δ * b i0_fin -
        a i1_fin * (b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i2_fin + P.coeff 1 * b i2_fin ^ 2) +
        a i2_fin * (P.coeff 2 * b i1_fin ^ 2 - P.coeff 2 ^ 2 * b i1_fin * b i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * b i2_fin ^ 2) := by
    dsimp [S_1_dual, T_2_dual, S_2_dual, Δ]; ring
  have h5 : Δ * b i0_fin =
      - a i1_fin * (b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i2_fin + P.coeff 1 * b i2_fin ^ 2) +
        a i2_fin * (P.coeff 2 * b i1_fin ^ 2 - P.coeff 2 ^ 2 * b i1_fin * b i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * b i2_fin ^ 2) - r * b i2_fin := by
    linear_combination h5_id - hcross_b
  have h6 : Δ * (a i0_fin * b i2_fin - a i2_fin * b i0_fin) =
      G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) + P.coeff 2 * Δ ^ 2 +
        2 * r * a i2_fin * b i2_fin := by
    have h6_lhs : Δ * (a i0_fin * b i2_fin - a i2_fin * b i0_fin) =
        b i2_fin * (Δ * a i0_fin) - a i2_fin * (Δ * b i0_fin) := by ring
    rw [h6_lhs, h4, h5]
    dsimp [G_P, Δ]; ring
  have h7 : Δ * S_1 = - F_P (a i1_fin) (a i2_fin) * b i1_fin - r * a i1_fin * a i2_fin := by
    have h7_id : Δ * S_1 = b i1_fin * (a i2_fin * S_1 - a i1_fin * S_2) -
        a i1_fin * (S_1 * b i2_fin - S_2 * b i1_fin) := by dsimp [Δ]; ring
    rw [h7_id, haS1, hcross_a]; ring
  have h8 : Δ * S_2 = - F_P (a i1_fin) (a i2_fin) * b i2_fin - r * a i2_fin ^ 2 := by
    have h8_id : Δ * S_2 = b i2_fin * (a i2_fin * S_1 - a i1_fin * S_2) -
        a i2_fin * (S_1 * b i2_fin - S_2 * b i1_fin) := by dsimp [Δ]; ring
    rw [h8_id, haS1, hcross_a]; ring
  have h9 : Δ * S_1_dual = F_P (b i1_fin) (b i2_fin) * a i1_fin + r * b i1_fin * b i2_fin := by
    have h9_id : Δ * S_1_dual = - a i1_fin * (b i2_fin * S_1_dual - b i1_fin * S_2_dual) +
        b i1_fin * (S_1_dual * a i2_fin - S_2_dual * a i1_fin) := by dsimp [Δ]; ring
    rw [h9_id, hbS1d, hcross_b]; ring
  have h10 : Δ * S_2_dual = F_P (b i1_fin) (b i2_fin) * a i2_fin + r * b i2_fin ^ 2 := by
    have h10_id : Δ * S_2_dual = - a i2_fin * (b i2_fin * S_1_dual - b i1_fin * S_2_dual) +
        b i2_fin * (S_1_dual * a i2_fin - S_2_dual * a i1_fin) := by dsimp [Δ]; ring
    rw [h10_id, hbS1d, hcross_b]; ring
  have h11 : r * Δ ^ 2 * (N - P.coeff 2) =
      F_P (a i1_fin) (a i2_fin) * F_P (b i1_fin) (b i2_fin) +
        r * G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) +
        r ^ 2 * a i2_fin * b i2_fin := by
    have h11_lhs : r * Δ ^ 2 * (N - P.coeff 2) =
        Δ ^ 2 * (a i0_fin * b i0_fin + r * N) - (Δ * a i0_fin) * (Δ * b i0_fin) -
          r * Δ ^ 2 * P.coeff 2 := by ring
    rw [h11_lhs, h2, h4, h5]
    dsimp [F_P, G_P, Δ]; ring
  have h12 : Δ * (S_2 * T_2_dual - T_2 * S_2_dual) =
      F_P (a i1_fin) (a i2_fin) * F_P (b i1_fin) (b i2_fin) - r ^ 2 * a i2_fin * b i2_fin := by
    linear_combination - Δ * h1 + h11 - r * h6
  have h13 : Δ ^ 3 * (d : ℤ) * r =
      F_P (a i1_fin) (a i2_fin) ^ 2 * F_P (b i1_fin) (b i2_fin) +
        r * a i2_fin * F_P (a i1_fin) (a i2_fin) * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 2 * a i2_fin ^ 2 * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) +
        r ^ 3 * a i2_fin ^ 3 := by
    have h13_lhs : Δ ^ 3 * ((d : ℤ) * r) = N_P (Δ * a i0_fin) (Δ * a i1_fin) (Δ * a i2_fin) := by
      rw [hdr]; dsimp [N_P]; ring
    rw [mul_assoc, h13_lhs, h4]
    dsimp [N_P, F_P, DF_P, Δ]; ring
  have h14 : F_P (F_P (a i1_fin) (a i2_fin) * b i1_fin + r * a i1_fin * a i2_fin)
        (F_P (a i1_fin) (a i2_fin) * b i2_fin + r * a i2_fin ^ 2) =
      F_P (a i1_fin) (a i2_fin) * (Δ ^ 3 * (d : ℤ) * r) := by
    rw [h13]
    dsimp [F_P, DF_P]; ring
  have h15 : Δ ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      - (F_P (b i1_fin) (b i2_fin) ^ 2 * F_P (a i1_fin) (a i2_fin) +
        r * b i2_fin * F_P (b i1_fin) (b i2_fin) * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) +
        r ^ 2 * b i2_fin ^ 2 * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 3 * b i2_fin ^ 3) := by
    have h15_lhs : Δ ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
        N_P (Δ * b i0_fin) (Δ * b i1_fin) (Δ * b i2_fin) := by
      dsimp [N_P]; ring
    rw [h15_lhs, h5]
    dsimp [N_P, F_P, DF_P, Δ]; ring
  have h16 : Δ * (d : ℤ) * b i2_fin =
      r * a i2_fin * ((N + P.coeff 2) * a i2_fin - a i1_fin) +
        F_P (a i1_fin) (a i2_fin) * ((N + P.coeff 2) * b i2_fin - b i1_fin) := by
    have h16_id : Δ * ((d : ℤ) * b i2_fin) =
        Δ * (T_2 - S_2 * N) := by rw [hdb2]
    have h16_exp : Δ * (T_2 - S_2 * N) = (Δ * S_1) - (N + P.coeff 2) * (Δ * S_2) := by
      dsimp [S_1]; ring
    rw [mul_assoc, h16_id, h16_exp, h7, h8]; ring
  have h17 : - Δ * (T_2_dual - S_2_dual * N) =
      F_P (b i1_fin) (b i2_fin) * ((N + P.coeff 2) * a i2_fin - a i1_fin) +
        r * b i2_fin * ((N + P.coeff 2) * b i2_fin - b i1_fin) := by
    have h17_exp : - Δ * (T_2_dual - S_2_dual * N) =
        - (Δ * S_1_dual) + (N + P.coeff 2) * (Δ * S_2_dual) := by
      dsimp [S_1_dual]; ring
    rw [h17_exp, h9, h10]; ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-- **Unconditional Primal-Dual Divisor-Root Linear System and `Δ²`-Elimination (`g = 3`)**:
For any solution `(a, b, r, N, d)` of the cubic reduction with `d ≠ 0`, let `Δ = a₂ b₁ - a₁ b₂`.
1. The adjugate column entries satisfy the exact degree-drop syzygies:
   `a₂ * T_1 + (a₁ - P.coeff 2 * a₂) * T_2 + a₀ * S_2 = 0` and
   `b₂ * T_1_dual + (b₁ - P.coeff 2 * b₂) * T_2_dual + b₀ * S_2_dual = 0`.
2. Eliminating `S_1, S_2` between `d * b₁ = T_1 - S_1 * N` and `d * b₂ = T_2 - S_2 * N` yields the
   unconditional linear relation between `d` and `N`:
   `Δ * d - F_P(a₁, a₂) * N = a₂ * T_1 - a₁ * T_2`,
   or equivalently `Δ * d + (2 * a₁ - P.coeff 2 * a₂) * T_2 + a₀ * S_2 = F_P(a₁, a₂) * N`,
   and `d * (a₂ * b₁ + a₁ * b₂ - P.coeff 2 * a₂ * b₂) + a₀ * S_2 + (a₁ * S_2 + a₂ * T_2) * N = 0`.
3. The dual adjugate columns satisfy the unscaled evaluation equations:
   `d * (T_1_dual - S_1_dual * N) = - r * a₁ * P.eval N`,
   `d * (T_0_dual - S_0_dual * N) = - r * a₀ * P.eval N`, and
   `d * (b₂ * T_1_dual - b₁ * T_2_dual + F_P(b₁, b₂) * N) = Δ * r * P.eval N`.
4. Multiplying `Δ * d - F_P(a₁, a₂) * (N - P.coeff 2) = a₂ * T_1 - a₁ * T_2 + P.coeff 2 * F_P(a₁, a₂)`
   by `Δ²` and substituting `Δ * a₀` eliminates `a₀, T_1, T_2` unconditionally (even if `r = 0`):
   `Δ ^ 2 * (Δ * d - F_P(a₁, a₂) * (N - P.coeff 2)) = F_P(a₁, a₂) * (a₂ * DF_P(b₁, b₂, a₁, a₂) - G_P(a₁, a₂, b₁, b₂)) + r * a₂ * (a₂ * DF_P(a₁, a₂, b₁, b₂) - b₂ * F_P(a₁, a₂)) + r ^ 2 * a₂ ^ 3`,
   and dually for `Δ ^ 2 * (b₂ * T_1_dual - b₁ * T_2_dual + P.coeff 2 * F_P(b₁, b₂))`.
5. The cross-polar difference factors through `Δ` and the polarized quadratic form of `∂₁ F_P`:
   `a₂ * DF_P(b₁, b₂, a₁, a₂) - b₂ * DF_P(a₁, a₂, b₁, b₂) = Δ * (3 * a₁ * b₁ - 2 * P.coeff 2 * (a₂ * b₁ + a₁ * b₂) + (P.coeff 2 ^ 2 + P.coeff 1) * a₂ * b₂)`,
   and satisfies the coefficient-free cubic covariant identity:
   `a₂ ^ 3 * F_P(b₁, b₂) - b₂ ^ 3 * F_P(a₁, a₂) - a₂ * b₂ * (a₂ * DF_P(b₁, b₂, a₁, a₂) - b₂ * DF_P(a₁, a₂, b₁, b₂)) = Δ ^ 3`. -/
lemma cubic_primal_dual_divisor_root_linear_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ)
    (a b : Fin P.natDegree → ℤ) (Q_AB : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let Δ : ℤ := a i2_fin * b i1_fin - a i1_fin * b i2_fin
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let S_1_dual : ℤ := T_2_dual + P.coeff 2 * S_2_dual
    let T_1_dual : ℤ := b i0_fin * (b i0_fin - P.coeff 1 * b i2_fin - P.coeff 2 * (b i1_fin - P.coeff 2 * b i2_fin)) -
      b i2_fin * (- P.coeff 0 * (b i1_fin - P.coeff 2 * b i2_fin))
    let S_0_dual : ℤ := T_1_dual + P.coeff 1 * S_2_dual
    let T_0_dual : ℤ := - P.coeff 0 * S_2_dual
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let DF_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      v1 * (3 * u1 ^ 2 - 4 * P.coeff 2 * u1 * u2 + (P.coeff 2 ^ 2 + P.coeff 1) * u2 ^ 2) +
      v2 * (- 2 * P.coeff 2 * u1 ^ 2 + 2 * (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 -
        3 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2)
    let G_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      u1 * v1 * (u2 * v1 + u1 * v2) -
      2 * P.coeff 2 * (u1 ^ 2 * v2 ^ 2 + u2 ^ 2 * v1 ^ 2) +
      (P.coeff 2 ^ 2 + P.coeff 1) * u2 * v2 * (u2 * v1 + u1 * v2) -
      2 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2 * v2 ^ 2
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    a i2_fin * T_1 + (a i1_fin - P.coeff 2 * a i2_fin) * T_2 + a i0_fin * S_2 = 0 ∧
    b i2_fin * T_1_dual + (b i1_fin - P.coeff 2 * b i2_fin) * T_2_dual + b i0_fin * S_2_dual = 0 ∧
    Δ * (d : ℤ) - F_P (a i1_fin) (a i2_fin) * N = a i2_fin * T_1 - a i1_fin * T_2 ∧
    Δ * (d : ℤ) + (2 * a i1_fin - P.coeff 2 * a i2_fin) * T_2 + a i0_fin * S_2 =
      F_P (a i1_fin) (a i2_fin) * N ∧
    (d : ℤ) * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin) +
      a i0_fin * S_2 + (a i1_fin * S_2 + a i2_fin * T_2) * N = 0 ∧
    (d : ℤ) * (T_1_dual - S_1_dual * N) = - r * a i1_fin * P.eval N ∧
    (d : ℤ) * (T_0_dual - S_0_dual * N) = - r * a i0_fin * P.eval N ∧
    (d : ℤ) * (b i2_fin * T_1_dual - b i1_fin * T_2_dual + F_P (b i1_fin) (b i2_fin) * N) =
      Δ * r * P.eval N ∧
    Δ ^ 2 * (Δ * (d : ℤ) - F_P (a i1_fin) (a i2_fin) * (N - P.coeff 2)) =
      F_P (a i1_fin) (a i2_fin) * (a i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
        G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin)) +
      r * a i2_fin * (a i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) -
        b i2_fin * F_P (a i1_fin) (a i2_fin)) +
      r ^ 2 * a i2_fin ^ 3 ∧
    Δ ^ 2 * (b i2_fin * T_1_dual - b i1_fin * T_2_dual + P.coeff 2 * F_P (b i1_fin) (b i2_fin)) =
      F_P (b i1_fin) (b i2_fin) * (b i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) -
        G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin)) +
      r * b i2_fin * (b i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
        a i2_fin * F_P (b i1_fin) (b i2_fin)) +
      r ^ 2 * b i2_fin ^ 3 ∧
    a i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
      b i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) =
      Δ * (3 * a i1_fin * b i1_fin - 2 * P.coeff 2 * (a i2_fin * b i1_fin + a i1_fin * b i2_fin) +
        (P.coeff 2 ^ 2 + P.coeff 1) * a i2_fin * b i2_fin) ∧
    a i2_fin ^ 3 * F_P (b i1_fin) (b i2_fin) - b i2_fin ^ 3 * F_P (a i1_fin) (a i2_fin) -
      a i2_fin * b i2_fin * (a i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
        b i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin)) = Δ ^ 3 := by
  intro pb hdim x M i0_fin i1_fin i2_fin Δ S_2 T_2 T_1 S_2_dual T_2_dual S_1_dual T_1_dual S_0_dual T_0_dual F_P DF_P G_P hnorm_x hdb
  let S_1 : ℤ := T_2 + P.coeff 2 * S_2
  let S_0 : ℤ := T_1 + P.coeff 1 * S_2
  let T_0 : ℤ := - P.coeff 0 * S_2
  let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
    u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
    (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
    P.coeff 1 * u0 * u1 ^ 2 -
    (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
    (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
    P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
    P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hT2_S1 : T_2 = (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      P.coeff 2 * S_2 := hun.2.1
  have hT1_S0 : T_1 = ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      P.coeff 1 * S_2 := hun.2.2.1
  have hT0_S2 : ((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) =
      T_0 := hun.2.2.2.1
  have hdb2 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := hun.2.2.2.2.2.2.2.2.1
  have hdb1_raw : (d : ℤ) * b i1_fin =
      T_1 - (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N :=
    hun.2.2.2.2.2.2.2.2.2.2.1
  have hdb1 : (d : ℤ) * b i1_fin = T_1 - S_1 * N := by
    dsimp [S_1]; linear_combination hdb1_raw + N * hT2_S1
  have hdb0_raw : (d : ℤ) * b i0_fin =
      ((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) * N :=
    hun.2.2.2.2.2.2.2.2.2.2.2.1
  have hdb0 : (d : ℤ) * b i0_fin = T_0 - S_0 * N := by
    dsimp [S_0]; linear_combination hdb0_raw - hT0_S2 + N * hT1_S0
  have hdual := cubic_unscaled_dual_and_eval_identities hmonic hdeg3 d hd N r a b Q_AB hQ_AB hnorm_x hdb
  have hdT2d : (d : ℤ) * (T_2_dual - S_2_dual * N) = - r * a i2_fin * P.eval N := hdual.2.2.2.2.1
  have hcramer := cubic_two_by_two_cramer_and_norm_elimination hmonic hdeg3 d hd N r a b Q_AB hQ_AB hnorm_x hdb
  have hΔa0 : Δ * a i0_fin =
      b i1_fin * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) -
        b i2_fin * (P.coeff 2 * a i1_fin ^ 2 - P.coeff 2 ^ 2 * a i1_fin * a i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2) + r * a i2_fin := hcramer.2.2.2.1
  have hΔb0 : Δ * b i0_fin =
      - a i1_fin * (b i1_fin ^ 2 - P.coeff 2 * b i1_fin * b i2_fin + P.coeff 1 * b i2_fin ^ 2) +
        a i2_fin * (P.coeff 2 * b i1_fin ^ 2 - P.coeff 2 ^ 2 * b i1_fin * b i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * b i2_fin ^ 2) - r * b i2_fin := hcramer.2.2.2.2.1
  have h1 : a i2_fin * T_1 + (a i1_fin - P.coeff 2 * a i2_fin) * T_2 + a i0_fin * S_2 = 0 := by
    dsimp [T_1, T_2, S_2]; ring
  have h2 : b i2_fin * T_1_dual + (b i1_fin - P.coeff 2 * b i2_fin) * T_2_dual + b i0_fin * S_2_dual = 0 := by
    dsimp [T_1_dual, T_2_dual, S_2_dual]; ring
  have haS1 : a i2_fin * S_1 - a i1_fin * S_2 = - F_P (a i1_fin) (a i2_fin) := by
    dsimp [S_1, T_2, S_2, F_P]; ring
  have h3 : Δ * (d : ℤ) - F_P (a i1_fin) (a i2_fin) * N = a i2_fin * T_1 - a i1_fin * T_2 := by
    dsimp [Δ]
    linear_combination a i2_fin * hdb1 - a i1_fin * hdb2 + N * haS1
  have h4 : Δ * (d : ℤ) + (2 * a i1_fin - P.coeff 2 * a i2_fin) * T_2 + a i0_fin * S_2 =
      F_P (a i1_fin) (a i2_fin) * N := by
    linear_combination h3 + h1
  have h5 : (d : ℤ) * (a i2_fin * b i1_fin + a i1_fin * b i2_fin - P.coeff 2 * a i2_fin * b i2_fin) +
      a i0_fin * S_2 + (a i1_fin * S_2 + a i2_fin * T_2) * N = 0 := by
    have hS1_def : S_1 = T_2 + P.coeff 2 * S_2 := rfl
    linear_combination a i2_fin * hdb1 + (a i1_fin - P.coeff 2 * a i2_fin) * hdb2 + h1 + a i2_fin * N * hS1_def
  have hP_exp : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp
    · rcases eq_or_lt_of_le hk with rfl | hk'
      · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
        simp [hlead]
      · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  have hP_eval : P.eval N = N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hP_exp
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    exact hev
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h6_aux : ((T_0 - S_0 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N) -
      P.coeff 2 * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N))) -
      (T_2 - S_2 * N) * (- P.coeff 0 * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)))) -
      (((T_0 - S_0 * N) * ((T_2 - S_2 * N) * P.coeff 2 - (T_1 - S_1 * N)) -
        P.coeff 0 * (T_2 - S_2 * N) ^ 2) +
        P.coeff 2 * ((T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
          (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N)))) * N =
      - N_P (a i0_fin) (a i1_fin) (a i2_fin) * a i1_fin *
        (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
    dsimp [T_0, S_0, T_1, S_1, T_2, S_2, N_P]; ring
  have h6 : (d : ℤ) * (T_1_dual - S_1_dual * N) = - r * a i1_fin * P.eval N := by
    apply mul_left_cancel₀ hd_ne
    rw [hP_eval]
    have hscale : (d : ℤ) * ((d : ℤ) * (T_1_dual - S_1_dual * N)) =
        (((d : ℤ) * b i0_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin) -
          P.coeff 2 * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin))) -
          ((d : ℤ) * b i2_fin) * (- P.coeff 0 * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)))) -
        ((((d : ℤ) * b i0_fin) * (((d : ℤ) * b i2_fin) * P.coeff 2 - ((d : ℤ) * b i1_fin)) -
          P.coeff 0 * ((d : ℤ) * b i2_fin) ^ 2) +
          P.coeff 2 * (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
            ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin)))) * N := by
      dsimp [T_1_dual, S_1_dual, T_2_dual, S_2_dual]; ring
    rw [hscale, hdb0, hdb1, hdb2, h6_aux, ← hdr]; ring
  have h7_aux : - P.coeff 0 * ((T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
      (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N))) -
      (((T_0 - S_0 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N) -
        P.coeff 2 * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N))) -
        (T_2 - S_2 * N) * (- P.coeff 0 * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)))) +
        P.coeff 1 * ((T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
          (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N)))) * N =
      - N_P (a i0_fin) (a i1_fin) (a i2_fin) * a i0_fin *
        (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
    dsimp [T_0, S_0, T_1, S_1, T_2, S_2, N_P]; ring
  have h7 : (d : ℤ) * (T_0_dual - S_0_dual * N) = - r * a i0_fin * P.eval N := by
    apply mul_left_cancel₀ hd_ne
    rw [hP_eval]
    have hscale : (d : ℤ) * ((d : ℤ) * (T_0_dual - S_0_dual * N)) =
        - P.coeff 0 * (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
          ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin))) -
        ((((d : ℤ) * b i0_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin) -
          P.coeff 2 * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin))) -
          ((d : ℤ) * b i2_fin) * (- P.coeff 0 * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)))) +
          P.coeff 1 * (((d : ℤ) * b i1_fin) * (((d : ℤ) * b i1_fin) - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
            ((d : ℤ) * b i2_fin) * (((d : ℤ) * b i0_fin) - P.coeff 1 * ((d : ℤ) * b i2_fin)))) * N := by
      dsimp [T_0_dual, S_0_dual, T_1_dual, S_2_dual]; ring
    rw [hscale, hdb0, hdb1, hdb2, h7_aux, ← hdr]; ring
  have hbS1d : b i2_fin * S_1_dual - b i1_fin * S_2_dual = - F_P (b i1_fin) (b i2_fin) := by
    dsimp [S_1_dual, T_2_dual, S_2_dual, F_P]; ring
  have h8 : (d : ℤ) * (b i2_fin * T_1_dual - b i1_fin * T_2_dual + F_P (b i1_fin) (b i2_fin) * N) =
      Δ * r * P.eval N := by
    dsimp [Δ]
    linear_combination b i2_fin * h6 - b i1_fin * hdT2d - (d : ℤ) * N * hbS1d
  have h9_lhs : Δ ^ 2 * (Δ * (d : ℤ) - F_P (a i1_fin) (a i2_fin) * (N - P.coeff 2)) =
      Δ ^ 2 * (a i2_fin * T_1 - a i1_fin * T_2 + P.coeff 2 * F_P (a i1_fin) (a i2_fin)) := by
    linear_combination Δ ^ 2 * h3
  have h9_quad : Δ ^ 2 * (a i2_fin * T_1 - a i1_fin * T_2 + P.coeff 2 * F_P (a i1_fin) (a i2_fin)) =
      a i2_fin * (Δ * a i0_fin) ^ 2 +
      Δ * (a i1_fin ^ 2 - 2 * P.coeff 2 * a i1_fin * a i2_fin + (P.coeff 2 ^ 2 - P.coeff 1) * a i2_fin ^ 2) * (Δ * a i0_fin) +
      Δ ^ 2 * (P.coeff 0 * a i2_fin ^ 2 * (2 * a i1_fin - P.coeff 2 * a i2_fin) + P.coeff 2 * F_P (a i1_fin) (a i2_fin)) := by
    dsimp [T_1, T_2]; ring
  have h9 : Δ ^ 2 * (Δ * (d : ℤ) - F_P (a i1_fin) (a i2_fin) * (N - P.coeff 2)) =
      F_P (a i1_fin) (a i2_fin) * (a i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
        G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin)) +
      r * a i2_fin * (a i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) -
        b i2_fin * F_P (a i1_fin) (a i2_fin)) +
      r ^ 2 * a i2_fin ^ 3 := by
    rw [h9_lhs, h9_quad, hΔa0]
    dsimp [F_P, DF_P, G_P, Δ]; ring
  have h10_quad : Δ ^ 2 * (b i2_fin * T_1_dual - b i1_fin * T_2_dual + P.coeff 2 * F_P (b i1_fin) (b i2_fin)) =
      b i2_fin * (Δ * b i0_fin) ^ 2 +
      Δ * (b i1_fin ^ 2 - 2 * P.coeff 2 * b i1_fin * b i2_fin + (P.coeff 2 ^ 2 - P.coeff 1) * b i2_fin ^ 2) * (Δ * b i0_fin) +
      Δ ^ 2 * (P.coeff 0 * b i2_fin ^ 2 * (2 * b i1_fin - P.coeff 2 * b i2_fin) + P.coeff 2 * F_P (b i1_fin) (b i2_fin)) := by
    dsimp [T_1_dual, T_2_dual]; ring
  have h10 : Δ ^ 2 * (b i2_fin * T_1_dual - b i1_fin * T_2_dual + P.coeff 2 * F_P (b i1_fin) (b i2_fin)) =
      F_P (b i1_fin) (b i2_fin) * (b i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) -
        G_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin)) +
      r * b i2_fin * (b i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
        a i2_fin * F_P (b i1_fin) (b i2_fin)) +
      r ^ 2 * b i2_fin ^ 3 := by
    rw [h10_quad, hΔb0]
    dsimp [F_P, DF_P, G_P, Δ]; ring
  have h11 : a i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
      b i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin) =
      Δ * (3 * a i1_fin * b i1_fin - 2 * P.coeff 2 * (a i2_fin * b i1_fin + a i1_fin * b i2_fin) +
        (P.coeff 2 ^ 2 + P.coeff 1) * a i2_fin * b i2_fin) := by
    dsimp [DF_P, Δ]; ring
  have h12 : a i2_fin ^ 3 * F_P (b i1_fin) (b i2_fin) - b i2_fin ^ 3 * F_P (a i1_fin) (a i2_fin) -
      a i2_fin * b i2_fin * (a i2_fin * DF_P (b i1_fin) (b i2_fin) (a i1_fin) (a i2_fin) -
        b i2_fin * DF_P (a i1_fin) (a i2_fin) (b i1_fin) (b i2_fin)) = Δ ^ 3 := by
    dsimp [F_P, DF_P, Δ]; ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **Unconditional 4-Coordinate Uniqueness of `(a, b, N, d, Q_AB)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]`, if two solutions `(d₁, N₁, a₁, b₁, Q₁)` and
`(d₂, N₂, a₂, b₂, Q₂)` with `d₁ ≠ 0`, `d₂ ≠ 0`, and the same non-zero index `r ≠ 0` have the same
4 leading coordinates `(a ⟨1⟩, a ⟨2⟩, b ⟨1⟩, b ⟨2⟩)` with non-vanishing determinant
`Δ = a ⟨2⟩ * b ⟨1⟩ - a ⟨1⟩ * b ⟨2⟩ ≠ 0`, then `(a₁, b₁, N₁, d₁, Q₁) = (a₂, b₂, N₂, d₂, Q₂)`
without any `S_2 ≠ 0`, `a ⟨2⟩ ≠ 0`, or `b ⟨2⟩ ≠ 0` hypotheses. -/
lemma unique_of_cubic_leading_four_coords
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (r : ℤ) (hr : r ≠ 0)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ : ℤ) (a₁ b₁ a₂ b₂ : Fin P.natDegree → ℤ) (Q₁ Q₂ : ℤ[X])
    (hQ₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q₁)
    (hQ₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q₂) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x₁ : AdjoinRoot P := ∑ i : Fin pb.dim, a₁ (i.cast hdim) • pb.basis i
    let x₂ : AdjoinRoot P := ∑ i : Fin pb.dim, a₂ (i.cast hdim) • pb.basis i
    let M₁ := Algebra.leftMulMatrix pb.basis x₁
    let M₂ := Algebra.leftMulMatrix pb.basis x₂
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    Algebra.norm ℤ x₁ = (d₁ : ℤ) * r →
    Algebra.norm ℤ x₂ = (d₂ : ℤ) * r →
    (∀ i : Fin pb.dim, b₁ (i.cast hdim) * (d₁ : ℤ) = M₁.adjugate i ⟨1, by omega⟩ - M₁.adjugate i ⟨0, by omega⟩ * N₁) →
    (∀ i : Fin pb.dim, b₂ (i.cast hdim) * (d₂ : ℤ) = M₂.adjugate i ⟨1, by omega⟩ - M₂.adjugate i ⟨0, by omega⟩ * N₂) →
    a₁ i2_fin * b₁ i1_fin - a₁ i1_fin * b₁ i2_fin ≠ 0 →
    a₁ i1_fin = a₂ i1_fin →
    a₁ i2_fin = a₂ i2_fin →
    b₁ i1_fin = b₂ i1_fin →
    b₁ i2_fin = b₂ i2_fin →
    a₁ = a₂ ∧ b₁ = b₂ ∧ N₁ = N₂ ∧ d₁ = d₂ ∧ Q₁ = Q₂ := by
  intro pb hdim x₁ x₂ M₁ M₂ i1_fin i2_fin hnorm₁ hnorm₂ hdb₁ hdb₂ hΔ_ne ha1 ha2 hb1 hb2
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  have hc₁ := cubic_two_by_two_cramer_and_norm_elimination hmonic hdeg3 d₁ hd₁ N₁ r a₁ b₁ Q₁ hQ₁ hnorm₁ hdb₁
  have hc₂ := cubic_two_by_two_cramer_and_norm_elimination hmonic hdeg3 d₂ hd₂ N₂ r a₂ b₂ Q₂ hQ₂ hnorm₂ hdb₂
  have hΔa0_1 := hc₁.2.2.2.1
  have hΔa0_2 := hc₂.2.2.2.1
  have hΔb0_1 := hc₁.2.2.2.2.1
  have hΔb0_2 := hc₂.2.2.2.2.1
  have hN_1 := hc₁.2.2.2.2.2.2.2.2.2.2.1
  have hN_2 := hc₂.2.2.2.2.2.2.2.2.2.2.1
  have hd_1 := hc₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_2 := hc₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha0 : a₁ i0_fin = a₂ i0_fin := by
    apply mul_left_cancel₀ hΔ_ne
    have hEq : (a₁ i2_fin * b₁ i1_fin - a₁ i1_fin * b₁ i2_fin) * a₂ i0_fin =
        (a₂ i2_fin * b₂ i1_fin - a₂ i1_fin * b₂ i2_fin) * a₂ i0_fin := by
      rw [ha1, ha2, hb1, hb2]
    rw [hΔa0_1, hEq, hΔa0_2, ha1, ha2, hb1, hb2]
  have hb0 : b₁ i0_fin = b₂ i0_fin := by
    apply mul_left_cancel₀ hΔ_ne
    have hEq : (a₁ i2_fin * b₁ i1_fin - a₁ i1_fin * b₁ i2_fin) * b₂ i0_fin =
        (a₂ i2_fin * b₂ i1_fin - a₂ i1_fin * b₂ i2_fin) * b₂ i0_fin := by
      rw [ha1, ha2, hb1, hb2]
    rw [hΔb0_1, hEq, hΔb0_2, ha1, ha2, hb1, hb2]
  have ha_eq : a₁ = a₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact ha0
    · exact ha1
    · exact ha2
  have hb_eq : b₁ = b₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact hb0
    · exact hb1
    · exact hb2
  have hN_eq : N₁ = N₂ := by
    have hrΔ2_ne : r * (a₁ i2_fin * b₁ i1_fin - a₁ i1_fin * b₁ i2_fin) ^ 2 ≠ 0 :=
      mul_ne_zero hr (pow_ne_zero 2 hΔ_ne)
    have hN_sub : N₁ - P.coeff 2 = N₂ - P.coeff 2 := by
      apply mul_left_cancel₀ hrΔ2_ne
      have hEq : r * (a₁ i2_fin * b₁ i1_fin - a₁ i1_fin * b₁ i2_fin) ^ 2 * (N₂ - P.coeff 2) =
          r * (a₂ i2_fin * b₂ i1_fin - a₂ i1_fin * b₂ i2_fin) ^ 2 * (N₂ - P.coeff 2) := by
        rw [ha1, ha2, hb1, hb2]
      rw [hN_1, hEq, hN_2, ha1, ha2, hb1, hb2]
    linarith
  have hd_eq : d₁ = d₂ := by
    have hx_eq : x₁ = x₂ := by
      dsimp [x₁, x₂]; rw [ha_eq]
    have hnorm_eq : (d₁ : ℤ) * r = (d₂ : ℤ) * r := by
      rw [← hnorm₁, ← hnorm₂, hx_eq]
    have hd_z : (d₁ : ℤ) = (d₂ : ℤ) := mul_right_cancel₀ hr hnorm_eq
    exact Nat.cast_injective hd_z
  have hQ_eq : Q₁ = Q₂ := by
    have hPQ : P * Q₁ = P * Q₂ := by
      rw [← hQ₁, ← hQ₂, ha_eq, hb_eq, hN_eq]
    exact mul_left_cancel₀ hmonic.ne_zero hPQ
  exact ⟨ha_eq, hb_eq, hN_eq, hd_eq, hQ_eq⟩

/-- **Unconditional Unscaled Codimension-1 Multiplier, Cauchy-Binet Cross-Product, and Resultant Identities (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]`, `d ≠ 0`, `r ≠ 0`, primal-dual pair `(a, b)` satisfying
`A * B - C r * (X - C N) = P * Q_AB`, and codimension-1 multiplier `(u, v)` satisfying
`A * V - C r * Γ = P * Q_AV` (`Γ = C u₀ + C u₁ * X`):
1. `d * v_i = u₁ * T_i + u₀ * S_i` for `i = 0, 1, 2`.
2. `(u₀ + u₁ * N) * S_i = d * (v_i - u₁ * b_i)` and `(u₀ + u₁ * N) * T_i = d * (u₀ * b_i + N * v_i)` for `i = 0, 1, 2`.
3. By Cauchy-Binet and Jacobi's `2 × 2` minor identities on `(T, S)`, the 3D cross product `b × v` satisfies:
   `d * (b₁ * v₂ - b₂ * v₁) = - r * a₂ * (u₀ + u₁ * N)`,
   `d * (b₀ * v₂ - b₂ * v₀) = r * (a₁ - P.coeff 2 * a₂) * (u₀ + u₁ * N)`, and
   `d * (b₀ * v₁ - b₁ * v₀) = - r * (a₀ - P.coeff 1 * a₂ - P.coeff 2 * (a₁ - P.coeff 2 * a₂)) * (u₀ + u₁ * N)`.
4. Eliminating `(T_1, T_2, S_1, S_2)` with `Δ_b = a₂ * b₁ - a₁ * b₂` and `Δ_v = a₂ * v₁ - a₁ * v₂` gives:
   `d * (u₁ * Δ_b - Δ_v) = (u₀ + u₁ * N) * F_P(a₁, a₂)` and
   `F_P(a₁, a₂) * (b₁ * v₂ - b₂ * v₁) + r * a₂ * (u₁ * Δ_b - Δ_v) = 0`.
5. The `x`-free polynomial syzygy `(X - C N) * V - Γ * B = C (v₂ - u₁ * b₂) * P` yields the 3 linear
   relations between `b` and `v`:
   `u₀ * b₂ + N * v₂ = (v₁ - u₁ * b₁) - P.coeff 2 * (v₂ - u₁ * b₂)`,
   `u₀ * b₁ + N * v₁ = (v₀ - u₁ * b₀) - P.coeff 1 * (v₂ - u₁ * b₂)`,
   `u₀ * b₀ + N * v₀ = - P.coeff 0 * (v₂ - u₁ * b₂)`,
   the `a, d, r, b₀, b₁`-free resultant equation:
   `(u₀ ^ 3 - P.coeff 2 * u₀ ^ 2 * u₁ + P.coeff 1 * u₀ * u₁ ^ 2 - P.coeff 0 * u₁ ^ 3) * (v₂ - u₁ * b₂) = (u₀ + u₁ * N) * (u₀ ^ 2 * v₂ - u₀ * u₁ * v₁ + u₁ ^ 2 * v₀)`,
   and the unscaled norm-evaluation equation:
   `d * (u₀ ^ 2 * v₂ - u₀ * u₁ * v₁ + u₁ ^ 2 * v₀) = (u₀ ^ 3 - P.coeff 2 * u₀ ^ 2 * u₁ + P.coeff 1 * u₀ * u₁ ^ 2 - P.coeff 0 * u₁ ^ 3) * S_2`. -/
lemma cubic_unscaled_codim_one_cauchy_binet_and_resultant_identities
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let B : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
    let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
    let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
    let Δ_b : ℤ := a i2_fin * b i1_fin - a i1_fin * b i2_fin
    let Δ_v : ℤ := a i2_fin * v i1_fin - a i1_fin * v i2_fin
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_0 : ℤ := T_1 + P.coeff 1 * S_2
    let T_0 : ℤ := - P.coeff 0 * S_2
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    (d : ℤ) * v i2_fin = u j1_fin * T_2 + u j0_fin * S_2 ∧
    (d : ℤ) * v i1_fin = u j1_fin * T_1 + u j0_fin * S_1 ∧
    (d : ℤ) * v i0_fin = u j1_fin * T_0 + u j0_fin * S_0 ∧
    (u j0_fin + u j1_fin * N) * S_2 = (d : ℤ) * (v i2_fin - u j1_fin * b i2_fin) ∧
    (u j0_fin + u j1_fin * N) * S_1 = (d : ℤ) * (v i1_fin - u j1_fin * b i1_fin) ∧
    (u j0_fin + u j1_fin * N) * S_0 = (d : ℤ) * (v i0_fin - u j1_fin * b i0_fin) ∧
    (u j0_fin + u j1_fin * N) * T_2 = (d : ℤ) * (u j0_fin * b i2_fin + N * v i2_fin) ∧
    (u j0_fin + u j1_fin * N) * T_1 = (d : ℤ) * (u j0_fin * b i1_fin + N * v i1_fin) ∧
    (u j0_fin + u j1_fin * N) * T_0 = (d : ℤ) * (u j0_fin * b i0_fin + N * v i0_fin) ∧
    (d : ℤ) * (b i1_fin * v i2_fin - b i2_fin * v i1_fin) =
      - r * a i2_fin * (u j0_fin + u j1_fin * N) ∧
    (d : ℤ) * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) =
      r * (a i1_fin - P.coeff 2 * a i2_fin) * (u j0_fin + u j1_fin * N) ∧
    (d : ℤ) * (b i0_fin * v i1_fin - b i1_fin * v i0_fin) =
      - r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) *
        (u j0_fin + u j1_fin * N) ∧
    (d : ℤ) * (u j1_fin * Δ_b - Δ_v) = (u j0_fin + u j1_fin * N) * F_P (a i1_fin) (a i2_fin) ∧
    F_P (a i1_fin) (a i2_fin) * (b i1_fin * v i2_fin - b i2_fin * v i1_fin) +
      r * a i2_fin * (u j1_fin * Δ_b - Δ_v) = 0 ∧
    (X - C N) * V - Γ * B = C (v i2_fin - u j1_fin * b i2_fin) * P ∧
    u j0_fin * b i2_fin + N * v i2_fin =
      (v i1_fin - u j1_fin * b i1_fin) - P.coeff 2 * (v i2_fin - u j1_fin * b i2_fin) ∧
    u j0_fin * b i1_fin + N * v i1_fin =
      (v i0_fin - u j1_fin * b i0_fin) - P.coeff 1 * (v i2_fin - u j1_fin * b i2_fin) ∧
    u j0_fin * b i0_fin + N * v i0_fin = - P.coeff 0 * (v i2_fin - u j1_fin * b i2_fin) ∧
    N_Γ * (v i2_fin - u j1_fin * b i2_fin) = (u j0_fin + u j1_fin * N) * V_Γ ∧
    (d : ℤ) * V_Γ = N_Γ * S_2 := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin B V Γ Δ_b Δ_v S_2 T_2 S_1 T_1 S_0 T_0 F_P N_Γ V_Γ hnorm_x hdb
  let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
  let N_P : ℤ := a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
    (P.coeff 2 ^ 2 - 2 * P.coeff 1) * a i0_fin ^ 2 * a i2_fin +
    P.coeff 1 * a i0_fin * a i1_fin ^ 2 -
    (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * a i0_fin * a i1_fin * a i2_fin +
    (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * a i0_fin * a i2_fin ^ 2 -
    P.coeff 0 * a i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * a i1_fin ^ 2 * a i2_fin -
    P.coeff 0 * P.coeff 1 * a i1_fin * a i2_fin ^ 2 + P.coeff 0 ^ 2 * a i2_fin ^ 3
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P := hun.1
  have hT2_S1 : T_2 = (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      P.coeff 2 * S_2 := hun.2.1
  have hT1_S0 : T_1 = ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      P.coeff 1 * S_2 := hun.2.2.1
  have hT0_S2 : ((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) =
      T_0 := hun.2.2.2.1
  have hdb2 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := hun.2.2.2.2.2.2.2.2.1
  have hdb1_raw : (d : ℤ) * b i1_fin =
      T_1 - (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) * N :=
    hun.2.2.2.2.2.2.2.2.2.2.1
  have hdb1 : (d : ℤ) * b i1_fin = T_1 - S_1 * N := by
    dsimp [S_1]; linear_combination hdb1_raw + N * hT2_S1
  have hdb0_raw : (d : ℤ) * b i0_fin =
      ((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      ((a i0_fin - P.coeff 1 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
        (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) * N :=
    hun.2.2.2.2.2.2.2.2.2.2.2.1
  have hdb0 : (d : ℤ) * b i0_fin = T_0 - S_0 * N := by
    dsimp [S_0]; linear_combination hdb0_raw - hT0_S2 + N * hT1_S0
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let e : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he0 : e 0 = i0_fin := by ext; rfl
  have he1 : e 1 = i1_fin := by ext; rfl
  have he2 : e 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ[X],
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hdim2 : P.natDegree - 1 = 2 := by omega
  let e2 : Fin 2 ≃ Fin (P.natDegree - 1) := finCongr hdim2.symm
  have he2_0 : e2 0 = j0_fin := by ext; rfl
  have he2_1 : e2 1 = j1_fin := by ext; rfl
  have hsum2 : ∀ f : Fin (P.natDegree - 1) → ℤ[X],
      ∑ j : Fin (P.natDegree - 1), f j = f j0_fin + f j1_fin := by
    intro f
    rw [← Equiv.sum_comp e2 f, Fin.sum_univ_two, he2_0, he2_1]
  have hA_exp : A = C (a i0_fin) + C (a i1_fin) * X + C (a i2_fin) * X ^ 2 := by
    dsimp [A]; rw [hsum3]
    change C (a i0_fin) * X ^ 0 + C (a i1_fin) * X ^ 1 + C (a i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hB_exp : B = C (b i0_fin) + C (b i1_fin) * X + C (b i2_fin) * X ^ 2 := by
    dsimp [B]; rw [hsum3]
    change C (b i0_fin) * X ^ 0 + C (b i1_fin) * X ^ 1 + C (b i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hV_exp : V = C (v i0_fin) + C (v i1_fin) * X + C (v i2_fin) * X ^ 2 := by
    dsimp [V]; rw [hsum3]
    change C (v i0_fin) * X ^ 0 + C (v i1_fin) * X ^ 1 + C (v i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hΓ_exp : Γ = C (u j0_fin) + C (u j1_fin) * X := by
    dsimp [Γ]; rw [hsum2]
    change C (u j0_fin) * X ^ 0 + C (u j1_fin) * X ^ 1 = _
    rw [pow_zero, mul_one, pow_one]
  have hP_exp : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 + X ^ 3 := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp
    · rcases eq_or_lt_of_le hk with rfl | hk'
      · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
        simp [hlead]
      · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  let q0 : ℤ := a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin
  let q1 : ℤ := a i2_fin * v i2_fin
  let c0 : ℤ := a i0_fin * v i0_fin - r * u j0_fin - P.coeff 0 * q0
  let c1 : ℤ := a i0_fin * v i1_fin + a i1_fin * v i0_fin - r * u j1_fin - P.coeff 1 * q0 - P.coeff 0 * q1
  let c2 : ℤ := a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin - P.coeff 2 * q0 - P.coeff 1 * q1
  have hdiv_AV : A * V - C r * Γ = P * (C q0 + C q1 * X) + (C c0 + C c1 * X + C c2 * X ^ 2) := by
    rw [hA_exp, hV_exp, hΓ_exp, hP_exp]
    dsimp [q0, q1, c0, c1, c2]
    simp only [map_add, map_sub, map_mul]
    ring
  have hP_diff : P * (Q_AV - (C q0 + C q1 * X)) = C c0 + C c1 * X + C c2 * X ^ 2 := by
    have hQ_AV' : A * V - C r * Γ = P * Q_AV := hQ_AV
    linear_combination - hQ_AV' + hdiv_AV
  have hdeg_R : (C c0 + C c1 * X + C c2 * X ^ 2).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hQ_diff : Q_AV - (C q0 + C q1 * X) = 0 := by
    by_contra hne
    have hmul := hmonic.natDegree_mul' hne
    have hdeg_P_diff : (P * (Q_AV - (C q0 + C q1 * X))).natDegree ≤ 2 := by
      rw [hP_diff]; exact hdeg_R
    rw [hmul, hdeg3] at hdeg_P_diff
    omega
  have hR_zero : C c0 + C c1 * X + C c2 * X ^ 2 = 0 := by
    rw [← hP_diff, hQ_diff, mul_zero]
  have hc0_AV : a i0_fin * v i0_fin - r * u j0_fin =
      P.coeff 0 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hR_zero
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc0
    norm_num at hc0
    dsimp [c0, q0] at hc0
    linarith
  have hc1_AV : a i0_fin * v i1_fin + a i1_fin * v i0_fin - r * u j1_fin =
      P.coeff 1 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) +
        P.coeff 0 * a i2_fin * v i2_fin := by
    have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hR_zero
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc1
    norm_num at hc1
    dsimp [c1, q0, q1] at hc1
    linarith
  have hc2_AV : a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin =
      P.coeff 2 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) +
        P.coeff 1 * a i2_fin * v i2_fin := by
    have hc2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hR_zero
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc2
    norm_num at hc2
    dsimp [c2, q0, q1] at hc2
    linarith
  have hdv2 : (d : ℤ) * v i2_fin = u j1_fin * T_2 + u j0_fin * S_2 := by
    apply mul_left_cancel₀ hr
    have h_id : N_P * v i2_fin =
        S_2 * (a i0_fin * v i0_fin - P.coeff 0 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin)) +
        T_2 * (a i0_fin * v i1_fin + a i1_fin * v i0_fin -
          P.coeff 1 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) -
          P.coeff 0 * a i2_fin * v i2_fin) +
        (T_1 - P.coeff 2 * T_2) *
          (a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin -
            P.coeff 2 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) -
            P.coeff 1 * a i2_fin * v i2_fin) := by
      dsimp [N_P, T_1, T_2, S_2]; ring
    linear_combination v i2_fin * hdr - h_id + S_2 * hc0_AV + T_2 * hc1_AV +
      (T_1 - P.coeff 2 * T_2) * hc2_AV
  have hdv1 : (d : ℤ) * v i1_fin = u j1_fin * T_1 + u j0_fin * S_1 := by
    apply mul_left_cancel₀ hr
    have h_id : N_P * v i1_fin =
        S_1 * (a i0_fin * v i0_fin - P.coeff 0 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin)) +
        T_1 * (a i0_fin * v i1_fin + a i1_fin * v i0_fin -
          P.coeff 1 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) -
          P.coeff 0 * a i2_fin * v i2_fin) +
        (T_0 - P.coeff 1 * T_2) *
          (a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin -
            P.coeff 2 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) -
            P.coeff 1 * a i2_fin * v i2_fin) := by
      dsimp [N_P, S_1, T_1, T_0, T_2, S_2]; ring
    linear_combination v i1_fin * hdr - h_id + S_1 * hc0_AV + T_1 * hc1_AV +
      (T_0 - P.coeff 1 * T_2) * hc2_AV
  have hdv0 : (d : ℤ) * v i0_fin = u j1_fin * T_0 + u j0_fin * S_0 := by
    apply mul_left_cancel₀ hr
    have h_id : N_P * v i0_fin =
        S_0 * (a i0_fin * v i0_fin - P.coeff 0 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin)) +
        T_0 * (a i0_fin * v i1_fin + a i1_fin * v i0_fin -
          P.coeff 1 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) -
          P.coeff 0 * a i2_fin * v i2_fin) +
        (- P.coeff 0 * T_2) *
          (a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin -
            P.coeff 2 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) -
            P.coeff 1 * a i2_fin * v i2_fin) := by
      dsimp [N_P, S_0, T_0, T_1, T_2, S_2]; ring
    linear_combination v i0_fin * hdr - h_id + S_0 * hc0_AV + T_0 * hc1_AV +
      (- P.coeff 0 * T_2) * hc2_AV
  have huS2 : (u j0_fin + u j1_fin * N) * S_2 = (d : ℤ) * (v i2_fin - u j1_fin * b i2_fin) := by
    linear_combination u j1_fin * hdb2 - hdv2
  have huS1 : (u j0_fin + u j1_fin * N) * S_1 = (d : ℤ) * (v i1_fin - u j1_fin * b i1_fin) := by
    linear_combination u j1_fin * hdb1 - hdv1
  have huS0 : (u j0_fin + u j1_fin * N) * S_0 = (d : ℤ) * (v i0_fin - u j1_fin * b i0_fin) := by
    linear_combination u j1_fin * hdb0 - hdv0
  have huT2 : (u j0_fin + u j1_fin * N) * T_2 = (d : ℤ) * (u j0_fin * b i2_fin + N * v i2_fin) := by
    linear_combination - u j0_fin * hdb2 - N * hdv2
  have huT1 : (u j0_fin + u j1_fin * N) * T_1 = (d : ℤ) * (u j0_fin * b i1_fin + N * v i1_fin) := by
    linear_combination - u j0_fin * hdb1 - N * hdv1
  have huT0 : (u j0_fin + u j1_fin * N) * T_0 = (d : ℤ) * (u j0_fin * b i0_fin + N * v i0_fin) := by
    linear_combination - u j0_fin * hdb0 - N * hdv0
  have hjac_12 : S_1 * T_2 - S_2 * T_1 = a i2_fin * N_P := by
    dsimp [S_1, T_2, S_2, T_1, N_P]; ring
  have hjac_02 : S_0 * T_2 - S_2 * T_0 = - (a i1_fin - P.coeff 2 * a i2_fin) * N_P := by
    dsimp [S_0, T_2, S_2, T_0, T_1, N_P]; ring
  have hjac_01 : S_0 * T_1 - S_1 * T_0 =
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * N_P := by
    dsimp [S_0, T_1, S_1, T_0, T_2, S_2, N_P]; ring
  have hcb_12 : (d : ℤ) * (b i1_fin * v i2_fin - b i2_fin * v i1_fin) =
      - r * a i2_fin * (u j0_fin + u j1_fin * N) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination ((d : ℤ) * b i1_fin) * hdv2 - ((d : ℤ) * b i2_fin) * hdv1 +
      (u j1_fin * T_2 + u j0_fin * S_2) * hdb1 - (u j1_fin * T_1 + u j0_fin * S_1) * hdb2 -
      (u j0_fin + u j1_fin * N) * hjac_12 + a i2_fin * (u j0_fin + u j1_fin * N) * hdr
  have hcb_02 : (d : ℤ) * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) =
      r * (a i1_fin - P.coeff 2 * a i2_fin) * (u j0_fin + u j1_fin * N) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination ((d : ℤ) * b i0_fin) * hdv2 - ((d : ℤ) * b i2_fin) * hdv0 +
      (u j1_fin * T_2 + u j0_fin * S_2) * hdb0 - (u j1_fin * T_0 + u j0_fin * S_0) * hdb2 -
      (u j0_fin + u j1_fin * N) * hjac_02 -
      (a i1_fin - P.coeff 2 * a i2_fin) * (u j0_fin + u j1_fin * N) * hdr
  have hcb_01 : (d : ℤ) * (b i0_fin * v i1_fin - b i1_fin * v i0_fin) =
      - r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) *
        (u j0_fin + u j1_fin * N) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination ((d : ℤ) * b i0_fin) * hdv1 - ((d : ℤ) * b i1_fin) * hdv0 +
      (u j1_fin * T_1 + u j0_fin * S_1) * hdb0 - (u j1_fin * T_0 + u j0_fin * S_0) * hdb1 -
      (u j0_fin + u j1_fin * N) * hjac_01 +
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) *
        (u j0_fin + u j1_fin * N) * hdr
  have haS1 : a i2_fin * S_1 - a i1_fin * S_2 = - F_P (a i1_fin) (a i2_fin) := by
    dsimp [S_1, T_2, S_2, F_P]; ring
  have hd_uΔ : (d : ℤ) * (u j1_fin * Δ_b - Δ_v) =
      (u j0_fin + u j1_fin * N) * F_P (a i1_fin) (a i2_fin) := by
    dsimp [Δ_b, Δ_v]
    linear_combination a i2_fin * huS1 - a i1_fin * huS2 - (u j0_fin + u j1_fin * N) * haS1
  have hFP_cb : F_P (a i1_fin) (a i2_fin) * (b i1_fin * v i2_fin - b i2_fin * v i1_fin) +
      r * a i2_fin * (u j1_fin * Δ_b - Δ_v) = 0 := by
    apply mul_left_cancel₀ hd_ne
    linear_combination F_P (a i1_fin) (a i2_fin) * hcb_12 + r * a i2_fin * hd_uΔ
  have hbv2 : u j0_fin * b i2_fin + N * v i2_fin =
      (v i1_fin - u j1_fin * b i1_fin) - P.coeff 2 * (v i2_fin - u j1_fin * b i2_fin) := by
    apply mul_left_cancel₀ hd_ne
    dsimp [S_1] at huS1
    linear_combination - huT2 + huS1 - P.coeff 2 * huS2
  have hbv1 : u j0_fin * b i1_fin + N * v i1_fin =
      (v i0_fin - u j1_fin * b i0_fin) - P.coeff 1 * (v i2_fin - u j1_fin * b i2_fin) := by
    apply mul_left_cancel₀ hd_ne
    dsimp [S_0] at huS0
    linear_combination - huT1 + huS0 - P.coeff 1 * huS2
  have hbv0 : u j0_fin * b i0_fin + N * v i0_fin = - P.coeff 0 * (v i2_fin - u j1_fin * b i2_fin) := by
    apply mul_left_cancel₀ hd_ne
    dsimp [T_0] at huT0
    linear_combination - huT0 - P.coeff 0 * huS2
  have hsyz_poly : (X - C N) * V - Γ * B = C (v i2_fin - u j1_fin * b i2_fin) * P := by
    have hc2 := congr_arg (C : ℤ → ℤ[X]) hbv2
    have hc1 := congr_arg (C : ℤ → ℤ[X]) hbv1
    have hc0 := congr_arg (C : ℤ → ℤ[X]) hbv0
    simp only [map_add, map_sub, map_mul, map_neg] at hc2 hc1 hc0 ⊢
    rw [hB_exp, hV_exp, hΓ_exp, hP_exp]
    linear_combination - X ^ 2 * hc2 - X * hc1 - hc0
  have hdVΓ : (d : ℤ) * V_Γ = N_Γ * S_2 := by
    dsimp [V_Γ, N_Γ]
    dsimp [S_1] at hdv1
    dsimp [S_0, T_0] at hdv0
    linear_combination u j0_fin ^ 2 * hdv2 - u j0_fin * u j1_fin * hdv1 + u j1_fin ^ 2 * hdv0
  have hres : N_Γ * (v i2_fin - u j1_fin * b i2_fin) = (u j0_fin + u j1_fin * N) * V_Γ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - N_Γ * huS2 - (u j0_fin + u j1_fin * N) * hdVΓ
  exact ⟨hdv2, hdv1, hdv0, huS2, huS1, huS0, huT2, huT1, huT0, hcb_12, hcb_02, hcb_01,
    hd_uΔ, hFP_cb, hsyz_poly, hbv2, hbv1, hbv0, hres, hdVΓ⟩

/-- **Unconditional Codimension-1 Cross-Product `(S, T) × v` and `2 × 2` Cramer Elimination (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]`, `d ≠ 0`, `r ≠ 0`, primal-dual pair `(a, b)`, and
codimension-1 multiplier `(u, v)` satisfying `A * V - C r * Γ = P * Q_AV`:
1. The 3D cross products `(S_0, S_1, S_2) × v` and `(T_0, T_1, T_2) × v` are `d, N, b`-free:
   `S_2 * v₁ - S_1 * v₂ = - r * a₂ * u₁`,
   `S_2 * v₀ - S_0 * v₂ = r * (a₁ - P.coeff 2 * a₂) * u₁`,
   `S_1 * v₀ - S_0 * v₁ = - r * (a₀ - P.coeff 1 * a₂ - P.coeff 2 * (a₁ - P.coeff 2 * a₂)) * u₁`,
   `T_2 * v₁ - T_1 * v₂ = r * a₂ * u₀`,
   `T_2 * v₀ - T_0 * v₂ = - r * (a₁ - P.coeff 2 * a₂) * u₀`, and
   `T_1 * v₀ - T_0 * v₁ = r * (a₀ - P.coeff 1 * a₂ - P.coeff 2 * (a₁ - P.coeff 2 * a₂)) * u₀`.
2. Unconditional `d, N, b`-free divisor equation for `(a, u, v)`:
   `Δ_v * S_2 + F_P(a₁, a₂) * v₂ = - r * a₂ ^ 2 * u₁` (`Δ_v = a₂ * v₁ - a₁ * v₂`).
3. Eliminating `u₀ + u₁ * N` via `Δ_{bv} = b₁ * v₂ - b₂ * v₁` yields the `d, N, u₀, a₀, a₁`-free
   Cramer equations for `(S_0, S_1, S_2)` and `(T_0, T_1, T_2)`:
   `Δ_{bv} * S_i = - r * a₂ * (v_i - u₁ * b_i)` and `Δ_{bv} * T_i = - r * a₂ * (u₀ * b_i + N * v_i)` (`i = 0, 1, 2`),
   the cross-product syzygies:
   `a₂ * (b₀ * v₂ - b₂ * v₀) + (a₁ - P.coeff 2 * a₂) * Δ_{bv} = 0` and
   `a₂ * (b₀ * v₁ - b₁ * v₀) - (a₀ - P.coeff 1 * a₂ - P.coeff 2 * (a₁ - P.coeff 2 * a₂)) * Δ_{bv} = 0`,
   and the resultant-determinant identity:
   `d * Δ_{bv} * V_Γ = - r * a₂ * N_Γ * (v₂ - u₁ * b₂)`. -/
lemma cubic_codim_one_cramer_and_cross_product_identities
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let Δ_v : ℤ := a i2_fin * v i1_fin - a i1_fin * v i2_fin
    let Δ_bv : ℤ := b i1_fin * v i2_fin - b i2_fin * v i1_fin
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_0 : ℤ := T_1 + P.coeff 1 * S_2
    let T_0 : ℤ := - P.coeff 0 * S_2
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    S_2 * v i1_fin - S_1 * v i2_fin = - r * a i2_fin * u j1_fin ∧
    S_2 * v i0_fin - S_0 * v i2_fin = r * (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin ∧
    S_1 * v i0_fin - S_0 * v i1_fin =
      - r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * u j1_fin ∧
    T_2 * v i1_fin - T_1 * v i2_fin = r * a i2_fin * u j0_fin ∧
    T_2 * v i0_fin - T_0 * v i2_fin = - r * (a i1_fin - P.coeff 2 * a i2_fin) * u j0_fin ∧
    T_1 * v i0_fin - T_0 * v i1_fin =
      r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * u j0_fin ∧
    Δ_v * S_2 + F_P (a i1_fin) (a i2_fin) * v i2_fin = - r * a i2_fin ^ 2 * u j1_fin ∧
    Δ_bv * S_2 = - r * a i2_fin * (v i2_fin - u j1_fin * b i2_fin) ∧
    Δ_bv * S_1 = - r * a i2_fin * (v i1_fin - u j1_fin * b i1_fin) ∧
    Δ_bv * S_0 = - r * a i2_fin * (v i0_fin - u j1_fin * b i0_fin) ∧
    Δ_bv * T_2 = - r * a i2_fin * (u j0_fin * b i2_fin + N * v i2_fin) ∧
    Δ_bv * T_1 = - r * a i2_fin * (u j0_fin * b i1_fin + N * v i1_fin) ∧
    Δ_bv * T_0 = - r * a i2_fin * (u j0_fin * b i0_fin + N * v i0_fin) ∧
    a i2_fin * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) +
      (a i1_fin - P.coeff 2 * a i2_fin) * Δ_bv = 0 ∧
    a i2_fin * (b i0_fin * v i1_fin - b i1_fin * v i0_fin) -
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * Δ_bv = 0 ∧
    (d : ℤ) * Δ_bv * V_Γ = - r * a i2_fin * N_Γ * (v i2_fin - u j1_fin * b i2_fin) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin Δ_v Δ_bv S_2 T_2 S_1 T_1 S_0 T_0 F_P N_Γ V_Γ hnorm_x hdb
  let N_P : ℤ := a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
    (P.coeff 2 ^ 2 - 2 * P.coeff 1) * a i0_fin ^ 2 * a i2_fin +
    P.coeff 1 * a i0_fin * a i1_fin ^ 2 -
    (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * a i0_fin * a i1_fin * a i2_fin +
    (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * a i0_fin * a i2_fin ^ 2 -
    P.coeff 0 * a i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * a i1_fin ^ 2 * a i2_fin -
    P.coeff 0 * P.coeff 1 * a i1_fin * a i2_fin ^ 2 + P.coeff 0 ^ 2 * a i2_fin ^ 3
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P := hun.1
  have hcb := cubic_unscaled_codim_one_cauchy_binet_and_resultant_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hdv2 : (d : ℤ) * v i2_fin = u j1_fin * T_2 + u j0_fin * S_2 := hcb.1
  have hdv1 : (d : ℤ) * v i1_fin = u j1_fin * T_1 + u j0_fin * S_1 := hcb.2.1
  have hdv0 : (d : ℤ) * v i0_fin = u j1_fin * T_0 + u j0_fin * S_0 := hcb.2.2.1
  have huS2 : (u j0_fin + u j1_fin * N) * S_2 = (d : ℤ) * (v i2_fin - u j1_fin * b i2_fin) :=
    hcb.2.2.2.1
  have huS1 : (u j0_fin + u j1_fin * N) * S_1 = (d : ℤ) * (v i1_fin - u j1_fin * b i1_fin) :=
    hcb.2.2.2.2.1
  have huS0 : (u j0_fin + u j1_fin * N) * S_0 = (d : ℤ) * (v i0_fin - u j1_fin * b i0_fin) :=
    hcb.2.2.2.2.2.1
  have huT2 : (u j0_fin + u j1_fin * N) * T_2 = (d : ℤ) * (u j0_fin * b i2_fin + N * v i2_fin) :=
    hcb.2.2.2.2.2.2.1
  have huT1 : (u j0_fin + u j1_fin * N) * T_1 = (d : ℤ) * (u j0_fin * b i1_fin + N * v i1_fin) :=
    hcb.2.2.2.2.2.2.2.1
  have huT0 : (u j0_fin + u j1_fin * N) * T_0 = (d : ℤ) * (u j0_fin * b i0_fin + N * v i0_fin) :=
    hcb.2.2.2.2.2.2.2.2.1
  have hcb_12 : (d : ℤ) * Δ_bv = - r * a i2_fin * (u j0_fin + u j1_fin * N) :=
    hcb.2.2.2.2.2.2.2.2.2.1
  have hcb_02 : (d : ℤ) * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) =
      r * (a i1_fin - P.coeff 2 * a i2_fin) * (u j0_fin + u j1_fin * N) :=
    hcb.2.2.2.2.2.2.2.2.2.2.1
  have hcb_01 : (d : ℤ) * (b i0_fin * v i1_fin - b i1_fin * v i0_fin) =
      - r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) *
        (u j0_fin + u j1_fin * N) :=
    hcb.2.2.2.2.2.2.2.2.2.2.2.1
  have hres : N_Γ * (v i2_fin - u j1_fin * b i2_fin) = (u j0_fin + u j1_fin * N) * V_Γ :=
    hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hjac_12 : S_1 * T_2 - S_2 * T_1 = a i2_fin * N_P := by
    dsimp [S_1, T_2, S_2, T_1, N_P]; ring
  have hjac_02 : S_0 * T_2 - S_2 * T_0 = - (a i1_fin - P.coeff 2 * a i2_fin) * N_P := by
    dsimp [S_0, T_2, S_2, T_0, T_1, N_P]; ring
  have hjac_01 : S_0 * T_1 - S_1 * T_0 =
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * N_P := by
    dsimp [S_0, T_1, S_1, T_0, T_2, S_2, N_P]; ring
  have hSv_12 : S_2 * v i1_fin - S_1 * v i2_fin = - r * a i2_fin * u j1_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_2 * hdv1 - S_1 * hdv2 - u j1_fin * hjac_12 + a i2_fin * u j1_fin * hdr
  have hSv_02 : S_2 * v i0_fin - S_0 * v i2_fin =
      r * (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_2 * hdv0 - S_0 * hdv2 - u j1_fin * hjac_02 -
      (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin * hdr
  have hSv_01 : S_1 * v i0_fin - S_0 * v i1_fin =
      - r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * u j1_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_1 * hdv0 - S_0 * hdv1 - u j1_fin * hjac_01 +
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * u j1_fin * hdr
  have hTv_12 : T_2 * v i1_fin - T_1 * v i2_fin = r * a i2_fin * u j0_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination T_2 * hdv1 - T_1 * hdv2 + u j0_fin * hjac_12 - a i2_fin * u j0_fin * hdr
  have hTv_02 : T_2 * v i0_fin - T_0 * v i2_fin =
      - r * (a i1_fin - P.coeff 2 * a i2_fin) * u j0_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination T_2 * hdv0 - T_0 * hdv2 + u j0_fin * hjac_02 +
      (a i1_fin - P.coeff 2 * a i2_fin) * u j0_fin * hdr
  have hTv_01 : T_1 * v i0_fin - T_0 * v i1_fin =
      r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * u j0_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination T_1 * hdv0 - T_0 * hdv1 + u j0_fin * hjac_01 -
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * u j0_fin * hdr
  have haS1 : a i2_fin * S_1 - a i1_fin * S_2 = - F_P (a i1_fin) (a i2_fin) := by
    dsimp [S_1, T_2, S_2, F_P]; ring
  have hdiv_v : Δ_v * S_2 + F_P (a i1_fin) (a i2_fin) * v i2_fin =
      - r * a i2_fin ^ 2 * u j1_fin := by
    dsimp [Δ_v]
    linear_combination a i2_fin * hSv_12 - v i2_fin * haS1
  have hcr_S2 : Δ_bv * S_2 = - r * a i2_fin * (v i2_fin - u j1_fin * b i2_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_2 * hcb_12 - r * a i2_fin * huS2
  have hcr_S1 : Δ_bv * S_1 = - r * a i2_fin * (v i1_fin - u j1_fin * b i1_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_1 * hcb_12 - r * a i2_fin * huS1
  have hcr_S0 : Δ_bv * S_0 = - r * a i2_fin * (v i0_fin - u j1_fin * b i0_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination S_0 * hcb_12 - r * a i2_fin * huS0
  have hcr_T2 : Δ_bv * T_2 = - r * a i2_fin * (u j0_fin * b i2_fin + N * v i2_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination T_2 * hcb_12 - r * a i2_fin * huT2
  have hcr_T1 : Δ_bv * T_1 = - r * a i2_fin * (u j0_fin * b i1_fin + N * v i1_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination T_1 * hcb_12 - r * a i2_fin * huT1
  have hcr_T0 : Δ_bv * T_0 = - r * a i2_fin * (u j0_fin * b i0_fin + N * v i0_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination T_0 * hcb_12 - r * a i2_fin * huT0
  have hsyz_02 : a i2_fin * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) +
      (a i1_fin - P.coeff 2 * a i2_fin) * Δ_bv = 0 := by
    apply mul_left_cancel₀ hd_ne
    linear_combination a i2_fin * hcb_02 + (a i1_fin - P.coeff 2 * a i2_fin) * hcb_12
  have hsyz_01 : a i2_fin * (b i0_fin * v i1_fin - b i1_fin * v i0_fin) -
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * Δ_bv = 0 := by
    apply mul_left_cancel₀ hd_ne
    linear_combination a i2_fin * hcb_01 -
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * hcb_12
  have hd_Δbv_VΓ : (d : ℤ) * Δ_bv * V_Γ = - r * a i2_fin * N_Γ * (v i2_fin - u j1_fin * b i2_fin) := by
    linear_combination V_Γ * hcb_12 + r * a i2_fin * hres
  exact ⟨hSv_12, hSv_02, hSv_01, hTv_12, hTv_02, hTv_01, hdiv_v, hcr_S2, hcr_S1, hcr_S0,
    hcr_T2, hcr_T1, hcr_T0, hsyz_02, hsyz_01, hd_Δbv_VΓ⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Codimension-1 `2 × 2` Cramer Elimination, Dual Quadratic Cofactor `S_{2,V}`, and Norm Factorization (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]`, `d ≠ 0`, `r ≠ 0`, primal-dual pair `(a, b)`, and
codimension-1 multiplier `(u, v)` satisfying `A * V - C r * Γ = P * Q_AV`, let
`Δ_v = a₂ * v₁ - a₁ * v₂`. Without assuming `Δ_v ≠ 0` or `u₁ ≠ 0`:
1. `a₀ * v₀ - r * u₀ = P.coeff 0 * (a₂ * v₁ + a₁ * v₂ - P.coeff 2 * a₂ * v₂)`,
   `a₀ * v₁ + a₁ * v₀ - r * u₁ = P.coeff 1 * (a₂ * v₁ + a₁ * v₂ - P.coeff 2 * a₂ * v₂) + P.coeff 0 * a₂ * v₂`,
   and `a₀ * v₂ + a₁ * v₁ + a₂ * v₀ = P.coeff 2 * (a₂ * v₁ + a₁ * v₂ - P.coeff 2 * a₂ * v₂) + P.coeff 1 * a₂ * v₂`.
2. `2 × 2` Cramer elimination of `(a₀, v₀)` in terms of `(a₁, a₂, v₁, v₂, r * u₁)` (independent of `u₀, d, N, b`):
   `Δ_v * a₀ = v₁ * (a₁ ^ 2 - P.coeff 2 * a₁ * a₂ + P.coeff 1 * a₂ ^ 2) - v₂ * (P.coeff 2 * a₁ ^ 2 - P.coeff 2 ^ 2 * a₁ * a₂ + (P.coeff 1 * P.coeff 2 - P.coeff 0) * a₂ ^ 2) + r * u₁ * a₂`
   and `Δ_v * v₀ = - a₁ * (v₁ ^ 2 - P.coeff 2 * v₁ * v₂ + P.coeff 1 * v₂ ^ 2) + a₂ * (P.coeff 2 * v₁ ^ 2 - P.coeff 2 ^ 2 * v₁ * v₂ + (P.coeff 1 * P.coeff 2 - P.coeff 0) * v₂ ^ 2) - r * u₁ * v₂`.
3. `Δ_v * (a₀ * v₂ - a₂ * v₀) = G_P(a₁, a₂, v₁, v₂) + P.coeff 2 * Δ_v ^ 2 + 2 * r * u₁ * a₂ * v₂`.
4. `Δ_v * S_1 = - F_P(a₁, a₂) * v₁ - r * u₁ * a₁ * a₂`, `Δ_v * S_2 = - F_P(a₁, a₂) * v₂ - r * u₁ * a₂ ^ 2`,
   `Δ_v * S_1_V = F_P(v₁, v₂) * a₁ + r * u₁ * v₁ * v₂`, `Δ_v * S_2_V = F_P(v₁, v₂) * a₂ + r * u₁ * v₂ ^ 2`.
5. `r * Δ_v ^ 2 * (u₀ + P.coeff 2 * u₁) + F_P(a₁, a₂) * F_P(v₁, v₂) + r * u₁ * G_P(a₁, a₂, v₁, v₂) + r ^ 2 * u₁ ^ 2 * a₂ * v₂ = 0`.
6. `Δ_v ^ 3 * (d : ℤ) * r = F_P(a₁, a₂) ^ 2 * F_P(v₁, v₂) + r * u₁ * a₂ * F_P(a₁, a₂) * DF_P(v₁, v₂, a₁, a₂) + r ^ 2 * u₁ ^ 2 * a₂ ^ 2 * DF_P(a₁, a₂, v₁, v₂) + r ^ 3 * u₁ ^ 3 * a₂ ^ 3`
   and `Δ_v ^ 3 * N_P(v₀, v₁, v₂) = - (F_P(v₁, v₂) ^ 2 * F_P(a₁, a₂) + r * u₁ * v₂ * F_P(v₁, v₂) * DF_P(a₁, a₂, v₁, v₂) + r ^ 2 * u₁ ^ 2 * v₂ ^ 2 * DF_P(v₁, v₂, a₁, a₂) + r ^ 3 * u₁ ^ 3 * v₂ ^ 3)`.
7. Unconditional dual cofactor, quadratic evaluation, and norm identities:
   `(d : ℤ) * S_2_V = r * A_Γ`,
   `S_2 * S_2_V = r * (u₀ * a₂ * v₂ - u₁ * (a₂ * v₁ + a₁ * v₂ - P.coeff 2 * a₂ * v₂))`,
   `a₂ * A_Γ + u₁ ^ 2 * S_2 = u₀ ^ 2 * a₂ ^ 2 - u₀ * u₁ * a₁ * a₂ + u₁ ^ 2 * (a₁ ^ 2 - P.coeff 2 * a₁ * a₂ + P.coeff 1 * a₂ ^ 2)`,
   `v₂ * V_Γ + u₁ ^ 2 * S_2_V = u₀ ^ 2 * v₂ ^ 2 - u₀ * u₁ * v₁ * v₂ + u₁ ^ 2 * (v₁ ^ 2 - P.coeff 2 * v₁ * v₂ + P.coeff 1 * v₂ ^ 2)`,
   `(d : ℤ) * N_P(v₀, v₁, v₂) = r ^ 2 * N_Γ`, and
   `N_P(a₀, a₁, a₂) * N_P(v₀, v₁, v₂) = r ^ 3 * N_Γ`. -/
lemma cubic_codim_one_two_by_two_cramer_and_norm_elimination
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let Δ_v : ℤ := a i2_fin * v i1_fin - a i1_fin * v i2_fin
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let DF_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      v1 * (3 * u1 ^ 2 - 4 * P.coeff 2 * u1 * u2 + (P.coeff 2 ^ 2 + P.coeff 1) * u2 ^ 2) +
      v2 * (- 2 * P.coeff 2 * u1 ^ 2 + 2 * (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 -
        3 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2)
    let G_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      u1 * v1 * (u2 * v1 + u1 * v2) -
      2 * P.coeff 2 * (u1 ^ 2 * v2 ^ 2 + u2 ^ 2 * v1 ^ 2) +
      (P.coeff 2 ^ 2 + P.coeff 1) * u2 * v2 * (u2 * v1 + u1 * v2) -
      2 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2 * v2 ^ 2
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let A_Γ : ℤ := u j0_fin ^ 2 * a i2_fin - u j0_fin * u j1_fin * a i1_fin +
      u j1_fin ^ 2 * a i0_fin
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    a i0_fin * v i0_fin - r * u j0_fin =
      P.coeff 0 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) ∧
    a i0_fin * v i1_fin + a i1_fin * v i0_fin - r * u j1_fin =
      P.coeff 1 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) +
        P.coeff 0 * a i2_fin * v i2_fin ∧
    a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin =
      P.coeff 2 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) +
        P.coeff 1 * a i2_fin * v i2_fin ∧
    Δ_v * a i0_fin =
      v i1_fin * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) -
        v i2_fin * (P.coeff 2 * a i1_fin ^ 2 - P.coeff 2 ^ 2 * a i1_fin * a i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2) + r * u j1_fin * a i2_fin ∧
    Δ_v * v i0_fin =
      - a i1_fin * (v i1_fin ^ 2 - P.coeff 2 * v i1_fin * v i2_fin + P.coeff 1 * v i2_fin ^ 2) +
        a i2_fin * (P.coeff 2 * v i1_fin ^ 2 - P.coeff 2 ^ 2 * v i1_fin * v i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * v i2_fin ^ 2) - r * u j1_fin * v i2_fin ∧
    Δ_v * (a i0_fin * v i2_fin - a i2_fin * v i0_fin) =
      G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) + P.coeff 2 * Δ_v ^ 2 +
        2 * r * u j1_fin * a i2_fin * v i2_fin ∧
    Δ_v * S_1 = - F_P (a i1_fin) (a i2_fin) * v i1_fin - r * u j1_fin * a i1_fin * a i2_fin ∧
    Δ_v * S_2 = - F_P (a i1_fin) (a i2_fin) * v i2_fin - r * u j1_fin * a i2_fin ^ 2 ∧
    Δ_v * S_1_V = F_P (v i1_fin) (v i2_fin) * a i1_fin + r * u j1_fin * v i1_fin * v i2_fin ∧
    Δ_v * S_2_V = F_P (v i1_fin) (v i2_fin) * a i2_fin + r * u j1_fin * v i2_fin ^ 2 ∧
    r * Δ_v ^ 2 * (u j0_fin + P.coeff 2 * u j1_fin) +
      F_P (a i1_fin) (a i2_fin) * F_P (v i1_fin) (v i2_fin) +
      r * u j1_fin * G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) +
      r ^ 2 * u j1_fin ^ 2 * a i2_fin * v i2_fin = 0 ∧
    Δ_v ^ 3 * (d : ℤ) * r =
      F_P (a i1_fin) (a i2_fin) ^ 2 * F_P (v i1_fin) (v i2_fin) +
        r * u j1_fin * a i2_fin * F_P (a i1_fin) (a i2_fin) * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 2 * u j1_fin ^ 2 * a i2_fin ^ 2 * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) +
        r ^ 3 * u j1_fin ^ 3 * a i2_fin ^ 3 ∧
    Δ_v ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) =
      - (F_P (v i1_fin) (v i2_fin) ^ 2 * F_P (a i1_fin) (a i2_fin) +
        r * u j1_fin * v i2_fin * F_P (v i1_fin) (v i2_fin) * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) +
        r ^ 2 * u j1_fin ^ 2 * v i2_fin ^ 2 * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 3 * u j1_fin ^ 3 * v i2_fin ^ 3) ∧
    (d : ℤ) * S_2_V = r * A_Γ ∧
    N_Γ * S_2 * S_2_V = r * A_Γ * V_Γ ∧
    a i2_fin * A_Γ + u j1_fin ^ 2 * S_2 =
      u j0_fin ^ 2 * a i2_fin ^ 2 - u j0_fin * u j1_fin * a i1_fin * a i2_fin +
        u j1_fin ^ 2 * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) ∧
    v i2_fin * V_Γ + u j1_fin ^ 2 * S_2_V =
      u j0_fin ^ 2 * v i2_fin ^ 2 - u j0_fin * u j1_fin * v i1_fin * v i2_fin +
        u j1_fin ^ 2 * (v i1_fin ^ 2 - P.coeff 2 * v i1_fin * v i2_fin + P.coeff 1 * v i2_fin ^ 2) ∧
    (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ ∧
    N_P (a i0_fin) (a i1_fin) (a i2_fin) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 3 * N_Γ := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin Δ_v S_2 T_2 S_1 S_2_V T_2_V S_1_V F_P DF_P G_P N_P N_Γ A_Γ V_Γ hnorm_x hdb
  let A : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
  let V : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
  let Γ : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
  let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
    a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
  let S_0 : ℤ := T_1 + P.coeff 1 * S_2
  let T_0 : ℤ := - P.coeff 0 * S_2
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hcb := cubic_unscaled_codim_one_cauchy_binet_and_resultant_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hdv2 : (d : ℤ) * v i2_fin = u j1_fin * T_2 + u j0_fin * S_2 := hcb.1
  have hdv1 : (d : ℤ) * v i1_fin = u j1_fin * T_1 + u j0_fin * S_1 := hcb.2.1
  have hdv0 : (d : ℤ) * v i0_fin = u j1_fin * T_0 + u j0_fin * S_0 := hcb.2.2.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let e : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he0 : e 0 = i0_fin := by ext; rfl
  have he1 : e 1 = i1_fin := by ext; rfl
  have he2 : e 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ[X],
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hdim2 : P.natDegree - 1 = 2 := by omega
  let e2 : Fin 2 ≃ Fin (P.natDegree - 1) := finCongr hdim2.symm
  have he2_0 : e2 0 = j0_fin := by ext; rfl
  have he2_1 : e2 1 = j1_fin := by ext; rfl
  have hsum2 : ∀ f : Fin (P.natDegree - 1) → ℤ[X],
      ∑ j : Fin (P.natDegree - 1), f j = f j0_fin + f j1_fin := by
    intro f
    rw [← Equiv.sum_comp e2 f, Fin.sum_univ_two, he2_0, he2_1]
  have hA_exp : A = C (a i0_fin) + C (a i1_fin) * X + C (a i2_fin) * X ^ 2 := by
    dsimp [A]; rw [hsum3]
    change C (a i0_fin) * X ^ 0 + C (a i1_fin) * X ^ 1 + C (a i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hV_exp : V = C (v i0_fin) + C (v i1_fin) * X + C (v i2_fin) * X ^ 2 := by
    dsimp [V]; rw [hsum3]
    change C (v i0_fin) * X ^ 0 + C (v i1_fin) * X ^ 1 + C (v i2_fin) * X ^ 2 = _
    rw [pow_zero, mul_one, pow_one]
  have hΓ_exp : Γ = C (u j0_fin) + C (u j1_fin) * X := by
    dsimp [Γ]; rw [hsum2]
    change C (u j0_fin) * X ^ 0 + C (u j1_fin) * X ^ 1 = _
    rw [pow_zero, mul_one, pow_one]
  have hP_exp : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 + X ^ 3 := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp
    · rcases eq_or_lt_of_le hk with rfl | hk'
      · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
        simp [hlead]
      · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  let q0 : ℤ := a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin
  let q1 : ℤ := a i2_fin * v i2_fin
  let c0 : ℤ := a i0_fin * v i0_fin - r * u j0_fin - P.coeff 0 * q0
  let c1 : ℤ := a i0_fin * v i1_fin + a i1_fin * v i0_fin - r * u j1_fin - P.coeff 1 * q0 - P.coeff 0 * q1
  let c2 : ℤ := a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin - P.coeff 2 * q0 - P.coeff 1 * q1
  have hdiv_AV : A * V - C r * Γ = P * (C q0 + C q1 * X) + (C c0 + C c1 * X + C c2 * X ^ 2) := by
    rw [hA_exp, hV_exp, hΓ_exp, hP_exp]
    dsimp [q0, q1, c0, c1, c2]
    simp only [map_add, map_sub, map_mul]
    ring
  have hP_diff : P * (Q_AV - (C q0 + C q1 * X)) = C c0 + C c1 * X + C c2 * X ^ 2 := by
    have hQ_AV' : A * V - C r * Γ = P * Q_AV := hQ_AV
    linear_combination - hQ_AV' + hdiv_AV
  have hdeg_R : (C c0 + C c1 * X + C c2 * X ^ 2).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hQ_diff : Q_AV - (C q0 + C q1 * X) = 0 := by
    by_contra hne
    have hmul := hmonic.natDegree_mul' hne
    have hdeg_P_diff : (P * (Q_AV - (C q0 + C q1 * X))).natDegree ≤ 2 := by
      rw [hP_diff]; exact hdeg_R
    rw [hmul, hdeg3] at hdeg_P_diff
    omega
  have hR_zero : C c0 + C c1 * X + C c2 * X ^ 2 = 0 := by
    rw [← hP_diff, hQ_diff, mul_zero]
  have hc0_AV : a i0_fin * v i0_fin - r * u j0_fin =
      P.coeff 0 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) := by
    have hc0 := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) hR_zero
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc0
    norm_num at hc0
    dsimp [c0, q0] at hc0
    linarith
  have hc1_AV : a i0_fin * v i1_fin + a i1_fin * v i0_fin - r * u j1_fin =
      P.coeff 1 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) +
        P.coeff 0 * a i2_fin * v i2_fin := by
    have hc1 := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) hR_zero
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc1
    norm_num at hc1
    dsimp [c1, q0, q1] at hc1
    linarith
  have hc2_AV : a i0_fin * v i2_fin + a i1_fin * v i1_fin + a i2_fin * v i0_fin =
      P.coeff 2 * (a i2_fin * v i1_fin + a i1_fin * v i2_fin - P.coeff 2 * a i2_fin * v i2_fin) +
        P.coeff 1 * a i2_fin * v i2_fin := by
    have hc2 := congr_arg (fun p : ℤ[X] ↦ p.coeff 2) hR_zero
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc2
    norm_num at hc2
    dsimp [c2, q0, q1] at hc2
    linarith
  have h4 : Δ_v * a i0_fin =
      v i1_fin * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) -
        v i2_fin * (P.coeff 2 * a i1_fin ^ 2 - P.coeff 2 ^ 2 * a i1_fin * a i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2) + r * u j1_fin * a i2_fin := by
    dsimp [Δ_v]
    linear_combination a i2_fin * hc1_AV - a i1_fin * hc2_AV
  have h5 : Δ_v * v i0_fin =
      - a i1_fin * (v i1_fin ^ 2 - P.coeff 2 * v i1_fin * v i2_fin + P.coeff 1 * v i2_fin ^ 2) +
        a i2_fin * (P.coeff 2 * v i1_fin ^ 2 - P.coeff 2 ^ 2 * v i1_fin * v i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * v i2_fin ^ 2) - r * u j1_fin * v i2_fin := by
    dsimp [Δ_v]
    linear_combination v i1_fin * hc2_AV - v i2_fin * hc1_AV
  have h6 : Δ_v * (a i0_fin * v i2_fin - a i2_fin * v i0_fin) =
      G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) + P.coeff 2 * Δ_v ^ 2 +
        2 * r * u j1_fin * a i2_fin * v i2_fin := by
    dsimp [Δ_v, G_P] at h4 h5 ⊢
    linear_combination v i2_fin * h4 - a i2_fin * h5
  have h7 : Δ_v * S_1 = - F_P (a i1_fin) (a i2_fin) * v i1_fin - r * u j1_fin * a i1_fin * a i2_fin := by
    dsimp [S_1, T_2, S_2, Δ_v, F_P] at h4 ⊢
    linear_combination - a i1_fin * h4
  have h8 : Δ_v * S_2 = - F_P (a i1_fin) (a i2_fin) * v i2_fin - r * u j1_fin * a i2_fin ^ 2 := by
    dsimp [S_2, Δ_v, F_P] at h4 ⊢
    linear_combination - a i2_fin * h4
  have h9 : Δ_v * S_1_V = F_P (v i1_fin) (v i2_fin) * a i1_fin + r * u j1_fin * v i1_fin * v i2_fin := by
    dsimp [S_1_V, T_2_V, S_2_V, Δ_v, F_P] at h5 ⊢
    linear_combination - v i1_fin * h5
  have h10 : Δ_v * S_2_V = F_P (v i1_fin) (v i2_fin) * a i2_fin + r * u j1_fin * v i2_fin ^ 2 := by
    dsimp [S_2_V, Δ_v, F_P] at h5 ⊢
    linear_combination - v i2_fin * h5
  have h11 : r * Δ_v ^ 2 * (u j0_fin + P.coeff 2 * u j1_fin) +
      F_P (a i1_fin) (a i2_fin) * F_P (v i1_fin) (v i2_fin) +
      r * u j1_fin * G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) +
      r ^ 2 * u j1_fin ^ 2 * a i2_fin * v i2_fin = 0 := by
    have h11_id : r * Δ_v ^ 2 * (u j0_fin + P.coeff 2 * u j1_fin) =
        - Δ_v ^ 2 * (a i0_fin * v i0_fin - r * u j0_fin) + (Δ_v * a i0_fin) * (Δ_v * v i0_fin) +
          r * Δ_v ^ 2 * P.coeff 2 * u j1_fin := by ring
    rw [h11_id, hc0_AV, h4, h5]
    dsimp [F_P, G_P, Δ_v]; ring
  have h12 : Δ_v ^ 3 * (d : ℤ) * r =
      F_P (a i1_fin) (a i2_fin) ^ 2 * F_P (v i1_fin) (v i2_fin) +
        r * u j1_fin * a i2_fin * F_P (a i1_fin) (a i2_fin) * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 2 * u j1_fin ^ 2 * a i2_fin ^ 2 * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) +
        r ^ 3 * u j1_fin ^ 3 * a i2_fin ^ 3 := by
    have h12_lhs : Δ_v ^ 3 * ((d : ℤ) * r) = N_P (Δ_v * a i0_fin) (Δ_v * a i1_fin) (Δ_v * a i2_fin) := by
      rw [hdr]; dsimp [N_P]; ring
    rw [mul_assoc, h12_lhs, h4]
    dsimp [N_P, F_P, DF_P, Δ_v]; ring
  have h13 : Δ_v ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) =
      - (F_P (v i1_fin) (v i2_fin) ^ 2 * F_P (a i1_fin) (a i2_fin) +
        r * u j1_fin * v i2_fin * F_P (v i1_fin) (v i2_fin) * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) +
        r ^ 2 * u j1_fin ^ 2 * v i2_fin ^ 2 * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) +
        r ^ 3 * u j1_fin ^ 3 * v i2_fin ^ 3) := by
    have h13_lhs : Δ_v ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) =
        N_P (Δ_v * v i0_fin) (Δ_v * v i1_fin) (Δ_v * v i2_fin) := by
      dsimp [N_P]; ring
    rw [h13_lhs, h5]
    dsimp [N_P, F_P, DF_P, Δ_v]; ring
  have h14_aux : (u j1_fin * T_1 + u j0_fin * S_1) *
      ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2)) -
      (u j1_fin * T_2 + u j0_fin * S_2) *
      ((u j1_fin * T_0 + u j0_fin * S_0) - P.coeff 1 * (u j1_fin * T_2 + u j0_fin * S_2)) =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * A_Γ := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, A_Γ]; ring
  have h14 : (d : ℤ) * S_2_V = r * A_Γ := by
    apply mul_left_cancel₀ hd_ne
    have hS2V : (d : ℤ) * ((d : ℤ) * S_2_V) =
        ((d : ℤ) * v i1_fin) * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin)) -
        ((d : ℤ) * v i2_fin) * (((d : ℤ) * v i0_fin) - P.coeff 1 * ((d : ℤ) * v i2_fin)) := by
      dsimp [S_2_V]; ring
    rw [hS2V, hdv0, hdv1, hdv2, h14_aux, ← hdr]
    ring
  have h15 : N_Γ * S_2 * S_2_V = r * A_Γ * V_Γ := by
    have hdVΓ : (d : ℤ) * V_Γ = N_Γ * S_2 :=
      hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * S_2 * h14 - r * A_Γ * hdVΓ
  have h16 : a i2_fin * A_Γ + u j1_fin ^ 2 * S_2 =
      u j0_fin ^ 2 * a i2_fin ^ 2 - u j0_fin * u j1_fin * a i1_fin * a i2_fin +
        u j1_fin ^ 2 * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) := by
    dsimp [A_Γ, S_2]; ring
  have h17 : v i2_fin * V_Γ + u j1_fin ^ 2 * S_2_V =
      u j0_fin ^ 2 * v i2_fin ^ 2 - u j0_fin * u j1_fin * v i1_fin * v i2_fin +
        u j1_fin ^ 2 * (v i1_fin ^ 2 - P.coeff 2 * v i1_fin * v i2_fin + P.coeff 1 * v i2_fin ^ 2) := by
    dsimp [V_Γ, S_2_V]; ring
  have h18_aux : N_P (u j1_fin * T_0 + u j0_fin * S_0)
      (u j1_fin * T_1 + u j0_fin * S_1) (u j1_fin * T_2 + u j0_fin * S_2) =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) ^ 2 * N_Γ := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, N_Γ]; ring
  have h18 : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ := by
    have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
    apply mul_left_cancel₀ hd2_ne
    have hNPv : (d : ℤ) ^ 2 * ((d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin)) =
        N_P ((d : ℤ) * v i0_fin) ((d : ℤ) * v i1_fin) ((d : ℤ) * v i2_fin) := by
      dsimp [N_P]; ring
    rw [hNPv, hdv0, hdv1, hdv2, h18_aux, ← hdr]
    ring
  have h19 : N_P (a i0_fin) (a i1_fin) (a i2_fin) * N_P (v i0_fin) (v i1_fin) (v i2_fin) =
      r ^ 3 * N_Γ := by
    linear_combination - N_P (v i0_fin) (v i1_fin) (v i2_fin) * hdr + r * h18
  exact ⟨hc0_AV, hc1_AV, hc2_AV, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19⟩

/-- **Unconditional Codimension-1 Leading-Coordinate Uniqueness Theorem (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), when `r ≠ 0` and
`Δ_v = a₂ * v₁ - a₁ * v₂ ≠ 0`, the tuple `(r, u₁, a₁, a₂, v₁, v₂)` uniquely determines
all coordinates of `a`, `v`, and `u` (including `a₀`, `v₀`, and `u₀`), the divisor `d`,
and the quotient polynomial `Q_AV`! -/
theorem unique_of_cubic_codim_one_leading_coords
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r : ℤ) (hr : r ≠ 0)
    (a₁ b₁ v₁ a₂ b₂ v₂ : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q₁ Q₂ : ℤ[X])
    (hQ₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₁ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q₁)
    (hQ₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₂ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hu1 : u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩)
    (ha1 : a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)
    (ha2 : a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩)
    (hv1 : v₁ ⟨1, by omega⟩ = v₂ ⟨1, by omega⟩)
    (hv2 : v₁ ⟨2, by omega⟩ = v₂ ⟨2, by omega⟩)
    (hΔ_v : a₁ ⟨2, by omega⟩ * v₁ ⟨1, by omega⟩ - a₁ ⟨1, by omega⟩ * v₁ ⟨2, by omega⟩ ≠ 0) :
    a₁ = a₂ ∧ v₁ = v₂ ∧ u₁ = u₂ ∧ d₁ = d₂ ∧ Q₁ = Q₂ := by
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v₁ u₁ Q₁ hQ₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a₂ b₂ v₂ u₂ Q₂ hQ₂ hnorm₂ hdb₂
  let Δ₁ : ℤ := a₁ i2_fin * v₁ i1_fin - a₁ i1_fin * v₁ i2_fin
  let Δ₂ : ℤ := a₂ i2_fin * v₂ i1_fin - a₂ i1_fin * v₂ i2_fin
  have hΔ_eq : Δ₁ = Δ₂ := by
    dsimp [Δ₁, Δ₂, i1_fin, i2_fin]
    rw [ha1, ha2, hv1, hv2]
  have ha0_1 : Δ₁ * a₁ i0_fin =
      v₁ i1_fin * (a₁ i1_fin ^ 2 - P.coeff 2 * a₁ i1_fin * a₁ i2_fin + P.coeff 1 * a₁ i2_fin ^ 2) -
        v₁ i2_fin * (P.coeff 2 * a₁ i1_fin ^ 2 - P.coeff 2 ^ 2 * a₁ i1_fin * a₁ i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a₁ i2_fin ^ 2) + r * u₁ j1_fin * a₁ i2_fin :=
    hcr₁.2.2.2.1
  have ha0_2 : Δ₂ * a₂ i0_fin =
      v₂ i1_fin * (a₂ i1_fin ^ 2 - P.coeff 2 * a₂ i1_fin * a₂ i2_fin + P.coeff 1 * a₂ i2_fin ^ 2) -
        v₂ i2_fin * (P.coeff 2 * a₂ i1_fin ^ 2 - P.coeff 2 ^ 2 * a₂ i1_fin * a₂ i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a₂ i2_fin ^ 2) + r * u₂ j1_fin * a₂ i2_fin :=
    hcr₂.2.2.2.1
  have ha0 : a₁ i0_fin = a₂ i0_fin := by
    apply mul_left_cancel₀ hΔ_v
    change Δ₁ * a₁ i0_fin = Δ₁ * a₂ i0_fin
    rw [ha0_1, hΔ_eq, ha0_2]
    dsimp [i1_fin, i2_fin, j1_fin]
    rw [ha1, ha2, hv1, hv2, hu1]
  have hv0_1 : Δ₁ * v₁ i0_fin =
      - a₁ i1_fin * (v₁ i1_fin ^ 2 - P.coeff 2 * v₁ i1_fin * v₁ i2_fin + P.coeff 1 * v₁ i2_fin ^ 2) +
        a₁ i2_fin * (P.coeff 2 * v₁ i1_fin ^ 2 - P.coeff 2 ^ 2 * v₁ i1_fin * v₁ i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * v₁ i2_fin ^ 2) - r * u₁ j1_fin * v₁ i2_fin :=
    hcr₁.2.2.2.2.1
  have hv0_2 : Δ₂ * v₂ i0_fin =
      - a₂ i1_fin * (v₂ i1_fin ^ 2 - P.coeff 2 * v₂ i1_fin * v₂ i2_fin + P.coeff 1 * v₂ i2_fin ^ 2) +
        a₂ i2_fin * (P.coeff 2 * v₂ i1_fin ^ 2 - P.coeff 2 ^ 2 * v₂ i1_fin * v₂ i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * v₂ i2_fin ^ 2) - r * u₂ j1_fin * v₂ i2_fin :=
    hcr₂.2.2.2.2.1
  have hv0 : v₁ i0_fin = v₂ i0_fin := by
    apply mul_left_cancel₀ hΔ_v
    change Δ₁ * v₁ i0_fin = Δ₁ * v₂ i0_fin
    rw [hv0_1, hΔ_eq, hv0_2]
    dsimp [i1_fin, i2_fin, j1_fin]
    rw [ha1, ha2, hv1, hv2, hu1]
  have ha_eq : a₁ = a₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact ha0
    · exact ha1
    · exact ha2
  have hv_eq : v₁ = v₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact hv0
    · exact hv1
    · exact hv2
  have hc0_1 : a₁ i0_fin * v₁ i0_fin - r * u₁ j0_fin =
      P.coeff 0 * (a₁ i2_fin * v₁ i1_fin + a₁ i1_fin * v₁ i2_fin - P.coeff 2 * a₁ i2_fin * v₁ i2_fin) :=
    hcr₁.1
  have hc0_2 : a₂ i0_fin * v₂ i0_fin - r * u₂ j0_fin =
      P.coeff 0 * (a₂ i2_fin * v₂ i1_fin + a₂ i1_fin * v₂ i2_fin - P.coeff 2 * a₂ i2_fin * v₂ i2_fin) :=
    hcr₂.1
  have hu0 : u₁ j0_fin = u₂ j0_fin := by
    apply mul_left_cancel₀ hr
    rw [ha_eq, hv_eq] at hc0_1
    linarith
  have hu_eq : u₁ = u₂ := by
    ext ⟨k, hk⟩
    have hk2 : k < 2 := by omega
    interval_cases k
    · exact hu0
    · exact hu1
  have hd_eq : d₁ = d₂ := by
    have hnorm_eq : (d₁ : ℤ) * r = (d₂ : ℤ) * r := by
      rw [← hnorm₁, ← hnorm₂, ha_eq]
    have hd_z : (d₁ : ℤ) = (d₂ : ℤ) := mul_right_cancel₀ hr hnorm_eq
    exact Nat.cast_injective hd_z
  have hQ_eq : Q₁ = Q₂ := by
    have hPQ : P * Q₁ = P * Q₂ := by
      rw [← hQ₁, ← hQ₂, ha_eq, hv_eq, hu_eq]
    exact mul_left_cancel₀ hmonic.ne_zero hPQ
  exact ⟨ha_eq, hv_eq, hu_eq, hd_eq, hQ_eq⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Codimension-1 Dual Adjugate, Cofactor Determinant, and Divisor-Multiplier Linear System (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]`, `d ≠ 0`, `r ≠ 0`, primal-dual pair `(a, b)`, and
codimension-1 multiplier `(u, v)` satisfying `A * V - C r * Γ = P * Q_AV`, let
`Δ_v = a₂ * v₁ - a₁ * v₂`. Without assuming `Δ_v ≠ 0` or `u₁ ≠ 0`:
1. The dual adjugate columns `(S_{0,V}, S_{1,V}, S_{2,V})` and `(T_{0,V}, T_{1,V}, T_{2,V})` of `M(v)`
   satisfy the 3D cross-product identities with `a`:
   `S_{2,V} * a₁ - S_{1,V} * a₂ = - r * v₂ * u₁`,
   `S_{2,V} * a₀ - S_{0,V} * a₂ = r * (v₁ - P.coeff 2 * v₂) * u₁`,
   `S_{1,V} * a₀ - S_{0,V} * a₁ = - r * (v₀ - P.coeff 1 * v₂ - P.coeff 2 * (v₁ - P.coeff 2 * v₂)) * u₁`,
   `T_{2,V} * a₁ - T_{1,V} * a₂ = r * v₂ * u₀`,
   `T_{2,V} * a₀ - T_{0,V} * a₂ = - r * (v₁ - P.coeff 2 * v₂) * u₀`,
   `T_{1,V} * a₀ - T_{0,V} * a₁ = r * (v₀ - P.coeff 1 * v₂ - P.coeff 2 * (v₁ - P.coeff 2 * v₂)) * u₀`.
2. The primal-dual cofactor `2 × 2` determinant satisfies:
   `S_{2,V} * T_2 - T_{2,V} * S_2 = r * (u₀ * Δ_v + u₁ * (a₀ * v₂ - a₂ * v₀))` and
   `Δ_v * (T_{2,V} * S_2 - S_{2,V} * T_2) = F_P(a₁, a₂) * F_P(v₁, v₂) - r ^ 2 * u₁ ^ 2 * a₂ * v₂`.
3. The dual adjugate action on `(u₀, u₁)` satisfies:
   `(d : ℤ) * (u₁ * T_{2,V} + u₀ * S_{2,V}) = r * N_Γ * a₂`,
   `(d : ℤ) * (u₁ * T_{1,V} + u₀ * S_{1,V}) = r * N_Γ * a₁`, and
   `(d : ℤ) * (u₁ * T_{0,V} + u₀ * S_{0,V}) = r * N_Γ * a₀`.
4. The linear divisor-multiplier equations for `(d, u₀, u₁)` satisfy:
   `(d : ℤ) * Δ_v + F_P(a₁, a₂) * u₀ = u₁ * (a₂ * T_1 - a₁ * T_2)`,
   `(d : ℤ) * (u₁ * (v₂ * T_{1,V} - v₁ * T_{2,V}) - F_P(v₁, v₂) * u₀) = - Δ_v * r * N_Γ`,
   `a₂ * (d : ℤ) * v₂ + u₁ * F_P(a₁, a₂) = (a₂ * u₀ + (a₁ - P.coeff 2 * a₂) * u₁) * S_2`,
   `Δ_v * (d : ℤ) * v₂ = - F_P(a₁, a₂) * (v₂ * u₀ + (v₁ - P.coeff 2 * v₂) * u₁) - r * u₁ * a₂ * (a₂ * u₀ + (a₁ - P.coeff 2 * a₂) * u₁)`, and
   `Δ_v * (u₁ * T_{2,V} + u₀ * S_{2,V}) = F_P(v₁, v₂) * (a₂ * u₀ + (a₁ - P.coeff 2 * a₂) * u₁) + r * u₁ * v₂ * (v₂ * u₀ + (v₁ - P.coeff 2 * v₂) * u₁)`.
5. Multiplying by `Δ_v²` eliminates `a₀, v₀, T_1, T_2, T_{1,V}, T_{2,V}` and cancels `r`:
   `Δ_v ^ 2 * ((d : ℤ) * Δ_v + F_P(a₁, a₂) * (u₀ + P.coeff 2 * u₁)) = u₁ * (F_P(a₁, a₂) * (a₂ * DF_P(v₁, v₂, a₁, a₂) - G_P(a₁, a₂, v₁, v₂)) + r * u₁ * a₂ * (a₂ * DF_P(a₁, a₂, v₁, v₂) - v₂ * F_P(a₁, a₂)) + r ^ 2 * u₁ ^ 2 * a₂ ^ 3)`
   and `Δ_v ^ 2 * (v₂ * T_{1,V} - v₁ * T_{2,V} + P.coeff 2 * F_P(v₁, v₂)) = F_P(v₁, v₂) * (v₂ * DF_P(a₁, a₂, v₁, v₂) - G_P(a₁, a₂, v₁, v₂)) + r * u₁ * v₂ * (v₂ * DF_P(v₁, v₂, a₁, a₂) - a₂ * F_P(v₁, v₂)) + r ^ 2 * u₁ ^ 2 * v₂ ^ 3`. -/
lemma cubic_codim_one_divisor_multiplier_linear_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let Δ_v : ℤ := a i2_fin * v i1_fin - a i1_fin * v i2_fin
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let DF_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      v1 * (3 * u1 ^ 2 - 4 * P.coeff 2 * u1 * u2 + (P.coeff 2 ^ 2 + P.coeff 1) * u2 ^ 2) +
      v2 * (- 2 * P.coeff 2 * u1 ^ 2 + 2 * (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 -
        3 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2)
    let G_P : ℤ → ℤ → ℤ → ℤ → ℤ := fun u1 u2 v1 v2 ↦
      u1 * v1 * (u2 * v1 + u1 * v2) -
      2 * P.coeff 2 * (u1 ^ 2 * v2 ^ 2 + u2 ^ 2 * v1 ^ 2) +
      (P.coeff 2 ^ 2 + P.coeff 1) * u2 * v2 * (u2 * v1 + u1 * v2) -
      2 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 2 * v2 ^ 2
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    S_2_V * a i1_fin - S_1_V * a i2_fin = - r * v i2_fin * u j1_fin ∧
    S_2_V * a i0_fin - S_0_V * a i2_fin = r * (v i1_fin - P.coeff 2 * v i2_fin) * u j1_fin ∧
    S_1_V * a i0_fin - S_0_V * a i1_fin =
      - r * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * u j1_fin ∧
    T_2_V * a i1_fin - T_1_V * a i2_fin = r * v i2_fin * u j0_fin ∧
    T_2_V * a i0_fin - T_0_V * a i2_fin = - r * (v i1_fin - P.coeff 2 * v i2_fin) * u j0_fin ∧
    T_1_V * a i0_fin - T_0_V * a i1_fin =
      r * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * u j0_fin ∧
    S_2_V * T_2 - T_2_V * S_2 = r * (u j0_fin * Δ_v + u j1_fin * (a i0_fin * v i2_fin - a i2_fin * v i0_fin)) ∧
    Δ_v * (T_2_V * S_2 - S_2_V * T_2) =
      F_P (a i1_fin) (a i2_fin) * F_P (v i1_fin) (v i2_fin) - r ^ 2 * u j1_fin ^ 2 * a i2_fin * v i2_fin ∧
    (d : ℤ) * (u j1_fin * T_2_V + u j0_fin * S_2_V) = r * N_Γ * a i2_fin ∧
    (d : ℤ) * (u j1_fin * T_1_V + u j0_fin * S_1_V) = r * N_Γ * a i1_fin ∧
    (d : ℤ) * (u j1_fin * T_0_V + u j0_fin * S_0_V) = r * N_Γ * a i0_fin ∧
    (d : ℤ) * Δ_v + F_P (a i1_fin) (a i2_fin) * u j0_fin = u j1_fin * (a i2_fin * T_1 - a i1_fin * T_2) ∧
    (d : ℤ) * (u j1_fin * (v i2_fin * T_1_V - v i1_fin * T_2_V) - F_P (v i1_fin) (v i2_fin) * u j0_fin) =
      - Δ_v * r * N_Γ ∧
    a i2_fin * (d : ℤ) * v i2_fin + u j1_fin * F_P (a i1_fin) (a i2_fin) =
      (a i2_fin * u j0_fin + (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin) * S_2 ∧
    Δ_v * (d : ℤ) * v i2_fin =
      - F_P (a i1_fin) (a i2_fin) * (v i2_fin * u j0_fin + (v i1_fin - P.coeff 2 * v i2_fin) * u j1_fin) -
        r * u j1_fin * a i2_fin * (a i2_fin * u j0_fin + (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin) ∧
    Δ_v * (u j1_fin * T_2_V + u j0_fin * S_2_V) =
      F_P (v i1_fin) (v i2_fin) * (a i2_fin * u j0_fin + (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin) +
        r * u j1_fin * v i2_fin * (v i2_fin * u j0_fin + (v i1_fin - P.coeff 2 * v i2_fin) * u j1_fin) ∧
    Δ_v ^ 2 * ((d : ℤ) * Δ_v + F_P (a i1_fin) (a i2_fin) * (u j0_fin + P.coeff 2 * u j1_fin)) =
      u j1_fin * (F_P (a i1_fin) (a i2_fin) * (a i2_fin * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) -
        G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin)) +
        r * u j1_fin * a i2_fin * (a i2_fin * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) -
          v i2_fin * F_P (a i1_fin) (a i2_fin)) +
        r ^ 2 * u j1_fin ^ 2 * a i2_fin ^ 3) ∧
    Δ_v ^ 2 * (v i2_fin * T_1_V - v i1_fin * T_2_V + P.coeff 2 * F_P (v i1_fin) (v i2_fin)) =
      F_P (v i1_fin) (v i2_fin) * (v i2_fin * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) -
        G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin)) +
      r * u j1_fin * v i2_fin * (v i2_fin * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) -
        a i2_fin * F_P (v i1_fin) (v i2_fin)) +
      r ^ 2 * u j1_fin ^ 2 * v i2_fin ^ 3 := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin Δ_v S_2 T_2 T_1 S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V F_P DF_P G_P N_Γ hnorm_x hdb
  let S_1 : ℤ := T_2 + P.coeff 2 * S_2
  let S_0 : ℤ := T_1 + P.coeff 1 * S_2
  let T_0 : ℤ := - P.coeff 0 * S_2
  let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
    u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
    (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
    P.coeff 1 * u0 * u1 ^ 2 -
    (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
    (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
    P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
    P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hcb := cubic_unscaled_codim_one_cauchy_binet_and_resultant_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hdv2 : (d : ℤ) * v i2_fin = u j1_fin * T_2 + u j0_fin * S_2 := hcb.1
  have hdv1 : (d : ℤ) * v i1_fin = u j1_fin * T_1 + u j0_fin * S_1 := hcb.2.1
  have hdv0 : (d : ℤ) * v i0_fin = u j1_fin * T_0 + u j0_fin * S_0 := hcb.2.2.1
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hc0_AV := hcr.1
  have hc1_AV := hcr.2.1
  have hc2_AV := hcr.2.2.1
  have h4 : Δ_v * a i0_fin =
      v i1_fin * (a i1_fin ^ 2 - P.coeff 2 * a i1_fin * a i2_fin + P.coeff 1 * a i2_fin ^ 2) -
        v i2_fin * (P.coeff 2 * a i1_fin ^ 2 - P.coeff 2 ^ 2 * a i1_fin * a i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2) + r * u j1_fin * a i2_fin := hcr.2.2.2.1
  have h5 : Δ_v * v i0_fin =
      - a i1_fin * (v i1_fin ^ 2 - P.coeff 2 * v i1_fin * v i2_fin + P.coeff 1 * v i2_fin ^ 2) +
        a i2_fin * (P.coeff 2 * v i1_fin ^ 2 - P.coeff 2 ^ 2 * v i1_fin * v i2_fin +
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * v i2_fin ^ 2) - r * u j1_fin * v i2_fin := hcr.2.2.2.2.1
  have h6 := hcr.2.2.2.2.2.1
  have h8 := hcr.2.2.2.2.2.2.2.1
  have h10 := hcr.2.2.2.2.2.2.2.2.2.1
  have h11 := hcr.2.2.2.2.2.2.2.2.2.2.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h1 : S_2_V * a i1_fin - S_1_V * a i2_fin = - r * v i2_fin * u j1_fin := by
    dsimp [S_2_V, S_1_V, T_2_V]
    linear_combination - v i2_fin * hc1_AV + v i1_fin * hc2_AV
  have h2 : S_2_V * a i0_fin - S_0_V * a i2_fin = r * (v i1_fin - P.coeff 2 * v i2_fin) * u j1_fin := by
    dsimp [S_2_V, S_0_V, T_1_V]
    linear_combination (v i1_fin - P.coeff 2 * v i2_fin) * hc1_AV - (v i0_fin - P.coeff 1 * v i2_fin) * hc2_AV
  have h3 : S_1_V * a i0_fin - S_0_V * a i1_fin =
      - r * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * u j1_fin := by
    dsimp [S_1_V, T_2_V, S_2_V, S_0_V, T_1_V]
    linear_combination - (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * hc1_AV -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * hc2_AV
  have h4_cr : T_2_V * a i1_fin - T_1_V * a i2_fin = r * v i2_fin * u j0_fin := by
    dsimp [T_2_V, T_1_V]
    linear_combination v i2_fin * hc0_AV - v i0_fin * hc2_AV
  have h5_cr : T_2_V * a i0_fin - T_0_V * a i2_fin = - r * (v i1_fin - P.coeff 2 * v i2_fin) * u j0_fin := by
    dsimp [T_2_V, T_0_V, S_2_V]
    linear_combination - (v i1_fin - P.coeff 2 * v i2_fin) * hc0_AV - P.coeff 0 * v i2_fin * hc2_AV
  have h6_cr : T_1_V * a i0_fin - T_0_V * a i1_fin =
      r * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * u j0_fin := by
    dsimp [T_1_V, T_0_V, S_2_V]
    linear_combination (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * hc0_AV +
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * hc2_AV
  have hdet_ST : S_2_V * T_2 - T_2_V * S_2 =
      r * (u j0_fin * Δ_v + u j1_fin * (a i0_fin * v i2_fin - a i2_fin * v i0_fin)) := by
    dsimp [S_2_V, T_2_V, S_2, T_2, Δ_v]
    linear_combination (a i2_fin * v i1_fin - a i1_fin * v i2_fin) * hc0_AV +
      (a i0_fin * v i2_fin - a i2_fin * v i0_fin) * hc1_AV -
      (a i0_fin * v i1_fin - a i1_fin * v i0_fin) * hc2_AV
  have hΔ_det_ST : Δ_v * (T_2_V * S_2 - S_2_V * T_2) =
      F_P (a i1_fin) (a i2_fin) * F_P (v i1_fin) (v i2_fin) - r ^ 2 * u j1_fin ^ 2 * a i2_fin * v i2_fin := by
    dsimp [F_P, G_P, Δ_v] at hdet_ST h6 h11 ⊢
    linear_combination - (a i2_fin * v i1_fin - a i1_fin * v i2_fin) * hdet_ST - h11 - r * u j1_fin * h6
  have hd_u2_aux : u j1_fin * ((u j1_fin * T_0 + u j0_fin * S_0) *
      ((u j1_fin * T_2 + u j0_fin * S_2) * P.coeff 2 - (u j1_fin * T_1 + u j0_fin * S_1)) -
      P.coeff 0 * (u j1_fin * T_2 + u j0_fin * S_2) ^ 2) +
      u j0_fin * ((u j1_fin * T_1 + u j0_fin * S_1) *
        ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2)) -
        (u j1_fin * T_2 + u j0_fin * S_2) *
        ((u j1_fin * T_0 + u j0_fin * S_0) - P.coeff 1 * (u j1_fin * T_2 + u j0_fin * S_2))) =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * N_Γ * a i2_fin := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, N_Γ]; ring
  have hd_u2 : (d : ℤ) * (u j1_fin * T_2_V + u j0_fin * S_2_V) = r * N_Γ * a i2_fin := by
    apply mul_left_cancel₀ hd_ne
    have hscale : (d : ℤ) * ((d : ℤ) * (u j1_fin * T_2_V + u j0_fin * S_2_V)) =
        u j1_fin * (((d : ℤ) * v i0_fin) * (((d : ℤ) * v i2_fin) * P.coeff 2 - ((d : ℤ) * v i1_fin)) -
          P.coeff 0 * ((d : ℤ) * v i2_fin) ^ 2) +
        u j0_fin * (((d : ℤ) * v i1_fin) * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin)) -
          ((d : ℤ) * v i2_fin) * (((d : ℤ) * v i0_fin) - P.coeff 1 * ((d : ℤ) * v i2_fin))) := by
      dsimp [T_2_V, S_2_V]; ring
    rw [hscale, hdv0, hdv1, hdv2, hd_u2_aux, ← hdr]; ring
  have hd_u1_aux : u j1_fin * ((u j1_fin * T_0 + u j0_fin * S_0) *
      ((u j1_fin * T_0 + u j0_fin * S_0) - P.coeff 1 * (u j1_fin * T_2 + u j0_fin * S_2) -
        P.coeff 2 * ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2))) -
      (u j1_fin * T_2 + u j0_fin * S_2) *
        (- P.coeff 0 * ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2)))) +
      u j0_fin * (((u j1_fin * T_0 + u j0_fin * S_0) *
        ((u j1_fin * T_2 + u j0_fin * S_2) * P.coeff 2 - (u j1_fin * T_1 + u j0_fin * S_1)) -
        P.coeff 0 * (u j1_fin * T_2 + u j0_fin * S_2) ^ 2) +
        P.coeff 2 * ((u j1_fin * T_1 + u j0_fin * S_1) *
          ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2)) -
          (u j1_fin * T_2 + u j0_fin * S_2) *
          ((u j1_fin * T_0 + u j0_fin * S_0) - P.coeff 1 * (u j1_fin * T_2 + u j0_fin * S_2)))) =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * N_Γ * a i1_fin := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, N_Γ]; ring
  have hd_u1 : (d : ℤ) * (u j1_fin * T_1_V + u j0_fin * S_1_V) = r * N_Γ * a i1_fin := by
    apply mul_left_cancel₀ hd_ne
    have hscale : (d : ℤ) * ((d : ℤ) * (u j1_fin * T_1_V + u j0_fin * S_1_V)) =
        u j1_fin * (((d : ℤ) * v i0_fin) * (((d : ℤ) * v i0_fin) - P.coeff 1 * ((d : ℤ) * v i2_fin) -
          P.coeff 2 * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin))) -
          ((d : ℤ) * v i2_fin) * (- P.coeff 0 * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin)))) +
        u j0_fin * ((((d : ℤ) * v i0_fin) * (((d : ℤ) * v i2_fin) * P.coeff 2 - ((d : ℤ) * v i1_fin)) -
          P.coeff 0 * ((d : ℤ) * v i2_fin) ^ 2) +
          P.coeff 2 * (((d : ℤ) * v i1_fin) * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin)) -
            ((d : ℤ) * v i2_fin) * (((d : ℤ) * v i0_fin) - P.coeff 1 * ((d : ℤ) * v i2_fin)))) := by
      dsimp [T_1_V, S_1_V, T_2_V, S_2_V]; ring
    rw [hscale, hdv0, hdv1, hdv2, hd_u1_aux, ← hdr]; ring
  have hd_u0_aux : u j1_fin * (- P.coeff 0 * ((u j1_fin * T_1 + u j0_fin * S_1) *
      ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2)) -
      (u j1_fin * T_2 + u j0_fin * S_2) *
      ((u j1_fin * T_0 + u j0_fin * S_0) - P.coeff 1 * (u j1_fin * T_2 + u j0_fin * S_2)))) +
      u j0_fin * (((u j1_fin * T_0 + u j0_fin * S_0) *
        ((u j1_fin * T_0 + u j0_fin * S_0) - P.coeff 1 * (u j1_fin * T_2 + u j0_fin * S_2) -
          P.coeff 2 * ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2))) -
        (u j1_fin * T_2 + u j0_fin * S_2) *
          (- P.coeff 0 * ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2)))) +
        P.coeff 1 * ((u j1_fin * T_1 + u j0_fin * S_1) *
          ((u j1_fin * T_1 + u j0_fin * S_1) - P.coeff 2 * (u j1_fin * T_2 + u j0_fin * S_2)) -
          (u j1_fin * T_2 + u j0_fin * S_2) *
          ((u j1_fin * T_0 + u j0_fin * S_0) - P.coeff 1 * (u j1_fin * T_2 + u j0_fin * S_2)))) =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * N_Γ * a i0_fin := by
    dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P, N_Γ]; ring
  have hd_u0 : (d : ℤ) * (u j1_fin * T_0_V + u j0_fin * S_0_V) = r * N_Γ * a i0_fin := by
    apply mul_left_cancel₀ hd_ne
    have hscale : (d : ℤ) * ((d : ℤ) * (u j1_fin * T_0_V + u j0_fin * S_0_V)) =
        u j1_fin * (- P.coeff 0 * (((d : ℤ) * v i1_fin) * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin)) -
          ((d : ℤ) * v i2_fin) * (((d : ℤ) * v i0_fin) - P.coeff 1 * ((d : ℤ) * v i2_fin)))) +
        u j0_fin * ((((d : ℤ) * v i0_fin) * (((d : ℤ) * v i0_fin) - P.coeff 1 * ((d : ℤ) * v i2_fin) -
          P.coeff 2 * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin))) -
          ((d : ℤ) * v i2_fin) * (- P.coeff 0 * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin)))) +
          P.coeff 1 * (((d : ℤ) * v i1_fin) * (((d : ℤ) * v i1_fin) - P.coeff 2 * ((d : ℤ) * v i2_fin)) -
            ((d : ℤ) * v i2_fin) * (((d : ℤ) * v i0_fin) - P.coeff 1 * ((d : ℤ) * v i2_fin)))) := by
      dsimp [T_0_V, S_0_V, T_1_V, S_2_V]; ring
    rw [hscale, hdv0, hdv1, hdv2, hd_u0_aux, ← hdr]; ring
  have haS1 : a i2_fin * S_1 - a i1_fin * S_2 = - F_P (a i1_fin) (a i2_fin) := by
    dsimp [S_1, T_2, S_2, F_P]; ring
  have hvS1V : v i2_fin * S_1_V - v i1_fin * S_2_V = - F_P (v i1_fin) (v i2_fin) := by
    dsimp [S_1_V, T_2_V, S_2_V, F_P]; ring
  have hlin_a : (d : ℤ) * Δ_v + F_P (a i1_fin) (a i2_fin) * u j0_fin =
      u j1_fin * (a i2_fin * T_1 - a i1_fin * T_2) := by
    dsimp [Δ_v]
    linear_combination a i2_fin * hdv1 - a i1_fin * hdv2 - u j0_fin * haS1
  have hlin_v : (d : ℤ) * (u j1_fin * (v i2_fin * T_1_V - v i1_fin * T_2_V) - F_P (v i1_fin) (v i2_fin) * u j0_fin) =
      - Δ_v * r * N_Γ := by
    dsimp [Δ_v]
    linear_combination v i2_fin * hd_u1 - v i1_fin * hd_u2 - (d : ℤ) * u j0_fin * hvS1V
  have ha2_dv2 : a i2_fin * (d : ℤ) * v i2_fin + u j1_fin * F_P (a i1_fin) (a i2_fin) =
      (a i2_fin * u j0_fin + (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin) * S_2 := by
    have haT2 : a i2_fin * T_2 - (a i1_fin - P.coeff 2 * a i2_fin) * S_2 = - F_P (a i1_fin) (a i2_fin) := by
      dsimp [T_2, S_2, F_P]; ring
    linear_combination a i2_fin * hdv2 - u j1_fin * haT2
  have hΔ_dv2 : Δ_v * (d : ℤ) * v i2_fin =
      - F_P (a i1_fin) (a i2_fin) * (v i2_fin * u j0_fin + (v i1_fin - P.coeff 2 * v i2_fin) * u j1_fin) -
        r * u j1_fin * a i2_fin * (a i2_fin * u j0_fin + (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin) := by
    dsimp [T_2, F_P, Δ_v] at hdv2 h4 h8 ⊢
    linear_combination (a i2_fin * v i1_fin - a i1_fin * v i2_fin) * hdv2 +
      u j1_fin * (a i2_fin * P.coeff 2 - a i1_fin) * h4 + u j0_fin * h8
  have hΔ_du2 : Δ_v * (u j1_fin * T_2_V + u j0_fin * S_2_V) =
      F_P (v i1_fin) (v i2_fin) * (a i2_fin * u j0_fin + (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin) +
        r * u j1_fin * v i2_fin * (v i2_fin * u j0_fin + (v i1_fin - P.coeff 2 * v i2_fin) * u j1_fin) := by
    dsimp [T_2_V, F_P, Δ_v] at h5 h10 ⊢
    linear_combination u j1_fin * (v i2_fin * P.coeff 2 - v i1_fin) * h5 + u j0_fin * h10
  have hquad_a : Δ_v ^ 2 * (a i2_fin * T_1 - a i1_fin * T_2 + P.coeff 2 * F_P (a i1_fin) (a i2_fin)) =
      a i2_fin * (Δ_v * a i0_fin) ^ 2 +
      Δ_v * (a i1_fin ^ 2 - 2 * P.coeff 2 * a i1_fin * a i2_fin + (P.coeff 2 ^ 2 - P.coeff 1) * a i2_fin ^ 2) * (Δ_v * a i0_fin) +
      Δ_v ^ 2 * (P.coeff 0 * a i2_fin ^ 2 * (2 * a i1_fin - P.coeff 2 * a i2_fin) + P.coeff 2 * F_P (a i1_fin) (a i2_fin)) := by
    dsimp [T_1, T_2]; ring
  have helim_a_T : Δ_v ^ 2 * (a i2_fin * T_1 - a i1_fin * T_2 + P.coeff 2 * F_P (a i1_fin) (a i2_fin)) =
      F_P (a i1_fin) (a i2_fin) * (a i2_fin * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) -
        G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin)) +
      r * u j1_fin * a i2_fin * (a i2_fin * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) -
        v i2_fin * F_P (a i1_fin) (a i2_fin)) +
      r ^ 2 * u j1_fin ^ 2 * a i2_fin ^ 3 := by
    rw [hquad_a, h4]
    dsimp [F_P, DF_P, G_P, Δ_v]; ring
  have helim_a : Δ_v ^ 2 * ((d : ℤ) * Δ_v + F_P (a i1_fin) (a i2_fin) * (u j0_fin + P.coeff 2 * u j1_fin)) =
      u j1_fin * (F_P (a i1_fin) (a i2_fin) * (a i2_fin * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) -
        G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin)) +
        r * u j1_fin * a i2_fin * (a i2_fin * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) -
          v i2_fin * F_P (a i1_fin) (a i2_fin)) +
        r ^ 2 * u j1_fin ^ 2 * a i2_fin ^ 3) := by
    linear_combination Δ_v ^ 2 * hlin_a + u j1_fin * helim_a_T
  have hquad_v : Δ_v ^ 2 * (v i2_fin * T_1_V - v i1_fin * T_2_V + P.coeff 2 * F_P (v i1_fin) (v i2_fin)) =
      v i2_fin * (Δ_v * v i0_fin) ^ 2 +
      Δ_v * (v i1_fin ^ 2 - 2 * P.coeff 2 * v i1_fin * v i2_fin + (P.coeff 2 ^ 2 - P.coeff 1) * v i2_fin ^ 2) * (Δ_v * v i0_fin) +
      Δ_v ^ 2 * (P.coeff 0 * v i2_fin ^ 2 * (2 * v i1_fin - P.coeff 2 * v i2_fin) + P.coeff 2 * F_P (v i1_fin) (v i2_fin)) := by
    dsimp [T_1_V, T_2_V]; ring
  have helim_v : Δ_v ^ 2 * (v i2_fin * T_1_V - v i1_fin * T_2_V + P.coeff 2 * F_P (v i1_fin) (v i2_fin)) =
      F_P (v i1_fin) (v i2_fin) * (v i2_fin * DF_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin) -
        G_P (a i1_fin) (a i2_fin) (v i1_fin) (v i2_fin)) +
      r * u j1_fin * v i2_fin * (v i2_fin * DF_P (v i1_fin) (v i2_fin) (a i1_fin) (a i2_fin) -
        a i2_fin * F_P (v i1_fin) (v i2_fin)) +
      r ^ 2 * u j1_fin ^ 2 * v i2_fin ^ 3 := by
    rw [hquad_v, h5]
    dsimp [F_P, DF_P, G_P, Δ_v]; ring
  exact ⟨h1, h2, h3, h4_cr, h5_cr, h6_cr, hdet_ST, hΔ_det_ST, hd_u2, hd_u1, hd_u0,
    hlin_a, hlin_v, ha2_dv2, hΔ_dv2, hΔ_du2, helim_a, helim_v⟩

/-- **Unconditional Full Primal-Dual & Codimension-1 Uniqueness Theorem (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), when `r ≠ 0`,
`Δ_v = a₂ * v₁ - a₁ * v₂ ≠ 0`, and `F_P(a₁, a₂) * v₂ + r * u₁ * a₂ ^ 2 ≠ 0`
(equivalently `S_2 ≠ 0`), the 7-tuple `(r, u₁, a₁, a₂, v₁, v₂, b₂)` uniquely determines
the entire primal-dual and codimension-1 system `(a, b, v, u, d, N, Q_AB, Q_AV)`! -/
theorem unique_of_cubic_codim_one_and_b2
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r : ℤ) (hr : r ≠ 0)
    (a₁ b₁ v₁ a₂ b₂ v₂ : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₁ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₂ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hu1 : u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩)
    (ha1 : a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)
    (ha2 : a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩)
    (hv1 : v₁ ⟨1, by omega⟩ = v₂ ⟨1, by omega⟩)
    (hv2 : v₁ ⟨2, by omega⟩ = v₂ ⟨2, by omega⟩)
    (hb2 : b₁ ⟨2, by omega⟩ = b₂ ⟨2, by omega⟩)
    (hΔ_v : a₁ ⟨2, by omega⟩ * v₁ ⟨1, by omega⟩ - a₁ ⟨1, by omega⟩ * v₁ ⟨2, by omega⟩ ≠ 0)
    (hS2_ne : (a₁ ⟨1, by omega⟩ ^ 3 - 2 * P.coeff 2 * a₁ ⟨1, by omega⟩ ^ 2 * a₁ ⟨2, by omega⟩ +
      (P.coeff 2 ^ 2 + P.coeff 1) * a₁ ⟨1, by omega⟩ * a₁ ⟨2, by omega⟩ ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * a₁ ⟨2, by omega⟩ ^ 3) * v₁ ⟨2, by omega⟩ +
      r * u₁ ⟨1, by omega⟩ * a₁ ⟨2, by omega⟩ ^ 2 ≠ 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ v₁ = v₂ ∧ u₁ = u₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  obtain ⟨ha_eq, hv_eq, hu_eq, hd_eq, hQAV_eq⟩ :=
    unique_of_cubic_codim_one_leading_coords hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r hr
      a₁ b₁ v₁ a₂ b₂ v₂ u₁ u₂ Q_AV₁ Q_AV₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hu1 ha1 ha2 hv1 hv2 hΔ_v
  subst ha_eq hv_eq hu_eq hd_eq hQAV_eq
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  let S_2 : ℤ := a₁ i1_fin * (a₁ i1_fin - P.coeff 2 * a₁ i2_fin) -
    a₁ i2_fin * (a₁ i0_fin - P.coeff 1 * a₁ i2_fin)
  let T_2 : ℤ := a₁ i0_fin * (a₁ i2_fin * P.coeff 2 - a₁ i1_fin) -
    P.coeff 0 * a₁ i2_fin ^ 2
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v₁ u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hΔS2 : (a₁ i2_fin * v₁ i1_fin - a₁ i1_fin * v₁ i2_fin) * S_2 =
      - (a₁ i1_fin ^ 3 - 2 * P.coeff 2 * a₁ i1_fin ^ 2 * a₁ i2_fin +
        (P.coeff 2 ^ 2 + P.coeff 1) * a₁ i1_fin * a₁ i2_fin ^ 2 -
        (P.coeff 1 * P.coeff 2 - P.coeff 0) * a₁ i2_fin ^ 3) * v₁ i2_fin -
      r * u₁ j1_fin * a₁ i2_fin ^ 2 :=
    hcr₁.2.2.2.2.2.2.2.1
  have hS2_nz : S_2 ≠ 0 := by
    intro h0
    apply hS2_ne
    have hΔ0 : (a₁ i2_fin * v₁ i1_fin - a₁ i1_fin * v₁ i2_fin) * S_2 = 0 := by
      rw [h0, mul_zero]
    rw [hΔS2] at hΔ0
    dsimp [i1_fin, i2_fin, j1_fin] at hΔ0
    linarith
  have hun₁ := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d₁ hd₁ N₁ r a₁ b₁ hnorm₁ hdb₁
  have hun₂ := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d₁ hd₁ N₂ r a₁ b₂ hnorm₁ hdb₂
  have hdb2_1 : (d₁ : ℤ) * b₁ i2_fin = T_2 - S_2 * N₁ := hun₁.2.2.2.2.2.2.2.2.1
  have hdb2_2 : (d₁ : ℤ) * b₂ i2_fin = T_2 - S_2 * N₂ := hun₂.2.2.2.2.2.2.2.2.1
  have hN_eq : N₁ = N₂ := by
    apply mul_left_cancel₀ hS2_nz
    have hb2' : b₁ i2_fin = b₂ i2_fin := hb2
    rw [hb2'] at hdb2_1
    linear_combination hdb2_1 - hdb2_2
  subst hN_eq
  have hd_ne : (d₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
  have hb_eq : b₁ = b₂ := by
    ext i
    let i_pb : Fin (AdjoinRoot.powerBasis' hmonic).dim :=
      i.cast (AdjoinRoot.powerBasis'_dim hmonic).symm
    have hi_cast : i_pb.cast (AdjoinRoot.powerBasis'_dim hmonic) = i := by ext; rfl
    have h1 := hdb₁ i_pb
    have h2 := hdb₂ i_pb
    rw [hi_cast] at h1 h2
    apply mul_right_cancel₀ hd_ne
    linarith
  subst hb_eq
  have hQAB_eq : Q_AB₁ = Q_AB₂ := by
    have hPQ : P * Q_AB₁ = P * Q_AB₂ := by
      rw [← hQ_AB₁, ← hQ_AB₂]
    exact mul_left_cancel₀ hmonic.ne_zero hPQ
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hQAB_eq, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional `Γ`-Adjugate Scaling, `d, a`-Free Root-Cofactor System, and Linear Reciprocity (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]`, `d ≠ 0`, `r ≠ 0`, primal-dual pair `(a, b)`, and
codimension-1 multiplier `(u, v)` satisfying `A * V - C r * Γ = P * Q_AV`, let
`V_Γ = u₀ ^ 2 * v₂ - u₀ * u₁ * v₁ + u₁ ^ 2 * v₀`,
`W_Γ = (- P.coeff 2 * u₀ ^ 2 + P.coeff 1 * u₀ * u₁ - P.coeff 0 * u₁ ^ 2) * v₂ + u₀ ^ 2 * v₁ - u₀ * u₁ * v₀`,
and `U_Γ = - u₀ * (P.coeff 1 * u₀ - P.coeff 0 * u₁) * v₂ + u₁ * (P.coeff 1 * u₀ - P.coeff 0 * u₁) * v₁ + u₀ * (u₀ - P.coeff 2 * u₁) * v₀`.
Without assuming `Δ_v ≠ 0`, `u₁ ≠ 0`, or `N_Γ ≠ 0`:
1. Every entry of `N_Γ • (S_0, S_1, S_2)` and `N_Γ • (T_0, T_1, T_2)` is an explicit multiple of `d`:
   `N_Γ * S_2 = (d : ℤ) * V_Γ`, `N_Γ * T_2 = (d : ℤ) * W_Γ`,
   `N_Γ * S_1 = (d : ℤ) * (W_Γ + P.coeff 2 * V_Γ)`, `N_Γ * T_1 = (d : ℤ) * U_Γ`,
   `N_Γ * S_0 = (d : ℤ) * (U_Γ + P.coeff 1 * V_Γ)`, `N_Γ * T_0 = - (d : ℤ) * P.coeff 0 * V_Γ`.
2. Cancelling `d ≠ 0` from `d * b_i = T_i - S_i * N` yields the `d, a`-free linear root-cofactor system:
   `N_Γ * b₂ = W_Γ - V_Γ * N`,
   `N_Γ * b₁ = U_Γ - (W_Γ + P.coeff 2 * V_Γ) * N`,
   `N_Γ * b₀ = - P.coeff 0 * V_Γ - (U_Γ + P.coeff 1 * V_Γ) * N`.
3. Eliminating `N` (or `d` from `(S_0, S_1, S_2) × b`) yields the `d, a, N, r`-free Diophantine equations:
   `(W_Γ + P.coeff 2 * V_Γ) * b₂ - V_Γ * b₁ = u₁ * T_{2,V} + u₀ * S_{2,V}`,
   `(U_Γ + P.coeff 1 * V_Γ) * b₂ - V_Γ * b₀ = - (u₁ * T_{1,V} + u₀ * S_{1,V} - P.coeff 2 * (u₁ * T_{2,V} + u₀ * S_{2,V}))`,
   `(U_Γ + P.coeff 1 * V_Γ) * b₁ - (W_Γ + P.coeff 2 * V_Γ) * b₀ = u₁ * T_{0,V} + u₀ * S_{0,V} - P.coeff 1 * (u₁ * T_{2,V} + u₀ * S_{2,V}) - P.coeff 2 * (u₁ * T_{1,V} + u₀ * S_{1,V} - P.coeff 2 * (u₁ * T_{2,V} + u₀ * S_{2,V}))`,
   and `V_Γ * ((N + P.coeff 2) * b₂ - b₁) + N_Γ * b₂ ^ 2 = u₁ * T_{2,V} + u₀ * S_{2,V}`.
4. Letting `L_1 = F_P(a₁, a₂) * v₁ + r * u₁ * a₁ * a₂` and `L_2 = F_P(a₁, a₂) * v₂ + r * u₁ * a₂ ^ 2`:
   `Δ_v * T_2 = - (L_1 - P.coeff 2 * L_2)`,
   `Δ_v * T_{2,V} = F_P(v₁, v₂) * (a₁ - P.coeff 2 * a₂) + r * u₁ * v₂ * (v₁ - P.coeff 2 * v₂)`,
   `(v₁ - P.coeff 2 * v₂ - v₂ * N) * S_2 - (d : ℤ) * v₂ * b₂ = - r * u₁ * a₂`,
   `L_2 * (N + P.coeff 2) - Δ_v * (d : ℤ) * b₂ = L_1`,
   `L_2 * b₁ - L_1 * b₂ = r * a₂ * Δ_v`, and
   `F_P(L_1, L_2) = F_P(a₁, a₂) * (Δ_v ^ 3 * (d : ℤ) * r)`. -/
lemma cubic_codim_one_gamma_adjugate_and_root_reciprocity_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let Δ_v : ℤ := a i2_fin * v i1_fin - a i1_fin * v i2_fin
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_0 : ℤ := T_1 + P.coeff 1 * S_2
    let T_0 : ℤ := - P.coeff 0 * S_2
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    let L_1 : ℤ := F_P (a i1_fin) (a i2_fin) * v i1_fin + r * u j1_fin * a i1_fin * a i2_fin
    let L_2 : ℤ := F_P (a i1_fin) (a i2_fin) * v i2_fin + r * u j1_fin * a i2_fin ^ 2
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    N_Γ * S_2 = (d : ℤ) * V_Γ ∧
    N_Γ * T_2 = (d : ℤ) * W_Γ ∧
    N_Γ * S_1 = (d : ℤ) * (W_Γ + P.coeff 2 * V_Γ) ∧
    N_Γ * T_1 = (d : ℤ) * U_Γ ∧
    N_Γ * S_0 = (d : ℤ) * (U_Γ + P.coeff 1 * V_Γ) ∧
    N_Γ * T_0 = - (d : ℤ) * P.coeff 0 * V_Γ ∧
    N_Γ * b i2_fin = W_Γ - V_Γ * N ∧
    N_Γ * b i1_fin = U_Γ - (W_Γ + P.coeff 2 * V_Γ) * N ∧
    N_Γ * b i0_fin = - P.coeff 0 * V_Γ - (U_Γ + P.coeff 1 * V_Γ) * N ∧
    (W_Γ + P.coeff 2 * V_Γ) * b i2_fin - V_Γ * b i1_fin = u j1_fin * T_2_V + u j0_fin * S_2_V ∧
    (U_Γ + P.coeff 1 * V_Γ) * b i2_fin - V_Γ * b i0_fin =
      - (u j1_fin * T_1_V + u j0_fin * S_1_V - P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V)) ∧
    (U_Γ + P.coeff 1 * V_Γ) * b i1_fin - (W_Γ + P.coeff 2 * V_Γ) * b i0_fin =
      u j1_fin * T_0_V + u j0_fin * S_0_V - P.coeff 1 * (u j1_fin * T_2_V + u j0_fin * S_2_V) -
        P.coeff 2 * (u j1_fin * T_1_V + u j0_fin * S_1_V - P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V)) ∧
    V_Γ * ((N + P.coeff 2) * b i2_fin - b i1_fin) + N_Γ * b i2_fin ^ 2 =
      u j1_fin * T_2_V + u j0_fin * S_2_V ∧
    Δ_v * T_2 = - (L_1 - P.coeff 2 * L_2) ∧
    Δ_v * T_2_V = F_P (v i1_fin) (v i2_fin) * (a i1_fin - P.coeff 2 * a i2_fin) +
      r * u j1_fin * v i2_fin * (v i1_fin - P.coeff 2 * v i2_fin) ∧
    (v i1_fin - P.coeff 2 * v i2_fin - v i2_fin * N) * S_2 - (d : ℤ) * v i2_fin * b i2_fin =
      - r * u j1_fin * a i2_fin ∧
    L_2 * (N + P.coeff 2) - Δ_v * (d : ℤ) * b i2_fin = L_1 ∧
    L_2 * b i1_fin - L_1 * b i2_fin = r * a i2_fin * Δ_v ∧
    F_P L_1 L_2 = F_P (a i1_fin) (a i2_fin) * (Δ_v ^ 3 * (d : ℤ) * r) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin Δ_v S_2 T_2 S_1 T_1 S_0 T_0 S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V F_P N_Γ V_Γ W_Γ U_Γ L_1 L_2 hnorm_x hdb
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hT2_S1 : T_2 = (a i2_fin * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i1_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      P.coeff 2 * S_2 := hun.2.1
  have hT1_S0 : T_1 = ((a i0_fin - P.coeff 1 * a i2_fin) *
      (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      (a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * a i2_fin - P.coeff 1 * (a i1_fin - P.coeff 2 * a i2_fin))) -
      P.coeff 1 * S_2 := hun.2.2.1
  have hT0_S2 : ((a i1_fin - P.coeff 2 * a i2_fin) * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      (- P.coeff 0 * a i2_fin) * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin))) =
      - P.coeff 0 * S_2 := hun.2.2.2.1
  have hdb2 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := hun.2.2.2.2.2.2.2.2.1
  have hdb1_raw := hun.2.2.2.2.2.2.2.2.2.2.1
  have hdb0_raw := hun.2.2.2.2.2.2.2.2.2.2.2.1
  have hdb1 : (d : ℤ) * b i1_fin = T_1 - S_1 * N := by
    dsimp [S_1]
    linear_combination hdb1_raw + N * hT2_S1
  have hdb0 : (d : ℤ) * b i0_fin = T_0 - S_0 * N := by
    dsimp [S_0, T_0]
    linear_combination hdb0_raw - hT0_S2 + N * hT1_S0
  have hcr_b_12_raw := hun.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_b_02_raw := hun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_b_01_raw := hun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_b_12 : S_1 * b i2_fin - S_2 * b i1_fin = r * a i2_fin := by
    dsimp [S_1]; linear_combination hcr_b_12_raw + b i2_fin * hT2_S1
  have hcr_b_02 : S_0 * b i2_fin - S_2 * b i0_fin = - r * (a i1_fin - P.coeff 2 * a i2_fin) := by
    dsimp [S_0]; linear_combination hcr_b_02_raw + b i2_fin * hT1_S0
  have hcr_b_01 : S_0 * b i1_fin - S_1 * b i0_fin =
      r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) := by
    dsimp [S_0, S_1]; linear_combination hcr_b_01_raw + b i1_fin * hT1_S0 - b i0_fin * hT2_S1
  have hcb := cubic_unscaled_codim_one_cauchy_binet_and_resultant_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hdv2 : (d : ℤ) * v i2_fin = u j1_fin * T_2 + u j0_fin * S_2 := hcb.1
  have hdv1 : (d : ℤ) * v i1_fin = u j1_fin * T_1 + u j0_fin * S_1 := hcb.2.1
  have hdv0 : (d : ℤ) * v i0_fin = u j1_fin * T_0 + u j0_fin * S_0 := hcb.2.2.1
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have h5 := hcr.2.2.2.2.1
  have h7 : Δ_v * S_1 = - L_1 := by
    dsimp [Δ_v, S_1, T_2, S_2, L_1, F_P]
    linear_combination hcr.2.2.2.2.2.2.1
  have h8 : Δ_v * S_2 = - L_2 := by
    dsimp [Δ_v, S_2, L_2, F_P]
    linear_combination hcr.2.2.2.2.2.2.2.1
  have h12 := hcr.2.2.2.2.2.2.2.2.2.2.2.1
  have hlin := cubic_codim_one_divisor_multiplier_linear_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_u2 : (d : ℤ) * (u j1_fin * T_2_V + u j0_fin * S_2_V) = r * N_Γ * a i2_fin :=
    hlin.2.2.2.2.2.2.2.2.1
  have hd_u1 : (d : ℤ) * (u j1_fin * T_1_V + u j0_fin * S_1_V) = r * N_Γ * a i1_fin :=
    hlin.2.2.2.2.2.2.2.2.2.1
  have hd_u0 : (d : ℤ) * (u j1_fin * T_0_V + u j0_fin * S_0_V) = r * N_Γ * a i0_fin :=
    hlin.2.2.2.2.2.2.2.2.2.2.1
  have hcr_v := cubic_codim_one_cramer_and_cross_product_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hSv_12 : S_2 * v i1_fin - S_1 * v i2_fin = - r * a i2_fin * u j1_fin := hcr_v.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hNS2 : N_Γ * S_2 = (d : ℤ) * V_Γ := by
    dsimp [N_Γ, V_Γ, S_1, S_0, T_0] at hdv2 hdv1 hdv0 ⊢
    linear_combination - u j0_fin ^ 2 * hdv2 + u j0_fin * u j1_fin * hdv1 - u j1_fin ^ 2 * hdv0
  have hNT2 : N_Γ * T_2 = (d : ℤ) * W_Γ := by
    dsimp [N_Γ, W_Γ, S_1, S_0, T_0] at hdv2 hdv1 hdv0 ⊢
    linear_combination - (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * hdv2 -
      u j0_fin ^ 2 * hdv1 + u j0_fin * u j1_fin * hdv0
  have hNS1 : N_Γ * S_1 = (d : ℤ) * (W_Γ + P.coeff 2 * V_Γ) := by
    dsimp [S_1]; linear_combination hNT2 + P.coeff 2 * hNS2
  have hNT1 : N_Γ * T_1 = (d : ℤ) * U_Γ := by
    dsimp [N_Γ, U_Γ, S_1, S_0, T_0] at hdv2 hdv1 hdv0 ⊢
    linear_combination u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * hdv2 -
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * hdv1 -
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * hdv0
  have hNS0 : N_Γ * S_0 = (d : ℤ) * (U_Γ + P.coeff 1 * V_Γ) := by
    dsimp [S_0]; linear_combination hNT1 + P.coeff 1 * hNS2
  have hNT0 : N_Γ * T_0 = - (d : ℤ) * P.coeff 0 * V_Γ := by
    dsimp [T_0]; linear_combination - P.coeff 0 * hNS2
  have hNb2 : N_Γ * b i2_fin = W_Γ - V_Γ * N := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * hdb2 + hNT2 - N * hNS2
  have hNb1 : N_Γ * b i1_fin = U_Γ - (W_Γ + P.coeff 2 * V_Γ) * N := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * hdb1 + hNT1 - N * hNS1
  have hNb0 : N_Γ * b i0_fin = - P.coeff 0 * V_Γ - (U_Γ + P.coeff 1 * V_Γ) * N := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * hdb0 + hNT0 - N * hNS0
  have hGb_12 : (W_Γ + P.coeff 2 * V_Γ) * b i2_fin - V_Γ * b i1_fin =
      u j1_fin * T_2_V + u j0_fin * S_2_V := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - b i2_fin * hNS1 + b i1_fin * hNS2 + N_Γ * hcr_b_12 - hd_u2
  have hGb_02 : (U_Γ + P.coeff 1 * V_Γ) * b i2_fin - V_Γ * b i0_fin =
      - (u j1_fin * T_1_V + u j0_fin * S_1_V - P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V)) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - b i2_fin * hNS0 + b i0_fin * hNS2 + N_Γ * hcr_b_02 + hd_u1 - P.coeff 2 * hd_u2
  have hGb_01 : (U_Γ + P.coeff 1 * V_Γ) * b i1_fin - (W_Γ + P.coeff 2 * V_Γ) * b i0_fin =
      u j1_fin * T_0_V + u j0_fin * S_0_V - P.coeff 1 * (u j1_fin * T_2_V + u j0_fin * S_2_V) -
        P.coeff 2 * (u j1_fin * T_1_V + u j0_fin * S_1_V - P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V)) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - b i1_fin * hNS0 + b i0_fin * hNS1 + N_Γ * hcr_b_01 -
      hd_u0 + P.coeff 1 * hd_u2 + P.coeff 2 * (hd_u1 - P.coeff 2 * hd_u2)
  have hVG_quad : V_Γ * ((N + P.coeff 2) * b i2_fin - b i1_fin) + N_Γ * b i2_fin ^ 2 =
      u j1_fin * T_2_V + u j0_fin * S_2_V := by
    linear_combination hGb_12 + b i2_fin * hNb2
  have hΔT2 : Δ_v * T_2 = - (L_1 - P.coeff 2 * L_2) := by
    dsimp [S_1] at h7
    linear_combination h7 - P.coeff 2 * h8
  have hΔT2V : Δ_v * T_2_V = F_P (v i1_fin) (v i2_fin) * (a i1_fin - P.coeff 2 * a i2_fin) +
      r * u j1_fin * v i2_fin * (v i1_fin - P.coeff 2 * v i2_fin) := by
    dsimp [T_2_V, F_P, Δ_v] at h5 ⊢
    linear_combination (v i2_fin * P.coeff 2 - v i1_fin) * h5
  have hv_S2_b2 : (v i1_fin - P.coeff 2 * v i2_fin - v i2_fin * N) * S_2 - (d : ℤ) * v i2_fin * b i2_fin =
      - r * u j1_fin * a i2_fin := by
    dsimp [S_1] at hSv_12
    linear_combination hSv_12 - v i2_fin * hdb2
  have hrec_L : L_2 * (N + P.coeff 2) - Δ_v * (d : ℤ) * b i2_fin = L_1 := by
    linear_combination - Δ_v * hdb2 - hΔT2 + N * h8
  have hb_L : L_2 * b i1_fin - L_1 * b i2_fin = r * a i2_fin * Δ_v := by
    linear_combination - b i2_fin * h7 + b i1_fin * h8 + Δ_v * hcr_b_12
  have hFP_L : F_P L_1 L_2 = F_P (a i1_fin) (a i2_fin) * (Δ_v ^ 3 * (d : ℤ) * r) := by
    have hFP_id : F_P L_1 L_2 =
        F_P (a i1_fin) (a i2_fin) *
          (F_P (a i1_fin) (a i2_fin) ^ 2 * F_P (v i1_fin) (v i2_fin) +
            r * u j1_fin * a i2_fin * F_P (a i1_fin) (a i2_fin) *
              (a i1_fin * (3 * v i1_fin ^ 2 - 4 * P.coeff 2 * v i1_fin * v i2_fin + (P.coeff 2 ^ 2 + P.coeff 1) * v i2_fin ^ 2) +
                a i2_fin * (- 2 * P.coeff 2 * v i1_fin ^ 2 + 2 * (P.coeff 2 ^ 2 + P.coeff 1) * v i1_fin * v i2_fin -
                  3 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * v i2_fin ^ 2)) +
            r ^ 2 * u j1_fin ^ 2 * a i2_fin ^ 2 *
              (v i1_fin * (3 * a i1_fin ^ 2 - 4 * P.coeff 2 * a i1_fin * a i2_fin + (P.coeff 2 ^ 2 + P.coeff 1) * a i2_fin ^ 2) +
                v i2_fin * (- 2 * P.coeff 2 * a i1_fin ^ 2 + 2 * (P.coeff 2 ^ 2 + P.coeff 1) * a i1_fin * a i2_fin -
                  3 * (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 2)) +
            r ^ 3 * u j1_fin ^ 3 * a i2_fin ^ 3) := by
      dsimp [L_1, L_2, F_P]; ring
    rw [hFP_id, ← h12]
  exact ⟨hNS2, hNT2, hNS1, hNT1, hNS0, hNT0, hNb2, hNb1, hNb0, hGb_12, hGb_02, hGb_01,
    hVG_quad, hΔT2, hΔT2V, hv_S2_b2, hrec_L, hb_L, hFP_L⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional `d, a`-Free Dual Norm Reconstruction and Cauchy-Binet Elimination (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]`, `d ≠ 0`, `r ≠ 0`, primal-dual pair `(a, b)`, and
codimension-1 multiplier `(u, v)` satisfying `A * V - C r * Γ = P * Q_AV`, without assuming
`Δ_v ≠ 0`, `u₁ ≠ 0`, or `N_Γ ≠ 0`:
1. Direct `d`-free reconstruction of `a` from `(u, v, r)`:
   `N_P(v₀, v₁, v₂) * a₂ = r * (u₁ * T_{2,V} + u₀ * S_{2,V})`,
   `N_P(v₀, v₁, v₂) * a₁ = r * (u₁ * T_{1,V} + u₀ * S_{1,V})`,
   `N_P(v₀, v₁, v₂) * a₀ = r * (u₁ * T_{0,V} + u₀ * S_{0,V})`.
2. Direct `d, a, r`-free Cauchy-Binet cross-product identities for `N_Γ • (b × v)`:
   `N_Γ * (b₁ * v₂ - b₂ * v₁) = - (u₀ + u₁ * N) * (u₁ * T_{2,V} + u₀ * S_{2,V})`,
   `N_Γ * (b₀ * v₂ - b₂ * v₀) = (u₀ + u₁ * N) * (u₁ * T_{1,V} + u₀ * S_{1,V} - P.coeff 2 * (u₁ * T_{2,V} + u₀ * S_{2,V}))`,
   `N_Γ * (b₀ * v₁ - b₁ * v₀) = - (u₀ + u₁ * N) * (u₁ * T_{0,V} + u₀ * S_{0,V} - P.coeff 1 * (u₁ * T_{2,V} + u₀ * S_{2,V}) - P.coeff 2 * (u₁ * T_{1,V} + u₀ * S_{1,V} - P.coeff 2 * (u₁ * T_{2,V} + u₀ * S_{2,V})))`.
3. Direct `d, a, r`-free resultant identities for `(V_Γ, W_Γ, U_Γ)`:
   `(u₀ + u₁ * N) * V_Γ = N_Γ * (v₂ - u₁ * b₂)`,
   `(u₀ + u₁ * N) * (W_Γ + P.coeff 2 * V_Γ) = N_Γ * (v₁ - u₁ * b₁)`,
   `(u₀ + u₁ * N) * (U_Γ + P.coeff 1 * V_Γ) = N_Γ * (v₀ - u₁ * b₀)`,
   `(u₀ + u₁ * N) * W_Γ = N_Γ * (u₀ * b₂ + N * v₂)`,
   `(u₀ + u₁ * N) * U_Γ = N_Γ * (u₀ * b₁ + N * v₁)`. -/
lemma cubic_codim_one_dual_norm_and_cross_elimination
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin = r * (u j1_fin * T_2_V + u j0_fin * S_2_V) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = r * (u j1_fin * T_1_V + u j0_fin * S_1_V) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin = r * (u j1_fin * T_0_V + u j0_fin * S_0_V) ∧
    N_Γ * (b i1_fin * v i2_fin - b i2_fin * v i1_fin) =
      - (u j0_fin + u j1_fin * N) * (u j1_fin * T_2_V + u j0_fin * S_2_V) ∧
    N_Γ * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) =
      (u j0_fin + u j1_fin * N) * (u j1_fin * T_1_V + u j0_fin * S_1_V -
        P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V)) ∧
    N_Γ * (b i0_fin * v i1_fin - b i1_fin * v i0_fin) =
      - (u j0_fin + u j1_fin * N) * (u j1_fin * T_0_V + u j0_fin * S_0_V -
        P.coeff 1 * (u j1_fin * T_2_V + u j0_fin * S_2_V) -
        P.coeff 2 * (u j1_fin * T_1_V + u j0_fin * S_1_V - P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V))) ∧
    (u j0_fin + u j1_fin * N) * V_Γ = N_Γ * (v i2_fin - u j1_fin * b i2_fin) ∧
    (u j0_fin + u j1_fin * N) * (W_Γ + P.coeff 2 * V_Γ) = N_Γ * (v i1_fin - u j1_fin * b i1_fin) ∧
    (u j0_fin + u j1_fin * N) * (U_Γ + P.coeff 1 * V_Γ) = N_Γ * (v i0_fin - u j1_fin * b i0_fin) ∧
    (u j0_fin + u j1_fin * N) * W_Γ = N_Γ * (u j0_fin * b i2_fin + N * v i2_fin) ∧
    (u j0_fin + u j1_fin * N) * U_Γ = N_Γ * (u j0_fin * b i1_fin + N * v i1_fin) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb
  have hcb := cubic_unscaled_codim_one_cauchy_binet_and_resultant_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have huS2 := hcb.2.2.2.1
  have huS1 := hcb.2.2.2.2.1
  have huS0 := hcb.2.2.2.2.2.1
  have huT2 := hcb.2.2.2.2.2.2.1
  have huT1 := hcb.2.2.2.2.2.2.2.1
  have hcb_12 := hcb.2.2.2.2.2.2.2.2.2.1
  have hcb_02 := hcb.2.2.2.2.2.2.2.2.2.2.1
  have hcb_01 := hcb.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_NPv : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ :=
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlin := cubic_codim_one_divisor_multiplier_linear_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_u2 : (d : ℤ) * (u j1_fin * T_2_V + u j0_fin * S_2_V) = r * N_Γ * a i2_fin :=
    hlin.2.2.2.2.2.2.2.2.1
  have hd_u1 : (d : ℤ) * (u j1_fin * T_1_V + u j0_fin * S_1_V) = r * N_Γ * a i1_fin :=
    hlin.2.2.2.2.2.2.2.2.2.1
  have hd_u0 : (d : ℤ) * (u j1_fin * T_0_V + u j0_fin * S_0_V) = r * N_Γ * a i0_fin :=
    hlin.2.2.2.2.2.2.2.2.2.2.1
  have hgam := cubic_codim_one_gamma_adjugate_and_root_reciprocity_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hNS2 := hgam.1
  have hNT2 := hgam.2.1
  have hNS1 := hgam.2.2.1
  have hNT1 := hgam.2.2.2.1
  have hNS0 := hgam.2.2.2.2.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have ha2_rec : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin =
      r * (u j1_fin * T_2_V + u j0_fin * S_2_V) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination a i2_fin * hd_NPv - r * hd_u2
  have ha1_rec : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin =
      r * (u j1_fin * T_1_V + u j0_fin * S_1_V) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination a i1_fin * hd_NPv - r * hd_u1
  have ha0_rec : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin =
      r * (u j1_fin * T_0_V + u j0_fin * S_0_V) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination a i0_fin * hd_NPv - r * hd_u0
  have hNG_cb12 : N_Γ * (b i1_fin * v i2_fin - b i2_fin * v i1_fin) =
      - (u j0_fin + u j1_fin * N) * (u j1_fin * T_2_V + u j0_fin * S_2_V) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * hcb_12 + (u j0_fin + u j1_fin * N) * hd_u2
  have hNG_cb02 : N_Γ * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) =
      (u j0_fin + u j1_fin * N) * (u j1_fin * T_1_V + u j0_fin * S_1_V -
        P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V)) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * hcb_02 - (u j0_fin + u j1_fin * N) * (hd_u1 - P.coeff 2 * hd_u2)
  have hNG_cb01 : N_Γ * (b i0_fin * v i1_fin - b i1_fin * v i0_fin) =
      - (u j0_fin + u j1_fin * N) * (u j1_fin * T_0_V + u j0_fin * S_0_V -
        P.coeff 1 * (u j1_fin * T_2_V + u j0_fin * S_2_V) -
        P.coeff 2 * (u j1_fin * T_1_V + u j0_fin * S_1_V - P.coeff 2 * (u j1_fin * T_2_V + u j0_fin * S_2_V))) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * hcb_01 + (u j0_fin + u j1_fin * N) *
      (hd_u0 - P.coeff 1 * hd_u2 - P.coeff 2 * (hd_u1 - P.coeff 2 * hd_u2))
  have hres_V : (u j0_fin + u j1_fin * N) * V_Γ = N_Γ * (v i2_fin - u j1_fin * b i2_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * huS2 - (u j0_fin + u j1_fin * N) * hNS2
  have hres_S1 : (u j0_fin + u j1_fin * N) * (W_Γ + P.coeff 2 * V_Γ) =
      N_Γ * (v i1_fin - u j1_fin * b i1_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * huS1 - (u j0_fin + u j1_fin * N) * hNS1
  have hres_S0 : (u j0_fin + u j1_fin * N) * (U_Γ + P.coeff 1 * V_Γ) =
      N_Γ * (v i0_fin - u j1_fin * b i0_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * huS0 - (u j0_fin + u j1_fin * N) * hNS0
  have hres_W : (u j0_fin + u j1_fin * N) * W_Γ = N_Γ * (u j0_fin * b i2_fin + N * v i2_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * huT2 - (u j0_fin + u j1_fin * N) * hNT2
  have hres_U : (u j0_fin + u j1_fin * N) * U_Γ = N_Γ * (u j0_fin * b i1_fin + N * v i1_fin) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination N_Γ * huT1 - (u j0_fin + u j1_fin * N) * hNT1
  exact ⟨ha2_rec, ha1_rec, ha0_rec, hNG_cb12, hNG_cb02, hNG_cb01,
    hres_V, hres_S1, hres_S0, hres_W, hres_U⟩

/-- **Unconditional `a`-Free Uniqueness of `(a, b, d, N, Q_AB, Q_AV)` from `(r, u, v, b₂)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), when `r ≠ 0`,
`N_Γ = u₀ ^ 3 - P.coeff 2 * u₀ ^ 2 * u₁ + P.coeff 1 * u₀ * u₁ ^ 2 - P.coeff 0 * u₁ ^ 3 ≠ 0`,
and `V_Γ = u₀ ^ 2 * v₂ - u₀ * u₁ * v₁ + u₁ ^ 2 * v₀ ≠ 0`, the tuple `(r, u, v, b₂)` ALONE
(without knowing any coordinate of `a` or assuming `Δ_v ≠ 0`) uniquely determines
`a, b, d, N, Q_AB, Q_AV`! -/
theorem unique_of_cubic_codim_one_uv_and_b2
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r : ℤ) (hr : r ≠ 0)
    (a₁ b₁ v₁ a₂ b₂ v₂ : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₁ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₂ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hu_eq : u₁ = u₂)
    (hv_eq : v₁ = v₂)
    (hb2 : b₁ ⟨2, by omega⟩ = b₂ ⟨2, by omega⟩)
    (hN_Γ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 ≠ 0)
    (hV_Γ : u₁ ⟨0, by omega⟩ ^ 2 * v₁ ⟨2, by omega⟩ -
      u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ * v₁ ⟨1, by omega⟩ +
      u₁ ⟨1, by omega⟩ ^ 2 * v₁ ⟨0, by omega⟩ ≠ 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  subst hu_eq hv_eq
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v₁ u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a₂ b₂ v₁ u₁ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hd_NPv₁ := hcr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_NPv₂ := hcr₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr2_NG_ne : r ^ 2 * (u₁ j0_fin ^ 3 - P.coeff 2 * u₁ j0_fin ^ 2 * u₁ j1_fin +
      P.coeff 1 * u₁ j0_fin * u₁ j1_fin ^ 2 - P.coeff 0 * u₁ j1_fin ^ 3) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr) hN_Γ
  have hNPv_ne : (v₁ i0_fin ^ 3 - P.coeff 2 * v₁ i0_fin ^ 2 * v₁ i1_fin +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * v₁ i0_fin ^ 2 * v₁ i2_fin +
      P.coeff 1 * v₁ i0_fin * v₁ i1_fin ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * v₁ i0_fin * v₁ i1_fin * v₁ i2_fin +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * v₁ i0_fin * v₁ i2_fin ^ 2 -
      P.coeff 0 * v₁ i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * v₁ i1_fin ^ 2 * v₁ i2_fin -
      P.coeff 0 * P.coeff 1 * v₁ i1_fin * v₁ i2_fin ^ 2 + P.coeff 0 ^ 2 * v₁ i2_fin ^ 3) ≠ 0 := by
    intro h0
    apply hr2_NG_ne
    linear_combination - hd_NPv₁ + (d₁ : ℤ) * h0
  have hd_eq : d₁ = d₂ := by
    apply Nat.cast_injective (R := ℤ)
    apply mul_right_cancel₀ hNPv_ne
    linear_combination hd_NPv₁ - hd_NPv₂
  subst hd_eq
  have helim₁ := cubic_codim_one_dual_norm_and_cross_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v₁ u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have helim₂ := cubic_codim_one_dual_norm_and_cross_elimination
    hmonic hdeg3 d₁ hd₁ N₂ r hr a₂ b₂ v₁ u₁ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have ha2 : a₁ i2_fin = a₂ i2_fin := by
    apply mul_left_cancel₀ hNPv_ne
    linear_combination helim₁.1 - helim₂.1
  have ha1 : a₁ i1_fin = a₂ i1_fin := by
    apply mul_left_cancel₀ hNPv_ne
    linear_combination helim₁.2.1 - helim₂.2.1
  have ha0 : a₁ i0_fin = a₂ i0_fin := by
    apply mul_left_cancel₀ hNPv_ne
    linear_combination helim₁.2.2.1 - helim₂.2.2.1
  have ha_eq : a₁ = a₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact ha0
    · exact ha1
    · exact ha2
  subst ha_eq
  have hgam₁ := cubic_codim_one_gamma_adjugate_and_root_reciprocity_system
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v₁ u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hgam₂ := cubic_codim_one_gamma_adjugate_and_root_reciprocity_system
    hmonic hdeg3 d₁ hd₁ N₂ r hr a₁ b₂ v₁ u₁ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hNb2_1 := hgam₁.2.2.2.2.2.2.1
  have hNb2_2 := hgam₂.2.2.2.2.2.2.1
  have hN_eq : N₁ = N₂ := by
    apply mul_left_cancel₀ hV_Γ
    have hb2' : b₁ i2_fin = b₂ i2_fin := hb2
    rw [hb2'] at hNb2_1
    linear_combination hNb2_1 - hNb2_2
  subst hN_eq
  have hd_ne : (d₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
  have hb_eq : b₁ = b₂ := by
    ext i
    let i_pb : Fin (AdjoinRoot.powerBasis' hmonic).dim :=
      i.cast (AdjoinRoot.powerBasis'_dim hmonic).symm
    have hi_cast : i_pb.cast (AdjoinRoot.powerBasis'_dim hmonic) = i := by ext; rfl
    have h1 := hdb₁ i_pb
    have h2 := hdb₂ i_pb
    rw [hi_cast] at h1 h2
    apply mul_right_cancel₀ hd_ne
    linarith
  subst hb_eq
  have hQAB_eq : Q_AB₁ = Q_AB₂ := by
    have hPQ : P * Q_AB₁ = P * Q_AB₂ := by
      rw [← hQ_AB₁, ← hQ_AB₂]
    exact mul_left_cancel₀ hmonic.ne_zero hPQ
  have hQAV_eq : Q_AV₁ = Q_AV₂ := by
    have hPQ : P * Q_AV₁ = P * Q_AV₂ := by
      rw [← hQ_AV₁, ← hQ_AV₂]
    exact mul_left_cancel₀ hmonic.ne_zero hPQ
  exact ⟨rfl, rfl, rfl, rfl, hQAB_eq, hQAV_eq⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Cubic `Γ`-Adjugate Matrix Syzygies, Direct `b₀, b₁` Reconstruction, and Root-Polynomial Evaluation in `(u, v, b₂)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), any root factorization
`A * B - C r * (X - C N) = P * Q_AB`, and any codimension-1 multiplier `(u, v)` satisfying
`A * V - C r * Γ = P * Q_AV`, let `A_{i,Γ} := u₁ * T_{i,V} + u₀ * S_{i,V}` for `i = 0, 1, 2`.
Then unconditionally (without assuming `Δ_v ≠ 0`, `u₁ ≠ 0`, `N_Γ ≠ 0`, or `V_Γ ≠ 0`):
1. Universal `(u, v)`-adjugate syzygies of `η_Γ = (U_Γ + P₁ V_Γ) + (W_Γ + P₂ V_Γ) θ + V_Γ θ²`:
   `W_Γ * (W_Γ + P.coeff 2 * V_Γ) - U_Γ * V_Γ = N_Γ * A_{2,Γ}`,
   `- U_Γ * W_Γ - P.coeff 1 * W_Γ * V_Γ - P.coeff 0 * V_Γ ^ 2 = N_Γ * (A_{1,Γ} - P.coeff 2 * A_{2,Γ})`,
   `U_Γ ^ 2 - P.coeff 2 * U_Γ * W_Γ + P.coeff 1 * W_Γ ^ 2 + P.coeff 0 * V_Γ * W_Γ = N_Γ * A_{0,Γ}`,
   `W_Γ ^ 3 + P.coeff 2 * W_Γ ^ 2 * V_Γ + P.coeff 1 * W_Γ * V_Γ ^ 2 + P.coeff 0 * V_Γ ^ 3 = N_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_{2,Γ} - V_Γ * A_{1,Γ})`,
   `A_{2,Γ} * W_Γ ^ 2 + A_{1,Γ} * W_Γ * V_Γ + A_{0,Γ} * V_Γ ^ 2 = N_Γ * A_{2,Γ} ^ 2`,
   `F_P(A_{1,Γ}, A_{2,Γ}) = N_P(v₀, v₁, v₂) * (V_Γ * A_{1,Γ} - (W_Γ + P.coeff 2 * V_Γ) * A_{2,Γ})`.
2. Direct `d, a, N, r, N_Γ`-free reconstruction of `(b₀, b₁)` from `(u, v, b₂)`:
   `V_Γ * b₁ = (W_Γ + P.coeff 2 * V_Γ) * b₂ - A_{2,Γ}`,
   `V_Γ * b₀ = (U_Γ + P.coeff 1 * V_Γ) * b₂ + A_{1,Γ} - P.coeff 2 * A_{2,Γ}`,
   `(U_Γ + P.coeff 1 * V_Γ) * b₁ - (W_Γ + P.coeff 2 * V_Γ) * b₀ = A_{0,Γ} - P.coeff 1 * A_{2,Γ} - P.coeff 2 * (A_{1,Γ} - P.coeff 2 * A_{2,Γ})`.
3. Direct `d, a, r`-free root-polynomial evaluations for `B(N)` and `P(N)` in terms of `(u, v, b₂)`:
   `N_Γ * (b₀ + b₁ * N + b₂ * N ^ 2) = - V_Γ * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0)`,
   `V_Γ ^ 2 * (b₀ + b₁ * N + b₂ * N ^ 2) = V_Γ * A_{1,Γ} - (W_Γ + P.coeff 2 * V_Γ) * A_{2,Γ} + b₂ * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) - N_Γ * b₂ ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) + N_Γ ^ 2 * b₂ ^ 3`,
   `V_Γ ^ 3 * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) = N_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_{2,Γ} - V_Γ * A_{1,Γ} - b₂ * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) + N_Γ * b₂ ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * b₂ ^ 3)`. -/
lemma cubic_codim_one_gamma_matrix_and_root_poly_identities
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let F_P : ℤ → ℤ → ℤ := fun u1 u2 ↦
      u1 ^ 3 - 2 * P.coeff 2 * u1 ^ 2 * u2 +
      (P.coeff 2 ^ 2 + P.coeff 1) * u1 * u2 ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * u2 ^ 3
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    W_Γ * (W_Γ + P.coeff 2 * V_Γ) - U_Γ * V_Γ = N_Γ * A_2_Γ ∧
    - U_Γ * W_Γ - P.coeff 1 * W_Γ * V_Γ - P.coeff 0 * V_Γ ^ 2 =
      N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) ∧
    U_Γ ^ 2 - P.coeff 2 * U_Γ * W_Γ + P.coeff 1 * W_Γ ^ 2 + P.coeff 0 * V_Γ * W_Γ =
      N_Γ * A_0_Γ ∧
    W_Γ ^ 3 + P.coeff 2 * W_Γ ^ 2 * V_Γ + P.coeff 1 * W_Γ * V_Γ ^ 2 + P.coeff 0 * V_Γ ^ 3 =
      N_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ) ∧
    A_2_Γ * W_Γ ^ 2 + A_1_Γ * W_Γ * V_Γ + A_0_Γ * V_Γ ^ 2 = N_Γ * A_2_Γ ^ 2 ∧
    F_P A_1_Γ A_2_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) *
      (V_Γ * A_1_Γ - (W_Γ + P.coeff 2 * V_Γ) * A_2_Γ) ∧
    V_Γ * b i1_fin = (W_Γ + P.coeff 2 * V_Γ) * b i2_fin - A_2_Γ ∧
    V_Γ * b i0_fin = (U_Γ + P.coeff 1 * V_Γ) * b i2_fin + A_1_Γ - P.coeff 2 * A_2_Γ ∧
    (U_Γ + P.coeff 1 * V_Γ) * b i1_fin - (W_Γ + P.coeff 2 * V_Γ) * b i0_fin =
      A_0_Γ - P.coeff 1 * A_2_Γ - P.coeff 2 * (A_1_Γ - P.coeff 2 * A_2_Γ) ∧
    N_Γ * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) =
      - V_Γ * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) ∧
    V_Γ ^ 2 * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) =
      V_Γ * A_1_Γ - (W_Γ + P.coeff 2 * V_Γ) * A_2_Γ +
      b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) -
      N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) + N_Γ ^ 2 * b i2_fin ^ 3 ∧
    V_Γ ^ 3 * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) =
      N_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ -
        b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) +
        N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * b i2_fin ^ 3) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ F_P N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb
  have h1 : W_Γ * (W_Γ + P.coeff 2 * V_Γ) - U_Γ * V_Γ = N_Γ * A_2_Γ := by
    dsimp [W_Γ, V_Γ, U_Γ, N_Γ, A_2_Γ, T_2_V, S_2_V]
    ring
  have h2 : - U_Γ * W_Γ - P.coeff 1 * W_Γ * V_Γ - P.coeff 0 * V_Γ ^ 2 =
      N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) := by
    dsimp [W_Γ, V_Γ, U_Γ, N_Γ, A_1_Γ, A_2_Γ, T_1_V, S_1_V, T_2_V, S_2_V]
    ring
  have h3 : U_Γ ^ 2 - P.coeff 2 * U_Γ * W_Γ + P.coeff 1 * W_Γ ^ 2 + P.coeff 0 * V_Γ * W_Γ =
      N_Γ * A_0_Γ := by
    dsimp [W_Γ, V_Γ, U_Γ, N_Γ, A_0_Γ, T_0_V, S_0_V, T_1_V, T_2_V, S_2_V]
    ring
  have h4 : W_Γ ^ 3 + P.coeff 2 * W_Γ ^ 2 * V_Γ + P.coeff 1 * W_Γ * V_Γ ^ 2 + P.coeff 0 * V_Γ ^ 3 =
      N_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ) := by
    linear_combination W_Γ * h1 - V_Γ * h2
  have h5 : A_2_Γ * W_Γ ^ 2 + A_1_Γ * W_Γ * V_Γ + A_0_Γ * V_Γ ^ 2 = N_Γ * A_2_Γ ^ 2 := by
    dsimp [W_Γ, V_Γ, N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]
    ring
  have hgam := cubic_codim_one_gamma_adjugate_and_root_reciprocity_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hNS2 := hgam.1
  have hNS1 := hgam.2.2.1
  have hNS0 := hgam.2.2.2.2.1
  have hNb2 := hgam.2.2.2.2.2.2.1
  have hNb1 := hgam.2.2.2.2.2.2.2.1
  have hNb0 := hgam.2.2.2.2.2.2.2.2.1
  have hb12_gam := hgam.2.2.2.2.2.2.2.2.2.1
  have hlin := cubic_codim_one_divisor_multiplier_linear_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_u2 : (d : ℤ) * A_2_Γ = r * N_Γ * a i2_fin := hlin.2.2.2.2.2.2.2.2.1
  have hd_u1 : (d : ℤ) * A_1_Γ = r * N_Γ * a i1_fin := hlin.2.2.2.2.2.2.2.2.2.1
  have hd_u0 : (d : ℤ) * A_0_Γ = r * N_Γ * a i0_fin := hlin.2.2.2.2.2.2.2.2.2.2.1
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_NPv : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ :=
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hadj := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have h11_1 := hadj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h11_2 := hadj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
    a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
  let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
    P.coeff 0 * a i2_fin ^ 2
  let S_1 : ℤ := T_2 + P.coeff 2 * S_2
  have haS_FP : a i2_fin * S_1 - a i1_fin * S_2 = - F_P (a i1_fin) (a i2_fin) := by
    dsimp [S_1, T_2, S_2, F_P]
    ring
  have h6 : F_P A_1_Γ A_2_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) *
      (V_Γ * A_1_Γ - (W_Γ + P.coeff 2 * V_Γ) * A_2_Γ) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hd_ne)
    have h_alg : ∀ (D R NG A1 A2 a1 a2 NP V W S1 S2 : ℤ),
        D * A2 = R * NG * a2 →
        D * A1 = R * NG * a1 →
        D * NP = R ^ 2 * NG →
        NG * S2 = D * V →
        NG * S1 = D * (W + P.coeff 2 * V) →
        a2 * S1 - a1 * S2 = - (a1 ^ 3 - 2 * P.coeff 2 * a1 ^ 2 * a2 +
          (P.coeff 2 ^ 2 + P.coeff 1) * a1 * a2 ^ 2 -
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a2 ^ 3) →
        D ^ 3 * (A1 ^ 3 - 2 * P.coeff 2 * A1 ^ 2 * A2 +
          (P.coeff 2 ^ 2 + P.coeff 1) * A1 * A2 ^ 2 -
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * A2 ^ 3) =
        D ^ 3 * (NP * (V * A1 - (W + P.coeff 2 * V) * A2)) := by
      intro D R NG A1 A2 a1 a2 NP V W S1 S2 hA2 hA1 hNP hS2 hS1 haS
      linear_combination
        (A1 ^ 2 * D ^ 2 + A1 * a1 * D * R * NG + a1 ^ 2 * R ^ 2 * NG ^ 2 -
          2 * P.coeff 2 * A2 * D * (A1 * D + a1 * R * NG) +
          (P.coeff 2 ^ 2 + P.coeff 1) * A2 ^ 2 * D ^ 2) * hA1 +
        (- 2 * P.coeff 2 * a1 ^ 2 * R ^ 2 * NG ^ 2 +
          (P.coeff 2 ^ 2 + P.coeff 1) * a1 * R * NG * (A2 * D + a2 * R * NG) -
          (P.coeff 1 * P.coeff 2 - P.coeff 0) *
            (A2 ^ 2 * D ^ 2 + A2 * a2 * D * R * NG + a2 ^ 2 * R ^ 2 * NG ^ 2)) * hA2 -
        R * NG ^ 2 * (a1 ^ 3 - 2 * P.coeff 2 * a1 ^ 2 * a2 +
          (P.coeff 2 ^ 2 + P.coeff 1) * a1 * a2 ^ 2 -
          (P.coeff 1 * P.coeff 2 - P.coeff 0) * a2 ^ 3) * hNP -
        D * NP * (- D * A1 * hS2 + D * A2 * hS1 + NG * S2 * hA1 - NG * S1 * hA2 - R * NG ^ 2 * haS)
    exact h_alg (d : ℤ) r N_Γ A_1_Γ A_2_Γ (a i1_fin) (a i2_fin)
      (N_P (v i0_fin) (v i1_fin) (v i2_fin)) V_Γ W_Γ S_1 S_2
      hd_u2 hd_u1 hd_NPv hNS2 hNS1 haS_FP
  have h7 : V_Γ * b i1_fin = (W_Γ + P.coeff 2 * V_Γ) * b i2_fin - A_2_Γ := by
    linear_combination - hb12_gam
  have h8 : V_Γ * b i0_fin = (U_Γ + P.coeff 1 * V_Γ) * b i2_fin + A_1_Γ - P.coeff 2 * A_2_Γ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination
      - N_Γ * h11_1 + b i2_fin * hNS0 - b i0_fin * hNS2 - hd_u1 + P.coeff 2 * hd_u2
  have h9 : (U_Γ + P.coeff 1 * V_Γ) * b i1_fin - (W_Γ + P.coeff 2 * V_Γ) * b i0_fin =
      A_0_Γ - P.coeff 1 * A_2_Γ - P.coeff 2 * (A_1_Γ - P.coeff 2 * A_2_Γ) := by
    apply mul_left_cancel₀ hd_ne
    linear_combination
      N_Γ * h11_2 - b i1_fin * hNS0 + b i0_fin * hNS1 -
      hd_u0 + P.coeff 1 * hd_u2 + P.coeff 2 * (hd_u1 - P.coeff 2 * hd_u2)
  have h10 : N_Γ * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) =
      - V_Γ * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
    linear_combination hNb0 + N * hNb1 + N ^ 2 * hNb2
  have h11 : V_Γ ^ 2 * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) =
      V_Γ * A_1_Γ - (W_Γ + P.coeff 2 * V_Γ) * A_2_Γ +
      b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) -
      N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) + N_Γ ^ 2 * b i2_fin ^ 3 := by
    have h11_alg : ∀ (V W U NG A1 A2 b0 b1 b2 : ℤ),
        W * (W + P.coeff 2 * V) - U * V = NG * A2 →
        V * b1 = (W + P.coeff 2 * V) * b2 - A2 →
        V * b0 = (U + P.coeff 1 * V) * b2 + A1 - P.coeff 2 * A2 →
        NG * b2 = W - V * N →
        V ^ 2 * (b0 + b1 * N + b2 * N ^ 2) =
          V * A1 - (W + P.coeff 2 * V) * A2 +
          b2 * (3 * W ^ 2 + 2 * P.coeff 2 * W * V + P.coeff 1 * V ^ 2) -
          NG * b2 ^ 2 * (3 * W + P.coeff 2 * V) + NG ^ 2 * b2 ^ 3 := by
      intro V W U NG A1 A2 b0 b1 b2 e1 e7 e8 eNb2
      linear_combination
        V * e8 + V * N * e7 +
        ((W + P.coeff 2 * V) * b2 - A2 + (V * N + W - NG * b2) * b2) * eNb2 -
        b2 * e1
    exact h11_alg V_Γ W_Γ U_Γ N_Γ A_1_Γ A_2_Γ (b i0_fin) (b i1_fin) (b i2_fin) h1 h7 h8 hNb2
  have h12 : V_Γ ^ 3 * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) =
      N_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ -
        b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) +
        N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * b i2_fin ^ 3) := by
    have h12_alg : ∀ (V NG B P_ev A1 A2 W b2 : ℤ),
        NG * B = - V * P_ev →
        V ^ 2 * B = V * A1 - (W + P.coeff 2 * V) * A2 +
          b2 * (3 * W ^ 2 + 2 * P.coeff 2 * W * V + P.coeff 1 * V ^ 2) -
          NG * b2 ^ 2 * (3 * W + P.coeff 2 * V) + NG ^ 2 * b2 ^ 3 →
        V ^ 3 * P_ev = NG * ((W + P.coeff 2 * V) * A2 - V * A1 -
          b2 * (3 * W ^ 2 + 2 * P.coeff 2 * W * V + P.coeff 1 * V ^ 2) +
          NG * b2 ^ 2 * (3 * W + P.coeff 2 * V) - NG ^ 2 * b2 ^ 3) := by
      intro V NG B P_ev A1 A2 W b2 hB1 hB2
      linear_combination V ^ 2 * hB1 - NG * hB2
    exact h12_alg V_Γ N_Γ (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2)
      (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) A_1_Γ A_2_Γ W_Γ (b i2_fin) h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Cubic Dual Adjugate `(S_{2,dual}, T_{2,dual})`, Dual Norm `N_P(b)`, and Quotient `Q_AB(N)` Elimination in `(u, v, b₂)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), any root factorization
`A * B - C r * (X - C N) = P * Q_AB`, and any codimension-1 multiplier `(u, v)` satisfying
`A * V - C r * Γ = P * Q_AV`, let `A_{i,Γ} := u₁ * T_{i,V} + u₀ * S_{i,V}` for `i = 0, 1, 2`.
Then unconditionally (without assuming `Δ_v ≠ 0`, `u₁ ≠ 0`, `N_Γ ≠ 0`, or `V_Γ ≠ 0`):
1. `N_Γ * S_{2,dual} = A_{0,Γ} + A_{1,Γ} * N + A_{2,Γ} * N ^ 2`.
2. `V_Γ * (T_{2,dual} - S_{2,dual} * N) = A_{2,Γ} * (b₀ + b₁ * N + b₂ * N ^ 2)`.
3. `N_Γ * (T_{2,dual} - S_{2,dual} * N) = - A_{2,Γ} * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0)`.
4. `V_Γ * N_P(b₀, b₁, b₂) = N_P(v₀, v₁, v₂) * (b₀ + b₁ * N + b₂ * N ^ 2)`.
5. `V_Γ ^ 3 * N_P(b₀, b₁, b₂) = N_P(v₀, v₁, v₂) * (V_Γ * A_{1,Γ} - (W_Γ + P.coeff 2 * V_Γ) * A_{2,Γ} + b₂ * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) - N_Γ * b₂ ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) + N_Γ ^ 2 * b₂ ^ 3)`.
6. `V_Γ ^ 2 * S_{2,dual} = N_Γ * A_{2,Γ} * b₂ ^ 2 - (2 * W_Γ * A_{2,Γ} + V_Γ * A_{1,Γ}) * b₂ + A_{2,Γ} ^ 2`.
7. `V_Γ ^ 2 * T_{2,dual} = N_Γ * (A_{1,Γ} - P.coeff 2 * A_{2,Γ}) * b₂ ^ 2 + ((U_Γ + P.coeff 1 * V_Γ + P.coeff 2 * W_Γ) * A_{2,Γ} - W_Γ * A_{1,Γ}) * b₂ + (A_{1,Γ} - P.coeff 2 * A_{2,Γ}) * A_{2,Γ}`.
8. `(2 * W_Γ * A_{2,Γ} + V_Γ * A_{1,Γ}) ^ 2 - 4 * N_Γ * A_{2,Γ} ^ 3 = V_Γ ^ 2 * (A_{1,Γ} ^ 2 - 4 * A_{0,Γ} * A_{2,Γ})`.
9. `(d : ℤ) * (N_Γ * A_{2,Γ} * b₂ ^ 2 - (2 * W_Γ * A_{2,Γ} + V_Γ * A_{1,Γ}) * b₂ + A_{2,Γ} ^ 2) = r * V_Γ ^ 2 * (a₀ + a₁ * N + a₂ * N ^ 2)`.
10. `N_Γ * Q_AB.eval N = - V_Γ * (a₀ + a₁ * N + a₂ * N ^ 2)`.
11. `N_P(v₀, v₁, v₂) * V_Γ * Q_AB.eval N = - r * (N_Γ * A_{2,Γ} * b₂ ^ 2 - (2 * W_Γ * A_{2,Γ} + V_Γ * A_{1,Γ}) * b₂ + A_{2,Γ} ^ 2)`. -/
lemma cubic_codim_one_dual_adjugate_and_norm_b_identities
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    N_Γ * S_2_dual = A_0_Γ + A_1_Γ * N + A_2_Γ * N ^ 2 ∧
    V_Γ * (T_2_dual - S_2_dual * N) = A_2_Γ * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) ∧
    N_Γ * (T_2_dual - S_2_dual * N) = - A_2_Γ * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) ∧
    V_Γ * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) ∧
    V_Γ ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) *
        (V_Γ * A_1_Γ - (W_Γ + P.coeff 2 * V_Γ) * A_2_Γ +
          b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) -
          N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) + N_Γ ^ 2 * b i2_fin ^ 3) ∧
    V_Γ ^ 2 * S_2_dual = N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2 ∧
    V_Γ ^ 2 * T_2_dual =
      N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) * b i2_fin ^ 2 +
        ((U_Γ + P.coeff 1 * V_Γ + P.coeff 2 * W_Γ) * A_2_Γ - W_Γ * A_1_Γ) * b i2_fin +
        (A_1_Γ - P.coeff 2 * A_2_Γ) * A_2_Γ ∧
    (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) ^ 2 - 4 * N_Γ * A_2_Γ ^ 3 =
      V_Γ ^ 2 * (A_1_Γ ^ 2 - 4 * A_0_Γ * A_2_Γ) ∧
    (d : ℤ) * (N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2) =
      r * V_Γ ^ 2 * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) ∧
    N_Γ * Q_AB.eval N = - V_Γ * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * V_Γ * Q_AB.eval N =
      - r * (N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin S_2_dual T_2_dual S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb
  have hmat := cubic_codim_one_gamma_matrix_and_root_poly_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hm1 := hmat.1
  have hm2 := hmat.2.1
  have hm5 := hmat.2.2.2.2.1
  have hm7 := hmat.2.2.2.2.2.2.1
  have hm8 := hmat.2.2.2.2.2.2.2.1
  have hm9 := hmat.2.2.2.2.2.2.2.2.1
  have hm11 := hmat.2.2.2.2.2.2.2.2.2.2.1
  have hgam := cubic_codim_one_gamma_adjugate_and_root_reciprocity_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hNS2 := hgam.1
  have hNb2 := hgam.2.2.2.2.2.2.1
  have hNb1 := hgam.2.2.2.2.2.2.2.1
  have hNb0 := hgam.2.2.2.2.2.2.2.2.1
  have hlin := cubic_codim_one_divisor_multiplier_linear_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_u2 : (d : ℤ) * A_2_Γ = r * N_Γ * a i2_fin := hlin.2.2.2.2.2.2.2.2.1
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_NPv : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ :=
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdual := cubic_unscaled_dual_and_eval_identities
    hmonic hdeg3 d hd N r a b Q_AB hQ_AB hnorm_x hdb
  have hd_S2d := hdual.2.2.1
  have hd_T2d := hdual.2.2.2.2.1
  have hNPb_S2 := hdual.2.2.2.2.2.2.2.1
  have hd_QAB := hdual.2.2.2.2.2.2.2.2.2.2.1
  let e : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he0 : e 0 = i0_fin := by ext; rfl
  have he1 : e 1 = i1_fin := by ext; rfl
  have he2 : e 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ[X],
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hA_eval : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)).eval N =
      a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 := by
    rw [hsum3]
    change (C (a i0_fin) * X ^ 0 + C (a i1_fin) * X ^ 1 + C (a i2_fin) * X ^ 2).eval N = _
    simp only [pow_zero, mul_one, pow_one, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hB_eval : (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)).eval N =
      b i0_fin + b i1_fin * N + b i2_fin * N ^ 2 := by
    rw [hsum3]
    change (C (b i0_fin) * X ^ 0 + C (b i1_fin) * X ^ 1 + C (b i2_fin) * X ^ 2).eval N = _
    simp only [pow_zero, mul_one, pow_one, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hP_exp : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    ext k
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp
    · rcases eq_or_lt_of_le hk with rfl | hk'
      · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
        simp [hlead]
      · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  have hP_eval : P.eval N = N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hP_exp
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    exact hev
  rw [hA_eval] at hd_S2d hd_QAB
  rw [hB_eval] at hNPb_S2
  rw [hP_eval] at hd_T2d
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h1 : N_Γ * S_2_dual = A_0_Γ + A_1_Γ * N + A_2_Γ * N ^ 2 := by
    have h1_alg : ∀ (V W U NG A0 A1 A2 b0 b1 b2 : ℤ),
        NG * b1 = U - (W + P.coeff 2 * V) * N →
        NG * b2 = W - V * N →
        V * b1 = (W + P.coeff 2 * V) * b2 - A2 →
        V * b0 = (U + P.coeff 1 * V) * b2 + A1 - P.coeff 2 * A2 →
        (U + P.coeff 1 * V) * b1 - (W + P.coeff 2 * V) * b0 =
          A0 - P.coeff 1 * A2 - P.coeff 2 * (A1 - P.coeff 2 * A2) →
        NG * (b1 * (b1 - P.coeff 2 * b2) - b2 * (b0 - P.coeff 1 * b2)) =
          A0 + A1 * N + A2 * N ^ 2 := by
      intro V W U NG A0 A1 A2 b0 b1 b2 eNb1 eNb2 e7 e8 e9
      linear_combination
        (b1 - P.coeff 2 * b2 - b2 * N) * eNb1 -
        (b0 - P.coeff 1 * b2 - b1 * N) * eNb2 +
        e9 - (P.coeff 1 + P.coeff 2 * N + N ^ 2) * e7 + (P.coeff 2 + N) * e8
    exact h1_alg V_Γ W_Γ U_Γ N_Γ A_0_Γ A_1_Γ A_2_Γ (b i0_fin) (b i1_fin) (b i2_fin)
      hNb1 hNb2 hm7 hm8 hm9
  have h2 : V_Γ * (T_2_dual - S_2_dual * N) = A_2_Γ * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) := by
    have h2_alg : ∀ (V W U NG A2 b0 b1 b2 : ℤ),
        V * b1 = (W + P.coeff 2 * V) * b2 - A2 →
        NG * b2 = W - V * N →
        NG * b1 = U - (W + P.coeff 2 * V) * N →
        NG * b0 = - P.coeff 0 * V - (U + P.coeff 1 * V) * N →
        V * (b0 * (b2 * P.coeff 2 - b1) - P.coeff 0 * b2 ^ 2 -
          (b1 * (b1 - P.coeff 2 * b2) - b2 * (b0 - P.coeff 1 * b2)) * N) =
        A2 * (b0 + b1 * N + b2 * N ^ 2) := by
      intro V W U NG A2 b0 b1 b2 e7 eNb2 eNb1 eNb0
      linear_combination
        - (b0 + b1 * N + b2 * N ^ 2) * e7 +
        b2 * (b0 + b1 * N) * eNb2 -
        b2 ^ 2 * N * eNb1 -
        b2 ^ 2 * eNb0
    exact h2_alg V_Γ W_Γ U_Γ N_Γ A_2_Γ (b i0_fin) (b i1_fin) (b i2_fin) hm7 hNb2 hNb1 hNb0
  have h3 : N_Γ * (T_2_dual - S_2_dual * N) =
      - A_2_Γ * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
    apply mul_left_cancel₀ hd_ne
    have h3_alg : ∀ (D R NG T2d S2d A2 a2 P_ev : ℤ),
        D * (T2d - S2d * N) = - R * a2 * P_ev →
        D * A2 = R * NG * a2 →
        D * (NG * (T2d - S2d * N)) = D * (- A2 * P_ev) := by
      intro D R NG T2d S2d A2 a2 P_ev eT2d eA2
      linear_combination NG * eT2d + P_ev * eA2
    exact h3_alg (d : ℤ) r N_Γ T_2_dual S_2_dual A_2_Γ (a i2_fin)
      (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) hd_T2d hd_u2
  have h4 : V_Γ * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) := by
    apply mul_left_cancel₀ hd_ne
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    have h4_alg : ∀ (D R NG V S2 NP_b NP_v B_ev : ℤ),
        NG * S2 = D * V →
        NP_b * S2 = R ^ 2 * B_ev →
        D * NP_v = R ^ 2 * NG →
        D * (V * NP_b) = D * (NP_v * B_ev) := by
      intro D R NG V S2 NP_b NP_v B_ev eNS2 eNPb eNPv
      linear_combination - NP_b * eNS2 + NG * eNPb - B_ev * eNPv
    exact h4_alg (d : ℤ) r N_Γ V_Γ S_2
      (N_P (b i0_fin) (b i1_fin) (b i2_fin))
      (N_P (v i0_fin) (v i1_fin) (v i2_fin))
      (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2)
      hNS2 hNPb_S2 hd_NPv
  have h5 : V_Γ ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) *
        (V_Γ * A_1_Γ - (W_Γ + P.coeff 2 * V_Γ) * A_2_Γ +
          b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) -
          N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) + N_Γ ^ 2 * b i2_fin ^ 3) := by
    have h5_alg : ∀ (V NP_b NP_v B_ev RHS : ℤ),
        V * NP_b = NP_v * B_ev →
        V ^ 2 * B_ev = RHS →
        V ^ 3 * NP_b = NP_v * RHS := by
      intro V NP_b NP_v B_ev RHS e4 e11
      linear_combination V ^ 2 * e4 + NP_v * e11
    exact h5_alg V_Γ (N_P (b i0_fin) (b i1_fin) (b i2_fin))
      (N_P (v i0_fin) (v i1_fin) (v i2_fin))
      (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) _ h4 hm11
  have h6 : V_Γ ^ 2 * S_2_dual =
      N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2 := by
    have h6_alg : ∀ (V W U NG A1 A2 b0 b1 b2 : ℤ),
        W * (W + P.coeff 2 * V) - U * V = NG * A2 →
        V * b1 = (W + P.coeff 2 * V) * b2 - A2 →
        V * b0 = (U + P.coeff 1 * V) * b2 + A1 - P.coeff 2 * A2 →
        V ^ 2 * (b1 * (b1 - P.coeff 2 * b2) - b2 * (b0 - P.coeff 1 * b2)) =
          NG * A2 * b2 ^ 2 - (2 * W * A2 + V * A1) * b2 + A2 ^ 2 := by
      intro V W U NG A1 A2 b0 b1 b2 e1 e7 e8
      linear_combination (V * b1 + W * b2 - A2) * e7 - V * b2 * e8 + b2 ^ 2 * e1
    exact h6_alg V_Γ W_Γ U_Γ N_Γ A_1_Γ A_2_Γ (b i0_fin) (b i1_fin) (b i2_fin) hm1 hm7 hm8
  have h7 : V_Γ ^ 2 * T_2_dual =
      N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) * b i2_fin ^ 2 +
        ((U_Γ + P.coeff 1 * V_Γ + P.coeff 2 * W_Γ) * A_2_Γ - W_Γ * A_1_Γ) * b i2_fin +
        (A_1_Γ - P.coeff 2 * A_2_Γ) * A_2_Γ := by
    have h7_alg : ∀ (V W U NG A1 A2 b0 b1 b2 : ℤ),
        - U * W - P.coeff 1 * W * V - P.coeff 0 * V ^ 2 = NG * (A1 - P.coeff 2 * A2) →
        V * b1 = (W + P.coeff 2 * V) * b2 - A2 →
        V * b0 = (U + P.coeff 1 * V) * b2 + A1 - P.coeff 2 * A2 →
        V ^ 2 * (b0 * (b2 * P.coeff 2 - b1) - P.coeff 0 * b2 ^ 2) =
          NG * (A1 - P.coeff 2 * A2) * b2 ^ 2 +
            ((U + P.coeff 1 * V + P.coeff 2 * W) * A2 - W * A1) * b2 +
            (A1 - P.coeff 2 * A2) * A2 := by
      intro V W U NG A1 A2 b0 b1 b2 e2 e7 e8
      linear_combination - V * b0 * e7 + (- W * b2 + A2) * e8 + b2 ^ 2 * e2
    exact h7_alg V_Γ W_Γ U_Γ N_Γ A_1_Γ A_2_Γ (b i0_fin) (b i1_fin) (b i2_fin) hm2 hm7 hm8
  have h8 : (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) ^ 2 - 4 * N_Γ * A_2_Γ ^ 3 =
      V_Γ ^ 2 * (A_1_Γ ^ 2 - 4 * A_0_Γ * A_2_Γ) := by
    have h8_alg : ∀ (W V NG A0 A1 A2 : ℤ),
        A2 * W ^ 2 + A1 * W * V + A0 * V ^ 2 = NG * A2 ^ 2 →
        (2 * W * A2 + V * A1) ^ 2 - 4 * NG * A2 ^ 3 = V ^ 2 * (A1 ^ 2 - 4 * A0 * A2) := by
      intro W V NG A0 A1 A2 e5
      linear_combination 4 * A2 * e5
    exact h8_alg W_Γ V_Γ N_Γ A_0_Γ A_1_Γ A_2_Γ hm5
  have h9 : (d : ℤ) * (N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2) =
      r * V_Γ ^ 2 * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) := by
    have h9_alg : ∀ (D R V S2d Q_d A_ev : ℤ),
        V ^ 2 * S2d = Q_d →
        D * S2d = R * A_ev →
        D * Q_d = R * V ^ 2 * A_ev := by
      intro D R V S2d Q_d A_ev e6 eS2d
      linear_combination - D * e6 + V ^ 2 * eS2d
    exact h9_alg (d : ℤ) r V_Γ S_2_dual _ (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) h6 hd_S2d
  have h10 : N_Γ * Q_AB.eval N = - V_Γ * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) := by
    apply mul_left_cancel₀ hd_ne
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    have h10_alg : ∀ (D NG V S2 Q_ev A_ev : ℤ),
        D * Q_ev = - S2 * A_ev →
        NG * S2 = D * V →
        D * (NG * Q_ev) = D * (- V * A_ev) := by
      intro D NG V S2 Q_ev A_ev eQ eNS2
      linear_combination NG * eQ - A_ev * eNS2
    exact h10_alg (d : ℤ) N_Γ V_Γ S_2 (Q_AB.eval N) (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2)
      hd_QAB hNS2
  have h11 : N_P (v i0_fin) (v i1_fin) (v i2_fin) * V_Γ * Q_AB.eval N =
      - r * (N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2) := by
    apply mul_left_cancel₀ hd_ne
    have h11_alg : ∀ (D R NG V NP_v Q_ev A_ev Q_d : ℤ),
        D * NP_v = R ^ 2 * NG →
        NG * Q_ev = - V * A_ev →
        D * Q_d = R * V ^ 2 * A_ev →
        D * (NP_v * V * Q_ev) = D * (- R * Q_d) := by
      intro D R NG V NP_v Q_ev A_ev Q_d eNPv e10 e9
      linear_combination V * Q_ev * eNPv + R ^ 2 * V * e10 + R * e9
    exact h11_alg (d : ℤ) r N_Γ V_Γ (N_P (v i0_fin) (v i1_fin) (v i2_fin))
      (Q_AB.eval N) (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) _ hd_NPv h10 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional `d`-Canceled Cofactor System for `(m_Γ, r_Γ, m, k)` (`g = 3`)**:
When `u₀ + u₁ * N = d * m_Γ`, `N_Γ = d * r_Γ`, `P(N) = d * m`, and `A(N) = d * k`,
canceling `d ≠ 0` across the unscaled cubic order-ideal and codimension-1 systems yields:
1. `N_P(v) = r ^ 2 * r_Γ`, `N_P(b) = - r ^ 2 * m`, and `A_{i,Γ} = r * r_Γ * a_i`.
2. `r_Γ * S_2 = V_Γ`, `r_Γ * T_2 = W_Γ`, `r_Γ * S_1 = W_Γ + P.coeff 2 * V_Γ`,
   `r_Γ * T_1 = U_Γ`, `r_Γ * S_0 = U_Γ + P.coeff 1 * V_Γ`.
3. `m_Γ * S_i = v_i - u₁ * b_i`, `m_Γ * T_i = u₀ * b_i + N * v_i`, and
   `m_Γ * V_Γ = r_Γ * (v₂ - u₁ * b₂)`, `m_Γ * (W_Γ + P.coeff 2 * V_Γ) = r_Γ * (v₁ - u₁ * b₁)`,
   `m_Γ * (U_Γ + P.coeff 1 * V_Γ) = r_Γ * (v₀ - u₁ * b₀)`.
4. Direct `u, d, N`-free reconstruction of `r * m_Γ * a_i` from `b × v`:
   `r * m_Γ * a₂ = b₂ * v₁ - b₁ * v₂`,
   `r * m_Γ * a₁ = b₀ * v₂ - b₂ * v₀ + P.coeff 2 * (b₂ * v₁ - b₁ * v₂)`,
   `r * m_Γ * a₀ = b₁ * v₀ - b₀ * v₁ + P.coeff 1 * (b₂ * v₁ - b₁ * v₂) + P.coeff 2 * (b₀ * v₂ - b₂ * v₀ + P.coeff 2 * (b₂ * v₁ - b₁ * v₂))`.
5. Complementary divisor `m` and primal quotient `k` equations:
   `b₀ + b₁ * N + b₂ * N ^ 2 = - S_2 * m`, `r_Γ * (b₀ + b₁ * N + b₂ * N ^ 2) = - V_Γ * m`,
   `S_{2,dual} = r * k`, `Q_AB.eval N = - S_2 * k`, `r_Γ * Q_AB.eval N = - V_Γ * k`,
   `T_{2,dual} - S_{2,dual} * N = - r * a₂ * m`,
   `N_Γ * A_{2,Γ} * b₂ ^ 2 - (2 * W_Γ * A_{2,Γ} + V_Γ * A_{1,Γ}) * b₂ + A_{2,Γ} ^ 2 = r * V_Γ ^ 2 * k`,
   `V_Γ ^ 3 * m = r_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_{2,Γ} - V_Γ * A_{1,Γ} - b₂ * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) + N_Γ * b₂ ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * b₂ ^ 3)`,
   `u₁ ^ 3 * m + r_Γ = m_Γ * (u₀ ^ 2 - u₀ * u₁ * (N + P.coeff 2) + u₁ ^ 2 * (N ^ 2 + P.coeff 2 * N + P.coeff 1))`,
   `u₁ ^ 3 * m + r_Γ = m_Γ * (3 * u₀ ^ 2 - 2 * P.coeff 2 * u₀ * u₁ + P.coeff 1 * u₁ ^ 2) - (d : ℤ) * m_Γ ^ 2 * (3 * u₀ - P.coeff 2 * u₁) + (d : ℤ) ^ 2 * m_Γ ^ 3`,
   `r ^ 2 * m_Γ * ((3 * u₀ ^ 2 - 2 * P.coeff 2 * u₀ * u₁ + P.coeff 1 * u₁ ^ 2) - (d : ℤ) * m_Γ * (3 * u₀ - P.coeff 2 * u₁) + (d : ℤ) ^ 2 * m_Γ ^ 2) = N_P(v) - u₁ ^ 3 * N_P(b)`. -/
lemma cubic_codim_one_cofactor_m_gamma_r_gamma_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_0 : ℤ := T_1 + P.coeff 1 * S_2
    let T_0 : ℤ := - P.coeff 0 * S_2
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ →
    N_Γ = (d : ℤ) * r_Γ →
    N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m →
    a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k →
    N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ ∧
    N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * m ∧
    A_2_Γ = r * r_Γ * a i2_fin ∧
    A_1_Γ = r * r_Γ * a i1_fin ∧
    A_0_Γ = r * r_Γ * a i0_fin ∧
    r_Γ * S_2 = V_Γ ∧
    r_Γ * T_2 = W_Γ ∧
    r_Γ * S_1 = W_Γ + P.coeff 2 * V_Γ ∧
    r_Γ * T_1 = U_Γ ∧
    r_Γ * S_0 = U_Γ + P.coeff 1 * V_Γ ∧
    m_Γ * S_2 = v i2_fin - u j1_fin * b i2_fin ∧
    m_Γ * S_1 = v i1_fin - u j1_fin * b i1_fin ∧
    m_Γ * S_0 = v i0_fin - u j1_fin * b i0_fin ∧
    m_Γ * T_2 = u j0_fin * b i2_fin + N * v i2_fin ∧
    m_Γ * T_1 = u j0_fin * b i1_fin + N * v i1_fin ∧
    m_Γ * T_0 = u j0_fin * b i0_fin + N * v i0_fin ∧
    m_Γ * V_Γ = r_Γ * (v i2_fin - u j1_fin * b i2_fin) ∧
    m_Γ * (W_Γ + P.coeff 2 * V_Γ) = r_Γ * (v i1_fin - u j1_fin * b i1_fin) ∧
    m_Γ * (U_Γ + P.coeff 1 * V_Γ) = r_Γ * (v i0_fin - u j1_fin * b i0_fin) ∧
    r * m_Γ * a i2_fin = b i2_fin * v i1_fin - b i1_fin * v i2_fin ∧
    r * m_Γ * a i1_fin = b i0_fin * v i2_fin - b i2_fin * v i0_fin +
      P.coeff 2 * (b i2_fin * v i1_fin - b i1_fin * v i2_fin) ∧
    r * m_Γ * a i0_fin = b i1_fin * v i0_fin - b i0_fin * v i1_fin +
      P.coeff 1 * (b i2_fin * v i1_fin - b i1_fin * v i2_fin) +
      P.coeff 2 * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) ∧
    b i0_fin + b i1_fin * N + b i2_fin * N ^ 2 = - S_2 * m ∧
    r_Γ * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) = - V_Γ * m ∧
    S_2_dual = r * k ∧
    Q_AB.eval N = - S_2 * k ∧
    r_Γ * Q_AB.eval N = - V_Γ * k ∧
    T_2_dual - S_2_dual * N = - r * a i2_fin * m ∧
    N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2 =
      r * V_Γ ^ 2 * k ∧
    V_Γ ^ 3 * m = r_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ -
      b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) +
      N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * b i2_fin ^ 3) ∧
    u j1_fin ^ 3 * m + r_Γ =
      m_Γ * (u j0_fin ^ 2 - u j0_fin * u j1_fin * (N + P.coeff 2) +
        u j1_fin ^ 2 * (N ^ 2 + P.coeff 2 * N + P.coeff 1)) ∧
    u j1_fin ^ 3 * m + r_Γ =
      m_Γ * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
      (d : ℤ) * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) + (d : ℤ) ^ 2 * m_Γ ^ 3 ∧
    r ^ 2 * m_Γ * ((3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
      (d : ℤ) * m_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) + (d : ℤ) ^ 2 * m_Γ ^ 2) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) - u j1_fin ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin S_2 T_2 S_1 T_1 S_0 T_0 S_2_dual T_2_dual S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb hm_Γ hr_Γ hm hk
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_NPv : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ :=
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlin := cubic_codim_one_divisor_multiplier_linear_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_u2 : (d : ℤ) * A_2_Γ = r * N_Γ * a i2_fin := hlin.2.2.2.2.2.2.2.2.1
  have hd_u1 : (d : ℤ) * A_1_Γ = r * N_Γ * a i1_fin := hlin.2.2.2.2.2.2.2.2.2.1
  have hd_u0 : (d : ℤ) * A_0_Γ = r * N_Γ * a i0_fin := hlin.2.2.2.2.2.2.2.2.2.2.1
  have hgam := cubic_codim_one_gamma_adjugate_and_root_reciprocity_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hNS2 := hgam.1
  have hNT2 := hgam.2.1
  have hNS1 := hgam.2.2.1
  have hNT1 := hgam.2.2.2.1
  have hNS0 := hgam.2.2.2.2.1
  have hcb := cubic_unscaled_codim_one_cauchy_binet_and_resultant_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have huS2 := hcb.2.2.2.1
  have huS1 := hcb.2.2.2.2.1
  have huS0 := hcb.2.2.2.2.2.1
  have huT2 := hcb.2.2.2.2.2.2.1
  have huT1 := hcb.2.2.2.2.2.2.2.1
  have huT0 := hcb.2.2.2.2.2.2.2.2.1
  have hcb_12 := hcb.2.2.2.2.2.2.2.2.2.1
  have hcb_02 := hcb.2.2.2.2.2.2.2.2.2.2.1
  have hcb_01 := hcb.2.2.2.2.2.2.2.2.2.2.2.1
  have helim := cubic_codim_one_dual_norm_and_cross_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hres_V := helim.2.2.2.2.2.2.1
  have hres_S1 := helim.2.2.2.2.2.2.2.1
  have hres_S0 := helim.2.2.2.2.2.2.2.2.1
  have hmat := cubic_codim_one_gamma_matrix_and_root_poly_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hm10 := hmat.2.2.2.2.2.2.2.2.2.1
  have hm12 := hmat.2.2.2.2.2.2.2.2.2.2.2
  have hdual_b := cubic_codim_one_dual_adjugate_and_norm_b_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb
  have hd_Qdual := hdual_b.2.2.2.2.2.2.2.2.1
  have hNG_QAB := hdual_b.2.2.2.2.2.2.2.2.2.1
  have hdual := cubic_unscaled_dual_and_eval_identities
    hmonic hdeg3 d hd N r a b Q_AB hQ_AB hnorm_x hdb
  have hd_Beval := hdual.1
  have hd_S2d := hdual.2.2.1
  have hd_T2d := hdual.2.2.2.2.1
  have hd_NPb := hdual.2.2.2.2.2.1
  have hd_QAB := hdual.2.2.2.2.2.2.2.2.2.2.1
  let e : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he0 : e 0 = i0_fin := by ext; rfl
  have he1 : e 1 = i1_fin := by ext; rfl
  have he2 : e 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ[X],
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e f, Fin.sum_univ_three, he0, he1, he2]
  have hA_eval : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)).eval N =
      a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 := by
    rw [hsum3]
    change (C (a i0_fin) * X ^ 0 + C (a i1_fin) * X ^ 1 + C (a i2_fin) * X ^ 2).eval N = _
    simp only [pow_zero, mul_one, pow_one, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hB_eval : (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)).eval N =
      b i0_fin + b i1_fin * N + b i2_fin * N ^ 2 := by
    rw [hsum3]
    change (C (b i0_fin) * X ^ 0 + C (b i1_fin) * X ^ 1 + C (b i2_fin) * X ^ 2).eval N = _
    simp only [pow_zero, mul_one, pow_one, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hP_exp : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    ext k_idx
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases lt_or_ge k_idx 3 with hk_idx | hk_idx
    · interval_cases k_idx <;> simp
    · rcases eq_or_lt_of_le hk_idx with rfl | hk_idx'
      · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
        simp [hlead]
      · have hk0 : P.coeff k_idx = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hk0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  have hP_eval : P.eval N = N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 := by
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hP_exp
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    exact hev
  rw [hA_eval] at hd_S2d hd_QAB
  rw [hB_eval] at hd_Beval
  rw [hP_eval] at hd_Beval hd_T2d hd_NPb
  have h_cancel : ∀ (X Y : ℤ), (d : ℤ) * X = (d : ℤ) * Y → X = Y :=
    fun _ _ h ↦ mul_left_cancel₀ hd_ne h
  have h1 : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := by
    apply h_cancel
    linear_combination hd_NPv + r ^ 2 * hr_Γ
  have h2 : N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * m := by
    apply h_cancel
    linear_combination hd_NPb - r ^ 2 * hm
  have h3 : A_2_Γ = r * r_Γ * a i2_fin := by
    apply h_cancel
    linear_combination hd_u2 + r * a i2_fin * hr_Γ
  have h4 : A_1_Γ = r * r_Γ * a i1_fin := by
    apply h_cancel
    linear_combination hd_u1 + r * a i1_fin * hr_Γ
  have h5 : A_0_Γ = r * r_Γ * a i0_fin := by
    apply h_cancel
    linear_combination hd_u0 + r * a i0_fin * hr_Γ
  have h6 : r_Γ * S_2 = V_Γ := by
    apply h_cancel
    linear_combination hNS2 - S_2 * hr_Γ
  have h7 : r_Γ * T_2 = W_Γ := by
    apply h_cancel
    linear_combination hNT2 - T_2 * hr_Γ
  have h8 : r_Γ * S_1 = W_Γ + P.coeff 2 * V_Γ := by
    apply h_cancel
    linear_combination hNS1 - S_1 * hr_Γ
  have h9 : r_Γ * T_1 = U_Γ := by
    apply h_cancel
    linear_combination hNT1 - T_1 * hr_Γ
  have h10 : r_Γ * S_0 = U_Γ + P.coeff 1 * V_Γ := by
    apply h_cancel
    linear_combination hNS0 - S_0 * hr_Γ
  have h11 : m_Γ * S_2 = v i2_fin - u j1_fin * b i2_fin := by
    apply h_cancel
    linear_combination huS2 - S_2 * hm_Γ
  have h12 : m_Γ * S_1 = v i1_fin - u j1_fin * b i1_fin := by
    apply h_cancel
    linear_combination huS1 - S_1 * hm_Γ
  have h13 : m_Γ * S_0 = v i0_fin - u j1_fin * b i0_fin := by
    apply h_cancel
    linear_combination huS0 - S_0 * hm_Γ
  have h14 : m_Γ * T_2 = u j0_fin * b i2_fin + N * v i2_fin := by
    apply h_cancel
    linear_combination huT2 - T_2 * hm_Γ
  have h15 : m_Γ * T_1 = u j0_fin * b i1_fin + N * v i1_fin := by
    apply h_cancel
    linear_combination huT1 - T_1 * hm_Γ
  have h16 : m_Γ * T_0 = u j0_fin * b i0_fin + N * v i0_fin := by
    apply h_cancel
    linear_combination huT0 - T_0 * hm_Γ
  have h17 : m_Γ * V_Γ = r_Γ * (v i2_fin - u j1_fin * b i2_fin) := by
    apply h_cancel
    linear_combination hres_V - V_Γ * hm_Γ + (v i2_fin - u j1_fin * b i2_fin) * hr_Γ
  have h18 : m_Γ * (W_Γ + P.coeff 2 * V_Γ) = r_Γ * (v i1_fin - u j1_fin * b i1_fin) := by
    apply h_cancel
    linear_combination hres_S1 - (W_Γ + P.coeff 2 * V_Γ) * hm_Γ + (v i1_fin - u j1_fin * b i1_fin) * hr_Γ
  have h19 : m_Γ * (U_Γ + P.coeff 1 * V_Γ) = r_Γ * (v i0_fin - u j1_fin * b i0_fin) := by
    apply h_cancel
    linear_combination hres_S0 - (U_Γ + P.coeff 1 * V_Γ) * hm_Γ + (v i0_fin - u j1_fin * b i0_fin) * hr_Γ
  have h20 : r * m_Γ * a i2_fin = b i2_fin * v i1_fin - b i1_fin * v i2_fin := by
    apply h_cancel
    linear_combination hcb_12 - r * a i2_fin * hm_Γ
  have h21 : r * m_Γ * a i1_fin = b i0_fin * v i2_fin - b i2_fin * v i0_fin +
      P.coeff 2 * (b i2_fin * v i1_fin - b i1_fin * v i2_fin) := by
    apply h_cancel
    linear_combination - hcb_02 + P.coeff 2 * hcb_12 - r * a i1_fin * hm_Γ
  have h22 : r * m_Γ * a i0_fin = b i1_fin * v i0_fin - b i0_fin * v i1_fin +
      P.coeff 1 * (b i2_fin * v i1_fin - b i1_fin * v i2_fin) +
      P.coeff 2 * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) := by
    apply h_cancel
    linear_combination hcb_01 + P.coeff 1 * hcb_12 - P.coeff 2 * hcb_02 -
      r * a i0_fin * hm_Γ
  have h23 : b i0_fin + b i1_fin * N + b i2_fin * N ^ 2 = - S_2 * m := by
    apply h_cancel
    linear_combination hd_Beval - S_2 * hm
  have h24 : r_Γ * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) = - V_Γ * m := by
    apply h_cancel
    linear_combination hm10 - (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) * hr_Γ - V_Γ * hm
  have h25 : S_2_dual = r * k := by
    apply h_cancel
    linear_combination hd_S2d + r * hk
  have h26 : Q_AB.eval N = - S_2 * k := by
    apply h_cancel
    linear_combination hd_QAB - S_2 * hk
  have h27 : r_Γ * Q_AB.eval N = - V_Γ * k := by
    apply h_cancel
    linear_combination hNG_QAB - Q_AB.eval N * hr_Γ - V_Γ * hk
  have h28 : T_2_dual - S_2_dual * N = - r * a i2_fin * m := by
    apply h_cancel
    linear_combination hd_T2d - r * a i2_fin * hm
  have h29 : N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2 =
      r * V_Γ ^ 2 * k := by
    apply h_cancel
    have h29_alg : ∀ (D R V Q_d A_ev K : ℤ),
        D * Q_d = R * V ^ 2 * A_ev →
        A_ev = D * K →
        D * Q_d = D * (R * V ^ 2 * K) := by
      intro D R V Q_d A_ev K eQ eK
      linear_combination eQ + R * V ^ 2 * eK
    exact h29_alg (d : ℤ) r V_Γ _ (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) k hd_Qdual hk
  have h30 : V_Γ ^ 3 * m = r_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ -
      b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) +
      N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * b i2_fin ^ 3) := by
    apply h_cancel
    have h30_alg : ∀ (D NG rG V P_ev M_val RHS : ℤ),
        V ^ 3 * P_ev = NG * RHS →
        P_ev = D * M_val →
        NG = D * rG →
        D * (V ^ 3 * M_val) = D * (rG * RHS) := by
      intro D NG rG V P_ev M_val RHS e12 eP eNG
      linear_combination e12 - V ^ 3 * eP + RHS * eNG
    exact h30_alg (d : ℤ) N_Γ r_Γ V_Γ (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) m _ hm12 hm hr_Γ
  have h31 : u j1_fin ^ 3 * m + r_Γ =
      m_Γ * (u j0_fin ^ 2 - u j0_fin * u j1_fin * (N + P.coeff 2) +
        u j1_fin ^ 2 * (N ^ 2 + P.coeff 2 * N + P.coeff 1)) := by
    apply h_cancel
    dsimp [N_Γ] at hr_Γ
    linear_combination
      - u j1_fin ^ 3 * hm - hr_Γ +
      (u j0_fin ^ 2 - u j0_fin * u j1_fin * (N + P.coeff 2) +
        u j1_fin ^ 2 * (N ^ 2 + P.coeff 2 * N + P.coeff 1)) * hm_Γ
  have h32 : u j1_fin ^ 3 * m + r_Γ =
      m_Γ * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
      (d : ℤ) * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) + (d : ℤ) ^ 2 * m_Γ ^ 3 := by
    linear_combination
      h31 + m_Γ * (- 2 * u j0_fin + u j1_fin * N + P.coeff 2 * u j1_fin + (d : ℤ) * m_Γ) * hm_Γ
  have h33 : r ^ 2 * m_Γ * ((3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
      (d : ℤ) * m_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) + (d : ℤ) ^ 2 * m_Γ ^ 2) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) - u j1_fin ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) := by
    have h33_alg : ∀ (R D u1 m_val rG mG Q1 Q2 NP_v NP_b : ℤ),
        u1 ^ 3 * m_val + rG = mG * Q1 - D * mG ^ 2 * Q2 + D ^ 2 * mG ^ 3 →
        NP_v = R ^ 2 * rG →
        NP_b = - R ^ 2 * m_val →
        R ^ 2 * mG * (Q1 - D * mG * Q2 + D ^ 2 * mG ^ 2) = NP_v - u1 ^ 3 * NP_b := by
      intro R D u1 m_val rG mG Q1 Q2 NP_v NP_b e32 e1 e2
      linear_combination - R ^ 2 * e32 - e1 + u1 ^ 3 * e2
    exact h33_alg r (d : ℤ) (u j1_fin) m r_Γ m_Γ _ _
      (N_P (v i0_fin) (v i1_fin) (v i2_fin))
      (N_P (b i0_fin) (b i1_fin) (b i2_fin)) h32 h1 h2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

/-- **Unconditional Non-Vanishing of `u₁` and `u₀ + u₁ * N` (`m_Γ ≠ 0`) for Middle Divisors (`g = 3`)**:
For any `d ≥ 2`, `B₂ ≥ 1` with `B₂ ^ 2 ≤ d`, and nonzero `(u₀, u₁)` with `|u₀|, |u₁| ≤ B₂` and
`(d : ℤ) ∣ (u₀ + u₁ * N)`:
1. `u₁ ≠ 0` unconditionally (since `u₁ = 0` would give `d ∣ u₀` with `0 < |u₀| ≤ B₂ < d`).
2. If `B₂ < |N|`, then `u₀ + u₁ * N ≠ 0`, and if `u₀ + u₁ * N = d * m_Γ`, then `m_Γ ≠ 0`. -/
lemma cubic_codim_one_u1_and_eval_ne_zero
    {d B₂ : ℕ} (hd : 2 ≤ d) (hB₂_le : B₂ ^ 2 ≤ d)
    {u₀ u₁ N m_Γ : ℤ}
    (hu_ne : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hu₀_le : |u₀| ≤ (B₂ : ℤ))
    (_hu₁_le : |u₁| ≤ (B₂ : ℤ))
    (hdvd : (d : ℤ) ∣ (u₀ + u₁ * N)) :
    u₁ ≠ 0 ∧ (B₂ < N.natAbs → u₀ + u₁ * N ≠ 0 ∧ (u₀ + u₁ * N = (d : ℤ) * m_Γ → m_Γ ≠ 0)) := by
  have hB₂_lt_d : B₂ < d := by
    rcases le_or_gt B₂ 1 with hB₂ | hB₂
    · omega
    · have h1 : B₂ < B₂ ^ 2 := by nlinarith
      omega
  have hu₁_ne : u₁ ≠ 0 := by
    intro hu₁_0
    rw [hu₁_0, zero_mul, add_zero] at hdvd
    have hu₀_ne : u₀ ≠ 0 := by
      rcases hu_ne with h0 | h1
      · exact h0
      · exact False.elim (h1 hu₁_0)
    have hdvd_abs : (d : ℤ) ∣ |u₀| := by
      rcases abs_choice u₀ with h_abs | h_abs
      · rw [h_abs]; exact hdvd
      · rw [h_abs]; exact hdvd.neg_right
    have hd_le_u₀ : (d : ℤ) ≤ |u₀| := Int.le_of_dvd (abs_pos.mpr hu₀_ne) hdvd_abs
    have hB₂_lt_d_z : (B₂ : ℤ) < (d : ℤ) := by exact_mod_cast hB₂_lt_d
    linarith
  refine ⟨hu₁_ne, fun hB₂_lt_N ↦ ?_⟩
  have heval_ne : u₀ + u₁ * N ≠ 0 := by
    intro heval_0
    have h1 : |u₁| * |N| = |u₀| := by
      calc |u₁| * |N| = |u₁ * N| := (abs_mul u₁ N).symm
        _ = |- u₀| := by congr 1; linarith
        _ = |u₀| := abs_neg u₀
    have hu₁_pos : 1 ≤ |u₁| := Int.one_le_abs hu₁_ne
    have hN_gt : (B₂ : ℤ) < |N| := by
      have h_abs : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
      rw [← h_abs]
      exact_mod_cast hB₂_lt_N
    have h2 : |N| ≤ |u₁| * |N| := le_mul_of_one_le_left (abs_nonneg N) hu₁_pos
    linarith
  refine ⟨heval_ne, fun hm_eq hm_0 ↦ heval_ne ?_⟩
  rw [hm_eq, hm_0, mul_zero]

/-- **Universal Shifted-Coordinate Cross-Product & Quadratic Duality System (`g = 3`)**:
For any monic cubic polynomial `P`, any root factorization `A * B - C r * (X - C N) = P * Q_AB`,
and any codimension-1 multiplier `A * V - C r * Γ = P * Q_AV` with `u_0 + u_1 * N = d * m_Γ`,
`N_Γ = d * r_Γ`, `P.eval N = d * m`, and `A.eval N = d * k`, the shifted coordinates
`ã_2 = a_2`, `ã_1 = a_1 - P_2 * a_2`, `ã_0 = a_0 - P_1 * a_2 - P_2 * (a_1 - P_2 * a_2)` and
`Ã_{2,Γ} = A_{2,Γ}`, `Ã_{1,Γ} = A_{1,Γ} - P_2 * A_{2,Γ}`,
`Ã_{0,Γ} = A_{0,Γ} - P_1 * A_{2,Γ} - P_2 * (A_{1,Γ} - P_2 * A_{2,Γ})` satisfy:
1. Universal shifted-coordinate quadratic forms:
   `S_2 = ã_1 ^ 2 - ã_2 * ã_0`,
   `S_1 = - ã_1 * ã_0 - P_2 * ã_2 * ã_0 - P_1 * ã_2 * ã_1 - P_0 * ã_2 ^ 2`, and
   `S_0 = ã_0 ^ 2 + P_2 * ã_1 * ã_0 + P_1 * ã_1 ^ 2 + P_0 * ã_2 * ã_1`.
2. Universal `(u, v)`-adjugate inversion identities:
   `u_0 * V_Γ + u_1 * W_Γ = N_Γ * v_2`,
   `u_0 * (W_Γ + P_2 * V_Γ) + u_1 * U_Γ = N_Γ * v_1`,
   `u_0 * (U_Γ + P_1 * V_Γ) - P_0 * u_1 * V_Γ = N_Γ * v_0`, and
   `u_0 ^ 2 * A_{2,Γ} - u_0 * u_1 * A_{1,Γ} + u_1 ^ 2 * A_{0,Γ} = N_Γ * S_{2,V}`.
3. Collinear 3D cross products in `ℤ³`:
   `S_1 * v_2 - S_2 * v_1 = r * u_1 * ã_2`,
   `S_2 * v_0 - S_0 * v_2 = r * u_1 * ã_1`,
   `S_0 * v_1 - S_1 * v_0 = r * u_1 * ã_0`,
   `b_2 * v_1 - b_1 * v_2 = r * m_Γ * ã_2`,
   `b_0 * v_2 - b_2 * v_0 = r * m_Γ * ã_1`,
   `b_1 * v_0 - b_0 * v_1 = r * m_Γ * ã_0`,
   `(W_Γ + P_2 * V_Γ) * v_2 - V_Γ * v_1 = u_1 * Ã_{2,Γ}`,
   `V_Γ * v_0 - (U_Γ + P_1 * V_Γ) * v_2 = u_1 * Ã_{1,Γ}`, and
   `(U_Γ + P_1 * V_Γ) * v_1 - (W_Γ + P_2 * V_Γ) * v_0 = u_1 * Ã_{0,Γ}`.
4. Coefficient-free quadratic cross-product identities:
   `(S_2 * b_0 - S_0 * b_2) ^ 2 - (S_1 * b_2 - S_2 * b_1) * (S_0 * b_1 - S_1 * b_0) = r ^ 2 * S_2`,
   `(S_2 * v_0 - S_0 * v_2) ^ 2 - (S_1 * v_2 - S_2 * v_1) * (S_0 * v_1 - S_1 * v_0) = r ^ 2 * u_1 ^ 2 * S_2`,
   `(b_0 * v_2 - b_2 * v_0) ^ 2 - (b_2 * v_1 - b_1 * v_2) * (b_1 * v_0 - b_0 * v_1) = r ^ 2 * m_Γ * (v_2 - u_1 * b_2)`, and
   `Ã_{1,Γ} ^ 2 - Ã_{2,Γ} * Ã_{0,Γ} = N_P(v) * V_Γ`.
5. Direct `(u, v, m_Γ, r_Γ)`-reconstruction of `(b_0, b_1, b_2)` and `m_Γ`-quadratic expansion of `S_{2,dual}` and `k`:
   `u_1 * r_Γ * b_2 = r_Γ * v_2 - m_Γ * V_Γ`,
   `u_1 * r_Γ * b_1 = r_Γ * v_1 - m_Γ * (W_Γ + P_2 * V_Γ)`,
   `u_1 * r_Γ * b_0 = r_Γ * v_0 - m_Γ * (U_Γ + P_1 * V_Γ)`,
   `r_Γ * (u_0 * b_2 + N * v_2) = m_Γ * W_Γ`,
   `r_Γ * (u_0 * b_1 + N * v_1) = m_Γ * U_Γ`,
   `r_Γ * (u_0 * b_0 + N * v_0) = - P_0 * m_Γ * V_Γ`,
   `u_1 ^ 2 * S_{2,dual} - S_{2,V} = r * m_Γ * (((d : ℤ) * m_Γ - 2 * u_0) * a_2 + u_1 * a_1)`, and
   `r_Γ * (r * u_1 ^ 2 * k - S_{2,V}) = m_Γ * (((d : ℤ) * m_Γ - 2 * u_0) * A_{2,Γ} + u_1 * A_{1,Γ})`. -/
lemma cubic_codim_one_cross_product_and_quadratic_duality
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ)
    (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_0 : ℤ := T_1 + P.coeff 1 * S_2
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let ã_2 : ℤ := a i2_fin
    let ã_1 : ℤ := a i1_fin - P.coeff 2 * a i2_fin
    let ã_0 : ℤ := a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)
    let Ã_2_Γ : ℤ := A_2_Γ
    let Ã_1_Γ : ℤ := A_1_Γ - P.coeff 2 * A_2_Γ
    let Ã_0_Γ : ℤ := A_0_Γ - P.coeff 1 * A_2_Γ - P.coeff 2 * (A_1_Γ - P.coeff 2 * A_2_Γ)
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ →
    N_Γ = (d : ℤ) * r_Γ →
    N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m →
    a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k →
    S_2 = ã_1 ^ 2 - ã_2 * ã_0 ∧
    S_1 = - ã_1 * ã_0 - P.coeff 2 * ã_2 * ã_0 - P.coeff 1 * ã_2 * ã_1 - P.coeff 0 * ã_2 ^ 2 ∧
    S_0 = ã_0 ^ 2 + P.coeff 2 * ã_1 * ã_0 + P.coeff 1 * ã_1 ^ 2 + P.coeff 0 * ã_2 * ã_1 ∧
    u j0_fin * V_Γ + u j1_fin * W_Γ = N_Γ * v i2_fin ∧
    u j0_fin * (W_Γ + P.coeff 2 * V_Γ) + u j1_fin * U_Γ = N_Γ * v i1_fin ∧
    u j0_fin * (U_Γ + P.coeff 1 * V_Γ) - P.coeff 0 * u j1_fin * V_Γ = N_Γ * v i0_fin ∧
    u j0_fin ^ 2 * A_2_Γ - u j0_fin * u j1_fin * A_1_Γ + u j1_fin ^ 2 * A_0_Γ = N_Γ * S_2_V ∧
    S_1 * v i2_fin - S_2 * v i1_fin = r * u j1_fin * ã_2 ∧
    S_2 * v i0_fin - S_0 * v i2_fin = r * u j1_fin * ã_1 ∧
    S_0 * v i1_fin - S_1 * v i0_fin = r * u j1_fin * ã_0 ∧
    b i2_fin * v i1_fin - b i1_fin * v i2_fin = r * m_Γ * ã_2 ∧
    b i0_fin * v i2_fin - b i2_fin * v i0_fin = r * m_Γ * ã_1 ∧
    b i1_fin * v i0_fin - b i0_fin * v i1_fin = r * m_Γ * ã_0 ∧
    (W_Γ + P.coeff 2 * V_Γ) * v i2_fin - V_Γ * v i1_fin = u j1_fin * Ã_2_Γ ∧
    V_Γ * v i0_fin - (U_Γ + P.coeff 1 * V_Γ) * v i2_fin = u j1_fin * Ã_1_Γ ∧
    (U_Γ + P.coeff 1 * V_Γ) * v i1_fin - (W_Γ + P.coeff 2 * V_Γ) * v i0_fin = u j1_fin * Ã_0_Γ ∧
    (S_2 * b i0_fin - S_0 * b i2_fin) ^ 2 - (S_1 * b i2_fin - S_2 * b i1_fin) * (S_0 * b i1_fin - S_1 * b i0_fin) =
      r ^ 2 * S_2 ∧
    (S_2 * v i0_fin - S_0 * v i2_fin) ^ 2 - (S_1 * v i2_fin - S_2 * v i1_fin) * (S_0 * v i1_fin - S_1 * v i0_fin) =
      r ^ 2 * u j1_fin ^ 2 * S_2 ∧
    (b i0_fin * v i2_fin - b i2_fin * v i0_fin) ^ 2 -
      (b i2_fin * v i1_fin - b i1_fin * v i2_fin) * (b i1_fin * v i0_fin - b i0_fin * v i1_fin) =
      r ^ 2 * m_Γ ^ 2 * S_2 ∧
    (b i0_fin * v i2_fin - b i2_fin * v i0_fin) ^ 2 -
      (b i2_fin * v i1_fin - b i1_fin * v i2_fin) * (b i1_fin * v i0_fin - b i0_fin * v i1_fin) =
      r ^ 2 * m_Γ * (v i2_fin - u j1_fin * b i2_fin) ∧
    Ã_1_Γ ^ 2 - Ã_2_Γ * Ã_0_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * V_Γ ∧
    u j1_fin * r_Γ * b i2_fin = r_Γ * v i2_fin - m_Γ * V_Γ ∧
    u j1_fin * r_Γ * b i1_fin = r_Γ * v i1_fin - m_Γ * (W_Γ + P.coeff 2 * V_Γ) ∧
    u j1_fin * r_Γ * b i0_fin = r_Γ * v i0_fin - m_Γ * (U_Γ + P.coeff 1 * V_Γ) ∧
    r_Γ * (u j0_fin * b i2_fin + N * v i2_fin) = m_Γ * W_Γ ∧
    r_Γ * (u j0_fin * b i1_fin + N * v i1_fin) = m_Γ * U_Γ ∧
    r_Γ * (u j0_fin * b i0_fin + N * v i0_fin) = - P.coeff 0 * m_Γ * V_Γ ∧
    u j1_fin ^ 2 * S_2_dual - S_2_V =
      r * m_Γ * (((d : ℤ) * m_Γ - 2 * u j0_fin) * a i2_fin + u j1_fin * a i1_fin) ∧
    r_Γ * (r * u j1_fin ^ 2 * k - S_2_V) =
      m_Γ * (((d : ℤ) * m_Γ - 2 * u j0_fin) * A_2_Γ + u j1_fin * A_1_Γ) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin S_2 T_2 S_1 T_1 S_0 S_2_dual S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ ã_2 ã_1 ã_0 Ã_2_Γ Ã_1_Γ Ã_0_Γ N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb hm_Γ hr_Γ hm hk
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have h_cancel : ∀ X Y : ℤ, (d : ℤ) * X = (d : ℤ) * Y → X = Y :=
    fun _ _ h ↦ mul_left_cancel₀ hd_ne h
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hSb_12 : S_1 * b i2_fin - S_2 * b i1_fin = r * ã_2 := by
    dsimp [S_1, ã_2]
    linear_combination hun.2.2.2.2.2.2.2.2.2.2.2.2.2.1 - b i2_fin * hun.2.1
  have hSb_02 : S_0 * b i2_fin - S_2 * b i0_fin = - r * ã_1 := by
    dsimp [S_0, ã_1]
    linear_combination hun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 - b i2_fin * hun.2.2.1
  have hSb_01 : S_0 * b i1_fin - S_1 * b i0_fin = r * ã_0 := by
    dsimp [S_0, S_1, ã_0]
    linear_combination hun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 - b i1_fin * hun.2.2.1 + b i0_fin * hun.2.1
  have hcr_cross := cubic_codim_one_cramer_and_cross_product_identities
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hSv_12_raw : S_2 * v i1_fin - S_1 * v i2_fin = - r * a i2_fin * u j1_fin := hcr_cross.1
  have hSv_02_raw : S_2 * v i0_fin - S_0 * v i2_fin =
      r * (a i1_fin - P.coeff 2 * a i2_fin) * u j1_fin := hcr_cross.2.1
  have hSv_01_raw : S_1 * v i0_fin - S_0 * v i1_fin =
      - r * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) * u j1_fin :=
    hcr_cross.2.2.1
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm_x hdb
  have hd_S2V : (d : ℤ) * S_2_V =
      r * (u j0_fin ^ 2 * a i2_fin - u j0_fin * u j1_fin * a i1_fin + u j1_fin ^ 2 * a i0_fin) :=
    hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hNPv_rG : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := hcof.1
  have hA2_rG : A_2_Γ = r * r_Γ * a i2_fin := hcof.2.2.1
  have hA1_rG : A_1_Γ = r * r_Γ * a i1_fin := hcof.2.2.2.1
  have hA0_rG : A_0_Γ = r * r_Γ * a i0_fin := hcof.2.2.2.2.1
  have hrG_S2 : r_Γ * S_2 = V_Γ := hcof.2.2.2.2.2.1
  have hrG_T2 : r_Γ * T_2 = W_Γ := hcof.2.2.2.2.2.2.1
  have hrG_T1 : r_Γ * T_1 = U_Γ := hcof.2.2.2.2.2.2.2.2.1
  have hmG_S2 : m_Γ * S_2 = v i2_fin - u j1_fin * b i2_fin := hcof.2.2.2.2.2.2.2.2.2.2.1
  have hmG_T2 : m_Γ * T_2 = u j0_fin * b i2_fin + N * v i2_fin := hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmG_T1 : m_Γ * T_1 = u j0_fin * b i1_fin + N * v i1_fin := hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmG_T0 : m_Γ * (- P.coeff 0 * S_2) = u j0_fin * b i0_fin + N * v i0_fin :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmG_V : m_Γ * V_Γ = r_Γ * (v i2_fin - u j1_fin * b i2_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmG_W : m_Γ * (W_Γ + P.coeff 2 * V_Γ) = r_Γ * (v i1_fin - u j1_fin * b i1_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmG_U : m_Γ * (U_Γ + P.coeff 1 * V_Γ) = r_Γ * (v i0_fin - u j1_fin * b i0_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbv_20 : r * m_Γ * a i2_fin = b i2_fin * v i1_fin - b i1_fin * v i2_fin :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbv_21 : r * m_Γ * a i1_fin = b i0_fin * v i2_fin - b i2_fin * v i0_fin +
      P.coeff 2 * (b i2_fin * v i1_fin - b i1_fin * v i2_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbv_22 : r * m_Γ * a i0_fin = b i1_fin * v i0_fin - b i0_fin * v i1_fin +
      P.coeff 1 * (b i2_fin * v i1_fin - b i1_fin * v i2_fin) +
      P.coeff 2 * (b i0_fin * v i2_fin - b i2_fin * v i0_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS2d_rk : S_2_dual = r * k :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : S_2 = ã_1 ^ 2 - ã_2 * ã_0 := by
    dsimp [S_2, ã_2, ã_1, ã_0]; ring
  have h2 : S_1 = - ã_1 * ã_0 - P.coeff 2 * ã_2 * ã_0 - P.coeff 1 * ã_2 * ã_1 - P.coeff 0 * ã_2 ^ 2 := by
    dsimp [S_1, T_2, S_2, ã_2, ã_1, ã_0]; ring
  have h3 : S_0 = ã_0 ^ 2 + P.coeff 2 * ã_1 * ã_0 + P.coeff 1 * ã_1 ^ 2 + P.coeff 0 * ã_2 * ã_1 := by
    dsimp [S_0, T_1, S_2, ã_2, ã_1, ã_0]; ring
  have h4 : u j0_fin * V_Γ + u j1_fin * W_Γ = N_Γ * v i2_fin := by
    dsimp [V_Γ, W_Γ, N_Γ]; ring
  have h5 : u j0_fin * (W_Γ + P.coeff 2 * V_Γ) + u j1_fin * U_Γ = N_Γ * v i1_fin := by
    dsimp [V_Γ, W_Γ, U_Γ, N_Γ]; ring
  have h6 : u j0_fin * (U_Γ + P.coeff 1 * V_Γ) - P.coeff 0 * u j1_fin * V_Γ = N_Γ * v i0_fin := by
    dsimp [V_Γ, U_Γ, N_Γ]; ring
  have h7 : u j0_fin ^ 2 * A_2_Γ - u j0_fin * u j1_fin * A_1_Γ + u j1_fin ^ 2 * A_0_Γ = N_Γ * S_2_V := by
    dsimp [A_2_Γ, A_1_Γ, A_0_Γ, S_1_V, S_0_V, T_0_V, N_Γ]; ring
  have h8 : S_1 * v i2_fin - S_2 * v i1_fin = r * u j1_fin * ã_2 := by
    dsimp [ã_2]; linear_combination - hSv_12_raw
  have h9 : S_2 * v i0_fin - S_0 * v i2_fin = r * u j1_fin * ã_1 := by
    dsimp [ã_1]; linear_combination hSv_02_raw
  have h10 : S_0 * v i1_fin - S_1 * v i0_fin = r * u j1_fin * ã_0 := by
    dsimp [ã_0]; linear_combination - hSv_01_raw
  have h11 : b i2_fin * v i1_fin - b i1_fin * v i2_fin = r * m_Γ * ã_2 := by
    dsimp [ã_2]; linear_combination - hbv_20
  have h12 : b i0_fin * v i2_fin - b i2_fin * v i0_fin = r * m_Γ * ã_1 := by
    dsimp [ã_1]; linear_combination - hbv_21 + P.coeff 2 * hbv_20
  have h13 : b i1_fin * v i0_fin - b i0_fin * v i1_fin = r * m_Γ * ã_0 := by
    dsimp [ã_0]
    linear_combination - hbv_22 + P.coeff 2 * hbv_21 + (P.coeff 1 - P.coeff 2 ^ 2) * hbv_20
  have h14 : (W_Γ + P.coeff 2 * V_Γ) * v i2_fin - V_Γ * v i1_fin = u j1_fin * Ã_2_Γ := by
    dsimp [Ã_2_Γ, A_2_Γ, T_2_V, S_2_V, W_Γ, V_Γ]; ring
  have h15 : V_Γ * v i0_fin - (U_Γ + P.coeff 1 * V_Γ) * v i2_fin = u j1_fin * Ã_1_Γ := by
    dsimp [Ã_1_Γ, A_1_Γ, A_2_Γ, S_1_V, T_1_V, T_2_V, S_2_V, U_Γ, V_Γ]; ring
  have h16 : (U_Γ + P.coeff 1 * V_Γ) * v i1_fin - (W_Γ + P.coeff 2 * V_Γ) * v i0_fin = u j1_fin * Ã_0_Γ := by
    dsimp [Ã_0_Γ, A_0_Γ, A_1_Γ, A_2_Γ, S_0_V, T_0_V, S_1_V, T_1_V, T_2_V, S_2_V, U_Γ, W_Γ, V_Γ]; ring
  have h_quad_alg : ∀ (X12 X02 X01 c A2 A1 A0 S2_val : ℤ),
      X12 = c * A2 →
      X02 = c * A1 →
      X01 = c * A0 →
      S2_val = A1 ^ 2 - A2 * A0 →
      X02 ^ 2 - X12 * X01 = c ^ 2 * S2_val := by
    intro X12 X02 X01 c A2 A1 A0 S2_val e12 e02 e01 eS
    linear_combination (X02 + c * A1) * e02 - X01 * e12 - c * A2 * e01 - c ^ 2 * eS
  have h17 : (S_2 * b i0_fin - S_0 * b i2_fin) ^ 2 -
      (S_1 * b i2_fin - S_2 * b i1_fin) * (S_0 * b i1_fin - S_1 * b i0_fin) = r ^ 2 * S_2 := by
    have hSb_02' : S_2 * b i0_fin - S_0 * b i2_fin = r * ã_1 := by linear_combination - hSb_02
    exact h_quad_alg _ _ _ r ã_2 ã_1 ã_0 S_2 hSb_12 hSb_02' hSb_01 h1
  have h18 : (S_2 * v i0_fin - S_0 * v i2_fin) ^ 2 -
      (S_1 * v i2_fin - S_2 * v i1_fin) * (S_0 * v i1_fin - S_1 * v i0_fin) = r ^ 2 * u j1_fin ^ 2 * S_2 := by
    have h18_raw := h_quad_alg _ _ _ (r * u j1_fin) ã_2 ã_1 ã_0 S_2 h8 h9 h10 h1
    linear_combination h18_raw
  have h19 : (b i0_fin * v i2_fin - b i2_fin * v i0_fin) ^ 2 -
      (b i2_fin * v i1_fin - b i1_fin * v i2_fin) * (b i1_fin * v i0_fin - b i0_fin * v i1_fin) =
      r ^ 2 * m_Γ ^ 2 * S_2 := by
    have h19_raw := h_quad_alg _ _ _ (r * m_Γ) ã_2 ã_1 ã_0 S_2 h11 h12 h13 h1
    linear_combination h19_raw
  have h20 : (b i0_fin * v i2_fin - b i2_fin * v i0_fin) ^ 2 -
      (b i2_fin * v i1_fin - b i1_fin * v i2_fin) * (b i1_fin * v i0_fin - b i0_fin * v i1_fin) =
      r ^ 2 * m_Γ * (v i2_fin - u j1_fin * b i2_fin) := by
    linear_combination h19 + r ^ 2 * m_Γ * hmG_S2
  have h21 : Ã_1_Γ ^ 2 - Ã_2_Γ * Ã_0_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * V_Γ := by
    have hA2_tilde : Ã_2_Γ = r * r_Γ * ã_2 := hA2_rG
    have hA1_tilde : Ã_1_Γ = r * r_Γ * ã_1 := by
      dsimp [Ã_1_Γ, ã_1]; linear_combination hA1_rG - P.coeff 2 * hA2_rG
    have hA0_tilde : Ã_0_Γ = r * r_Γ * ã_0 := by
      dsimp [Ã_0_Γ, ã_0]
      linear_combination hA0_rG - P.coeff 2 * hA1_rG + (P.coeff 2 ^ 2 - P.coeff 1) * hA2_rG
    have h21_raw := h_quad_alg Ã_2_Γ Ã_1_Γ Ã_0_Γ (r * r_Γ) ã_2 ã_1 ã_0 S_2 hA2_tilde hA1_tilde hA0_tilde h1
    have h21_alg : ∀ (Q R rG S2_val NP_v V : ℤ),
        Q = (R * rG) ^ 2 * S2_val →
        NP_v = R ^ 2 * rG →
        rG * S2_val = V →
        Q = NP_v * V := by
      intro Q R rG S2_val NP_v V eQ eNP eV
      linear_combination eQ - V * eNP + R ^ 2 * rG * eV
    exact h21_alg (Ã_1_Γ ^ 2 - Ã_2_Γ * Ã_0_Γ) r r_Γ S_2
      (N_P (v i0_fin) (v i1_fin) (v i2_fin)) V_Γ h21_raw hNPv_rG hrG_S2
  have h22 : u j1_fin * r_Γ * b i2_fin = r_Γ * v i2_fin - m_Γ * V_Γ := by
    linear_combination hmG_V
  have h23 : u j1_fin * r_Γ * b i1_fin = r_Γ * v i1_fin - m_Γ * (W_Γ + P.coeff 2 * V_Γ) := by
    linear_combination hmG_W
  have h24 : u j1_fin * r_Γ * b i0_fin = r_Γ * v i0_fin - m_Γ * (U_Γ + P.coeff 1 * V_Γ) := by
    linear_combination hmG_U
  have h25 : r_Γ * (u j0_fin * b i2_fin + N * v i2_fin) = m_Γ * W_Γ := by
    linear_combination - r_Γ * hmG_T2 + m_Γ * hrG_T2
  have h26 : r_Γ * (u j0_fin * b i1_fin + N * v i1_fin) = m_Γ * U_Γ := by
    linear_combination - r_Γ * hmG_T1 + m_Γ * hrG_T1
  have h27 : r_Γ * (u j0_fin * b i0_fin + N * v i0_fin) = - P.coeff 0 * m_Γ * V_Γ := by
    linear_combination - r_Γ * hmG_T0 - P.coeff 0 * m_Γ * hrG_S2
  have h28 : u j1_fin ^ 2 * S_2_dual - S_2_V =
      r * m_Γ * (((d : ℤ) * m_Γ - 2 * u j0_fin) * a i2_fin + u j1_fin * a i1_fin) := by
    apply h_cancel
    linear_combination
      (d : ℤ) * u j1_fin ^ 2 * hS2d_rk - r * u j1_fin ^ 2 * hk - hd_S2V +
      r * (a i1_fin * u j1_fin + a i2_fin * (u j1_fin * N - u j0_fin + (d : ℤ) * m_Γ)) * hm_Γ
  have h29 : r_Γ * (r * u j1_fin ^ 2 * k - S_2_V) =
      m_Γ * (((d : ℤ) * m_Γ - 2 * u j0_fin) * A_2_Γ + u j1_fin * A_1_Γ) := by
    linear_combination
      r_Γ * h28 - r_Γ * u j1_fin ^ 2 * hS2d_rk -
      m_Γ * ((d : ℤ) * m_Γ - 2 * u j0_fin) * hA2_rG - m_Γ * u j1_fin * hA1_rG
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩

/-- **`V_Γ`-Free Uniqueness of `(a, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` from `(r, u, v, m_Γ)` (`g = 3`)**:
For any monic cubic polynomial `P`, if two middle-divisor systems with the same `(r, u, v, m_Γ)`
satisfy `r ≠ 0`, `u_1 ≠ 0`, and `N_Γ ≠ 0` (all three of which hold unconditionally for every middle
divisor when `P` is irreducible and `B_2 ^ 2 ≤ d`), then `a₁ = a₂`, `b₁ = b₂`, `d₁ = d₂`, `N₁ = N₂`,
`r_Γ₁ = r_Γ₂`, `m₁ = m₂`, `k₁ = k₂`, `Q_AB₁ = Q_AB₂`, and `Q_AV₁ = Q_AV₂`. -/
lemma unique_of_cubic_codim_one_uv_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV₂) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x₁ : AdjoinRoot P := ∑ i : Fin pb.dim, a₁ (i.cast hdim) • pb.basis i
    let x₂ : AdjoinRoot P := ∑ i : Fin pb.dim, a₂ (i.cast hdim) • pb.basis i
    let M₁ := Algebra.leftMulMatrix pb.basis x₁
    let M₂ := Algebra.leftMulMatrix pb.basis x₂
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    Algebra.norm ℤ x₁ = (d₁ : ℤ) * r →
    Algebra.norm ℤ x₂ = (d₂ : ℤ) * r →
    (∀ i : Fin pb.dim, b₁ (i.cast hdim) * (d₁ : ℤ) = M₁.adjugate i ⟨1, by omega⟩ - M₁.adjugate i ⟨0, by omega⟩ * N₁) →
    (∀ i : Fin pb.dim, b₂ (i.cast hdim) * (d₂ : ℤ) = M₂.adjugate i ⟨1, by omega⟩ - M₂.adjugate i ⟨0, by omega⟩ * N₂) →
    u j0_fin + u j1_fin * N₁ = (d₁ : ℤ) * m_Γ →
    u j0_fin + u j1_fin * N₂ = (d₂ : ℤ) * m_Γ →
    N_Γ = (d₁ : ℤ) * r_Γ₁ →
    N_Γ = (d₂ : ℤ) * r_Γ₂ →
    N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁ →
    N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂ →
    a₁ i0_fin + a₁ i1_fin * N₁ + a₁ i2_fin * N₁ ^ 2 = (d₁ : ℤ) * k₁ →
    a₂ i0_fin + a₂ i1_fin * N₂ + a₂ i2_fin * N₂ ^ 2 = (d₂ : ℤ) * k₂ →
    u j1_fin ≠ 0 →
    N_Γ ≠ 0 →
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  intro pb hdim x₁ x₂ M₁ M₂ i0_fin i1_fin i2_fin j0_fin j1_fin N_Γ hnorm₁ hnorm₂ hdb₁ hdb₂ hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne hN_Γ_ne
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v u Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a₂ b₂ v u Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hd_NPv₁ := hcr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_NPv₂ := hcr₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNPv_ne : (fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3)
      (v i0_fin) (v i1_fin) (v i2_fin) ≠ 0 := by
    intro h0
    have h1 : r ^ 2 * N_Γ = 0 := by
      linear_combination - hd_NPv₁ + (d₁ : ℤ) * h0
    exact mul_ne_zero (pow_ne_zero 2 hr) hN_Γ_ne h1
  have hd_eq_z : (d₁ : ℤ) = (d₂ : ℤ) := by
    apply mul_right_cancel₀ hNPv_ne
    linear_combination hd_NPv₁ - hd_NPv₂
  have hd_eq : d₁ = d₂ := Nat.cast_injective hd_eq_z
  subst hd_eq
  have hd_ne : (d₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
  have hdual₁ := cubic_codim_one_dual_norm_and_cross_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v u Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hdual₂ := cubic_codim_one_dual_norm_and_cross_elimination
    hmonic hdeg3 d₁ hd₁ N₂ r hr a₂ b₂ v u Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have ha2_eq : a₁ i2_fin = a₂ i2_fin := by
    apply mul_left_cancel₀ hNPv_ne
    linear_combination hdual₁.1 - hdual₂.1
  have ha1_eq : a₁ i1_fin = a₂ i1_fin := by
    apply mul_left_cancel₀ hNPv_ne
    linear_combination hdual₁.2.1 - hdual₂.2.1
  have ha0_eq : a₁ i0_fin = a₂ i0_fin := by
    apply mul_left_cancel₀ hNPv_ne
    linear_combination hdual₁.2.2.1 - hdual₂.2.2.1
  have ha_eq : a₁ = a₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact ha0_eq
    · exact ha1_eq
    · exact ha2_eq
  subst ha_eq
  have hN_eq : N₁ = N₂ := by
    apply mul_left_cancel₀ hu₁_ne
    linear_combination hm_Γ₁ - hm_Γ₂
  subst hN_eq
  have hb_eq : b₁ = b₂ := by
    ext i
    apply mul_right_cancel₀ hd_ne
    have h1 := hdb₁ ( i.cast hdim.symm )
    have h2 := hdb₂ ( i.cast hdim.symm )
    have hcast : (i.cast hdim.symm).cast hdim = i := by ext; rfl
    rw [hcast] at h1 h2
    exact h1.trans h2.symm
  subst hb_eq
  have hr_Γ_eq : r_Γ₁ = r_Γ₂ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - hr_Γ₁ + hr_Γ₂
  have hm_eq : m₁ = m₂ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - hm₁ + hm₂
  have hk_eq : k₁ = k₂ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - hk₁ + hk₂
  have hQ_AB_eq : Q_AB₁ = Q_AB₂ := by
    apply mul_left_cancel₀ hmonic.ne_zero
    rw [← hQ_AB₁, ← hQ_AB₂]
  have hQ_AV_eq : Q_AV₁ = Q_AV₂ := by
    apply mul_left_cancel₀ hmonic.ne_zero
    rw [← hQ_AV₁, ← hQ_AV₂]
  exact ⟨rfl, rfl, rfl, rfl, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

/-- **Unconditional `V_Γ`-Free Polynomial Elimination in `(u, v, r_Γ, m_Γ)` (`g = 3`)**:
For any monic cubic polynomial `P`, any root factorization `A * B - C r * (X - C N) = P * Q_AB`,
and any codimension-1 multiplier `A * V - C r * Γ = P * Q_AV` with `u_0 + u_1 * N = d * m_Γ`,
`N_Γ = d * r_Γ`, `P.eval N = d * m`, and `A.eval N = d * k`:
1. Adjugate norm and discriminant identities:
   `(2 * u_0 * A_{2,Γ} - u_1 * A_{1,Γ}) ^ 2 - 4 * N_Γ * A_{2,Γ} * S_{2,V} = u_1 ^ 2 * (A_{1,Γ} ^ 2 - 4 * A_{0,Γ} * A_{2,Γ})`,
   `N_P(S_0, S_1, S_2) = (d : ℤ) ^ 2 * r ^ 2`,
   `N_P(v_0 - u_1 * b_0, v_1 - u_1 * b_1, v_2 - u_1 * b_2) = (d : ℤ) ^ 2 * r ^ 2 * m_Γ ^ 3`, and
   `N_P(U_Γ + P_1 * V_Γ, W_Γ + P_2 * V_Γ, V_Γ) = N_Γ ^ 2 * N_P(v_0, v_1, v_2)`.
2. `V_Γ`-free polynomial expressions in `(u, v, r_Γ, m_Γ)` for `N`, `m`, `S_{2,dual}`, `B(N)`, `Q_AB(N)`, and `N_P(b)`:
   `u_1 * r_Γ * N = N_Γ * m_Γ - r_Γ * u_0`,
   `r_Γ ^ 2 * u_1 ^ 3 * m = - r_Γ ^ 3 + r_Γ ^ 2 * (3 * u_0 ^ 2 - 2 * P_2 * u_0 * u_1 + P_1 * u_1 ^ 2) * m_Γ - r_Γ * N_Γ * (3 * u_0 - P_2 * u_1) * m_Γ ^ 2 + N_Γ ^ 2 * m_Γ ^ 3`,
   `r_Γ ^ 2 * u_1 ^ 2 * S_{2,dual} = r_Γ ^ 2 * S_{2,V} - r_Γ * (2 * u_0 * A_{2,Γ} - u_1 * A_{1,Γ}) * m_Γ + N_Γ * A_{2,Γ} * m_Γ ^ 2`,
   `(2 * N_Γ * A_{2,Γ} * m_Γ - r_Γ * (2 * u_0 * A_{2,Γ} - u_1 * A_{1,Γ})) ^ 2 - r_Γ ^ 2 * u_1 ^ 2 * (A_{1,Γ} ^ 2 - 4 * A_{0,Γ} * A_{2,Γ}) = 4 * N_Γ * A_{2,Γ} * r_Γ ^ 2 * u_1 ^ 2 * S_{2,dual}`,
   `r_Γ ^ 3 * u_1 ^ 3 * (b_0 + b_1 * N + b_2 * N ^ 2) = V_Γ * (r_Γ ^ 3 - r_Γ ^ 2 * (3 * u_0 ^ 2 - 2 * P_2 * u_0 * u_1 + P_1 * u_1 ^ 2) * m_Γ + r_Γ * N_Γ * (3 * u_0 - P_2 * u_1) * m_Γ ^ 2 - N_Γ ^ 2 * m_Γ ^ 3)`,
   `r * r_Γ ^ 3 * u_1 ^ 2 * Q_AB.eval N = - V_Γ * (r_Γ ^ 2 * S_{2,V} - r_Γ * (2 * u_0 * A_{2,Γ} - u_1 * A_{1,Γ}) * m_Γ + N_Γ * A_{2,Γ} * m_Γ ^ 2)`, and
   `r_Γ ^ 3 * u_1 ^ 3 * N_P(b_0, b_1, b_2) = N_P(v_0, v_1, v_2) * (r_Γ ^ 3 - r_Γ ^ 2 * (3 * u_0 ^ 2 - 2 * P_2 * u_0 * u_1 + P_1 * u_1 ^ 2) * m_Γ + r_Γ * N_Γ * (3 * u_0 - P_2 * u_1) * m_Γ ^ 2 - N_Γ ^ 2 * m_Γ ^ 3)`. -/
lemma cubic_codim_one_m_gamma_polynomial_elimination
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ)
    (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_0 : ℤ := T_1 + P.coeff 1 * S_2
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ →
    N_Γ = (d : ℤ) * r_Γ →
    N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m →
    a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k →
    (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) ^ 2 - 4 * N_Γ * A_2_Γ * S_2_V =
      u j1_fin ^ 2 * (A_1_Γ ^ 2 - 4 * A_0_Γ * A_2_Γ) ∧
    N_P S_0 S_1 S_2 = (d : ℤ) ^ 2 * r ^ 2 ∧
    N_P (v i0_fin - u j1_fin * b i0_fin) (v i1_fin - u j1_fin * b i1_fin) (v i2_fin - u j1_fin * b i2_fin) =
      (d : ℤ) ^ 2 * r ^ 2 * m_Γ ^ 3 ∧
    N_P (U_Γ + P.coeff 1 * V_Γ) (W_Γ + P.coeff 2 * V_Γ) V_Γ =
      N_Γ ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) ∧
    u j1_fin * r_Γ * N = N_Γ * m_Γ - r_Γ * u j0_fin ∧
    r_Γ ^ 2 * u j1_fin ^ 3 * m =
      - r_Γ ^ 3 +
      r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ -
      r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 +
      N_Γ ^ 2 * m_Γ ^ 3 ∧
    r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual =
      r_Γ ^ 2 * S_2_V - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ +
      N_Γ * A_2_Γ * m_Γ ^ 2 ∧
    (2 * N_Γ * A_2_Γ * m_Γ - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ)) ^ 2 -
      r_Γ ^ 2 * u j1_fin ^ 2 * (A_1_Γ ^ 2 - 4 * A_0_Γ * A_2_Γ) =
      4 * N_Γ * A_2_Γ * r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual ∧
    r_Γ ^ 3 * u j1_fin ^ 3 * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) =
      V_Γ * (r_Γ ^ 3 -
        r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ +
        r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 -
        N_Γ ^ 2 * m_Γ ^ 3) ∧
    r * r_Γ ^ 3 * u j1_fin ^ 2 * Q_AB.eval N =
      - V_Γ * (r_Γ ^ 2 * S_2_V - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ +
        N_Γ * A_2_Γ * m_Γ ^ 2) ∧
    r_Γ ^ 3 * u j1_fin ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * (r_Γ ^ 3 -
        r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ +
        r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 -
        N_Γ ^ 2 * m_Γ ^ 3) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin S_2 T_2 S_1 T_1 S_0 S_2_dual S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb hm_Γ hr_Γ hm hk
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hNPv_rG : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := hcof.1
  have hNPb_m : N_P (b i0_fin) (b i1_fin) (b i2_fin) = - r ^ 2 * m := hcof.2.1
  have hrG_S2 : r_Γ * S_2 = V_Γ := hcof.2.2.2.2.2.1
  have hrG_S1 : r_Γ * S_1 = W_Γ + P.coeff 2 * V_Γ := hcof.2.2.2.2.2.2.2.1
  have hrG_S0 : r_Γ * S_0 = U_Γ + P.coeff 1 * V_Γ := hcof.2.2.2.2.2.2.2.2.2.1
  have hmG_S2 : m_Γ * S_2 = v i2_fin - u j1_fin * b i2_fin := hcof.2.2.2.2.2.2.2.2.2.2.1
  have hmG_S1 : m_Γ * S_1 = v i1_fin - u j1_fin * b i1_fin := hcof.2.2.2.2.2.2.2.2.2.2.2.1
  have hmG_S0 : m_Γ * S_0 = v i0_fin - u j1_fin * b i0_fin := hcof.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrG_Beval : r_Γ * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) = - V_Γ * m :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS2d_rk : S_2_dual = r * k :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrG_QAB : r_Γ * Q_AB.eval N = - V_Γ * k :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h32 : u j1_fin ^ 3 * m + r_Γ =
      m_Γ * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
      (d : ℤ) * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) + (d : ℤ) ^ 2 * m_Γ ^ 3 :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdual_q := cubic_codim_one_cross_product_and_quadratic_duality
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hA_S2V : u j0_fin ^ 2 * A_2_Γ - u j0_fin * u j1_fin * A_1_Γ + u j1_fin ^ 2 * A_0_Γ = N_Γ * S_2_V :=
    hdual_q.2.2.2.2.2.2.1
  have h29_k : r_Γ * (r * u j1_fin ^ 2 * k - S_2_V) =
      m_Γ * (((d : ℤ) * m_Γ - 2 * u j0_fin) * A_2_Γ + u j1_fin * A_1_Γ) :=
    hdual_q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h1 : (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) ^ 2 - 4 * N_Γ * A_2_Γ * S_2_V =
      u j1_fin ^ 2 * (A_1_Γ ^ 2 - 4 * A_0_Γ * A_2_Γ) := by
    have h1_alg : ∀ (u0 u1 A2 A1 A0 NG S2V : ℤ),
        u0 ^ 2 * A2 - u0 * u1 * A1 + u1 ^ 2 * A0 = NG * S2V →
        (2 * u0 * A2 - u1 * A1) ^ 2 - 4 * NG * A2 * S2V = u1 ^ 2 * (A1 ^ 2 - 4 * A0 * A2) := by
      intro u0 u1 A2 A1 A0 NG S2V e
      linear_combination 4 * A2 * e
    exact h1_alg (u j0_fin) (u j1_fin) A_2_Γ A_1_Γ A_0_Γ N_Γ S_2_V hA_S2V
  have hNP_hom : ∀ (c x0 x1 x2 : ℤ), N_P (c * x0) (c * x1) (c * x2) = c ^ 3 * N_P x0 x1 x2 := by
    intro c x0 x1 x2; dsimp [N_P]; ring
  have hNP_adj : N_P S_0 S_1 S_2 = N_P (a i0_fin) (a i1_fin) (a i2_fin) ^ 2 := by
    dsimp [N_P, S_0, S_1, S_2, T_1, T_2]; ring
  have h2 : N_P S_0 S_1 S_2 = (d : ℤ) ^ 2 * r ^ 2 := by
    rw [hNP_adj, ← hdr]; ring
  have h3 : N_P (v i0_fin - u j1_fin * b i0_fin) (v i1_fin - u j1_fin * b i1_fin)
      (v i2_fin - u j1_fin * b i2_fin) = (d : ℤ) ^ 2 * r ^ 2 * m_Γ ^ 3 := by
    rw [← hmG_S0, ← hmG_S1, ← hmG_S2, hNP_hom, h2]; ring
  have h4 : N_P (U_Γ + P.coeff 1 * V_Γ) (W_Γ + P.coeff 2 * V_Γ) V_Γ =
      N_Γ ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
    rw [← hrG_S0, ← hrG_S1, ← hrG_S2, hNP_hom, h2]
    linear_combination - (N_Γ + (d : ℤ) * r_Γ) * r ^ 2 * r_Γ * hr_Γ - N_Γ ^ 2 * hNPv_rG
  have h5 : u j1_fin * r_Γ * N = N_Γ * m_Γ - r_Γ * u j0_fin := by
    linear_combination r_Γ * hm_Γ - m_Γ * hr_Γ
  have h6 : r_Γ ^ 2 * u j1_fin ^ 3 * m =
      - r_Γ ^ 3 +
      r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ -
      r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 +
      N_Γ ^ 2 * m_Γ ^ 3 := by
    have h6_alg : ∀ (rG u1 m_val mG Q1 Q2 D NG : ℤ),
        u1 ^ 3 * m_val + rG = mG * Q1 - D * mG ^ 2 * Q2 + D ^ 2 * mG ^ 3 →
        NG = D * rG →
        rG ^ 2 * u1 ^ 3 * m_val = - rG ^ 3 + rG ^ 2 * Q1 * mG - rG * NG * Q2 * mG ^ 2 + NG ^ 2 * mG ^ 3 := by
      intro rG u1 m_val mG Q1 Q2 D NG e32 eNG
      linear_combination
        rG ^ 2 * e32 - mG ^ 2 * (- rG * Q2 + (NG + D * rG) * mG) * eNG
    exact h6_alg r_Γ (u j1_fin) m m_Γ _ _ (d : ℤ) N_Γ h32 hr_Γ
  have h7 : r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual =
      r_Γ ^ 2 * S_2_V - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ +
      N_Γ * A_2_Γ * m_Γ ^ 2 := by
    have h7_alg : ∀ (rG R u1 k_val S2d S2V mG D u0 A2 A1 NG : ℤ),
        rG * (R * u1 ^ 2 * k_val - S2V) = mG * ((D * mG - 2 * u0) * A2 + u1 * A1) →
        S2d = R * k_val →
        NG = D * rG →
        rG ^ 2 * u1 ^ 2 * S2d = rG ^ 2 * S2V - rG * (2 * u0 * A2 - u1 * A1) * mG + NG * A2 * mG ^ 2 := by
      intro rG R u1 k_val S2d S2V mG D u0 A2 A1 NG e29 eS eNG
      linear_combination rG * e29 + rG ^ 2 * u1 ^ 2 * eS - mG ^ 2 * A2 * eNG
    exact h7_alg r_Γ r (u j1_fin) k S_2_dual S_2_V m_Γ (d : ℤ) (u j0_fin) A_2_Γ A_1_Γ N_Γ h29_k hS2d_rk hr_Γ
  have h8 : (2 * N_Γ * A_2_Γ * m_Γ - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ)) ^ 2 -
      r_Γ ^ 2 * u j1_fin ^ 2 * (A_1_Γ ^ 2 - 4 * A_0_Γ * A_2_Γ) =
      4 * N_Γ * A_2_Γ * r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual := by
    have h8_alg : ∀ (NG A2 mG rG L u1 D_A S2V S2d : ℤ),
        L ^ 2 - 4 * NG * A2 * S2V = u1 ^ 2 * D_A →
        rG ^ 2 * u1 ^ 2 * S2d = rG ^ 2 * S2V - rG * L * mG + NG * A2 * mG ^ 2 →
        (2 * NG * A2 * mG - rG * L) ^ 2 - rG ^ 2 * u1 ^ 2 * D_A =
          4 * NG * A2 * rG ^ 2 * u1 ^ 2 * S2d := by
      intro NG A2 mG rG L u1 D_A S2V S2d e1 e7
      linear_combination rG ^ 2 * e1 - 4 * NG * A2 * e7
    exact h8_alg N_Γ A_2_Γ m_Γ r_Γ (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) (u j1_fin)
      (A_1_Γ ^ 2 - 4 * A_0_Γ * A_2_Γ) S_2_V S_2_dual h1 h7
  have h9 : r_Γ ^ 3 * u j1_fin ^ 3 * (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) =
      V_Γ * (r_Γ ^ 3 -
        r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ +
        r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 -
        N_Γ ^ 2 * m_Γ ^ 3) := by
    have h9_alg : ∀ (rG u1 B_ev V m_val RHS : ℤ),
        rG * B_ev = - V * m_val →
        rG ^ 2 * u1 ^ 3 * m_val = - RHS →
        rG ^ 3 * u1 ^ 3 * B_ev = V * RHS := by
      intro rG u1 B_ev V m_val RHS eB em
      linear_combination rG ^ 2 * u1 ^ 3 * eB - V * em
    have h6_neg : r_Γ ^ 2 * u j1_fin ^ 3 * m = - (r_Γ ^ 3 -
        r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ +
        r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 -
        N_Γ ^ 2 * m_Γ ^ 3) := by linear_combination h6
    exact h9_alg r_Γ (u j1_fin) (b i0_fin + b i1_fin * N + b i2_fin * N ^ 2) V_Γ m _ hrG_Beval h6_neg
  have h10 : r * r_Γ ^ 3 * u j1_fin ^ 2 * Q_AB.eval N =
      - V_Γ * (r_Γ ^ 2 * S_2_V - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ +
        N_Γ * A_2_Γ * m_Γ ^ 2) := by
    have h10_alg : ∀ (R rG u1 Q_ev V k_val S2d RHS : ℤ),
        rG * Q_ev = - V * k_val →
        S2d = R * k_val →
        rG ^ 2 * u1 ^ 2 * S2d = RHS →
        R * rG ^ 3 * u1 ^ 2 * Q_ev = - V * RHS := by
      intro R rG u1 Q_ev V k_val S2d RHS eQ eS e7
      linear_combination R * rG ^ 2 * u1 ^ 2 * eQ + V * rG ^ 2 * u1 ^ 2 * eS - V * e7
    exact h10_alg r r_Γ (u j1_fin) (Q_AB.eval N) V_Γ k S_2_dual _ hrG_QAB hS2d_rk h7
  have h11 : r_Γ ^ 3 * u j1_fin ^ 3 * N_P (b i0_fin) (b i1_fin) (b i2_fin) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * (r_Γ ^ 3 -
        r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ +
        r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 -
        N_Γ ^ 2 * m_Γ ^ 3) := by
    have h11_alg : ∀ (rG u1 NP_b NP_v R m_val RHS : ℤ),
        NP_b = - R ^ 2 * m_val →
        NP_v = R ^ 2 * rG →
        rG ^ 2 * u1 ^ 3 * m_val = - RHS →
        rG ^ 3 * u1 ^ 3 * NP_b = NP_v * RHS := by
      intro rG u1 NP_b NP_v R m_val RHS eNPb eNPv em
      linear_combination rG ^ 3 * u1 ^ 3 * eNPb - R ^ 2 * rG * em - RHS * eNPv
    have h6_neg : r_Γ ^ 2 * u j1_fin ^ 3 * m = - (r_Γ ^ 3 -
        r_Γ ^ 2 * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * m_Γ +
        r_Γ * N_Γ * (3 * u j0_fin - P.coeff 2 * u j1_fin) * m_Γ ^ 2 -
        N_Γ ^ 2 * m_Γ ^ 3) := by linear_combination h6
    exact h11_alg r_Γ (u j1_fin) (N_P (b i0_fin) (b i1_fin) (b i2_fin))
      (N_P (v i0_fin) (v i1_fin) (v i2_fin)) r m _ hNPb_m hNPv_rG h6_neg
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

set_option maxHeartbeats 800000 in
/-- **Full Dual Adjugate System, Dual Cross Products, and Mutual Adjugate Duality of `(S_Γ, A_Γ)` (`g = 3`)**:
Under the hypotheses of `cubic_codim_one_cofactor_m_gamma_r_gamma_system`:
1. All six dual adjugate coordinates `(S_{0,dual}, S_{1,dual}, S_{2,dual}, T_{0,dual}, T_{1,dual}, T_{2,dual})`
   of `b` are given in terms of `(r, k, m, N, a_1, a_2)` by:
   `S_{2,dual} = r * k`,
   `T_{2,dual} = r * (N * k - a_2 * m)`,
   `S_{1,dual} = r * ((N + P.coeff 2) * k - a_2 * m)`,
   `T_{1,dual} = r * (N * (N + P.coeff 2) * k - (a_2 * N + a_1) * m)`,
   `S_{0,dual} = r * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * k - (a_2 * N + a_1) * m)`,
   `T_{0,dual} = - P.coeff 0 * r * k`,
   and satisfy `T_{i,dual} - S_{i,dual} * N = - r * m * a_i` for all `i ∈ {0, 1, 2}`.
2. Dual 3D cross products `(S_{0,dual}, S_{1,dual}, S_{2,dual}) × a = r * b̃` and bilinear `(k, m)`-reconstruction
   of `b̃ = (b_0 - P_1 b_2 - P_2 (b_1 - P_2 b_2), b_1 - P_2 b_2, b_2)`:
   `S_{1,dual} * a_2 - S_{2,dual} * a_1 = r * b̃_2`,
   `S_{2,dual} * a_0 - S_{0,dual} * a_2 = r * b̃_1`,
   `S_{0,dual} * a_1 - S_{1,dual} * a_0 = r * b̃_0`,
   `b̃_2 = ((N + P.coeff 2) * a_2 - a_1) * k - a_2 ^ 2 * m`,
   `b̃_1 = (a_0 - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * a_2) * k + a_2 * (a_2 * N + a_1) * m`,
   `b̃_0 = ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * a_1 - (N + P.coeff 2) * a_0) * k + (a_0 * a_2 - a_1 * (a_2 * N + a_1)) * m`,
   and `(S_{2,dual} * a_0 - S_{0,dual} * a_2) ^ 2 - (S_{1,dual} * a_2 - S_{2,dual} * a_1) * (S_{0,dual} * a_1 - S_{1,dual} * a_0) = r ^ 2 * S_{2,dual}`.
3. Universal mutual-adjugate duality between `S_Γ = (U_Γ + P_1 V_Γ, W_Γ + P_2 V_Γ, V_Γ)` and `A_Γ = (A_{0,Γ}, A_{1,Γ}, A_{2,Γ})`:
   `(W_Γ + P.coeff 2 * V_Γ) * W_Γ - V_Γ * U_Γ = N_Γ * A_{2,Γ}`,
   `- (U_Γ + P.coeff 1 * V_Γ) * W_Γ - P.coeff 0 * V_Γ ^ 2 = N_Γ * (A_{1,Γ} - P.coeff 2 * A_{2,Γ})`,
   `(U_Γ + P.coeff 1 * V_Γ) * (U_Γ - P.coeff 2 * W_Γ) + P.coeff 0 * V_Γ * W_Γ = N_Γ * (A_{0,Γ} - P.coeff 1 * A_{2,Γ})`,
   `A_{0,Γ} * (P.coeff 2 * A_{2,Γ} - A_{1,Γ}) - P.coeff 0 * A_{2,Γ} ^ 2 = N_P(v) * W_Γ`,
   `A_{0,Γ} * Ã_{0,Γ} + P.coeff 0 * A_{2,Γ} * Ã_{1,Γ} = N_P(v) * U_Γ`,
   `N_P(A_{0,Γ}, A_{1,Γ}, A_{2,Γ}) = N_Γ * N_P(v) ^ 2`,
   `A_{2,Γ} ^ 2 - (u_0 * A_{2,Γ} + u_1 * (A_{1,Γ} - P.coeff 2 * A_{2,Γ})) * S_{2,V} = u_1 ^ 2 * N_P(v) * v_2`. -/
lemma cubic_codim_one_full_dual_adjugate_and_cross_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let bt_2 : ℤ := b i2_fin
    let bt_1 : ℤ := b i1_fin - P.coeff 2 * b i2_fin
    let bt_0 : ℤ := b i0_fin - P.coeff 1 * b i2_fin - P.coeff 2 * (b i1_fin - P.coeff 2 * b i2_fin)
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let S_1_dual : ℤ := T_2_dual + P.coeff 2 * S_2_dual
    let T_1_dual : ℤ := b i0_fin * (b i0_fin - P.coeff 1 * b i2_fin - P.coeff 2 * (b i1_fin - P.coeff 2 * b i2_fin)) -
      b i2_fin * (- P.coeff 0 * (b i1_fin - P.coeff 2 * b i2_fin))
    let S_0_dual : ℤ := T_1_dual + P.coeff 1 * S_2_dual
    let T_0_dual : ℤ := - P.coeff 0 * S_2_dual
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let Ã_1_Γ : ℤ := A_1_Γ - P.coeff 2 * A_2_Γ
    let Ã_0_Γ : ℤ := A_0_Γ - P.coeff 1 * A_2_Γ - P.coeff 2 * (A_1_Γ - P.coeff 2 * A_2_Γ)
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ →
    N_Γ = (d : ℤ) * r_Γ →
    N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m →
    a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k →
    S_2_dual = r * k ∧
    T_2_dual = r * (N * k - a i2_fin * m) ∧
    S_1_dual = r * ((N + P.coeff 2) * k - a i2_fin * m) ∧
    T_1_dual = r * (N * (N + P.coeff 2) * k - (a i2_fin * N + a i1_fin) * m) ∧
    S_0_dual = r * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * k - (a i2_fin * N + a i1_fin) * m) ∧
    T_0_dual = - P.coeff 0 * r * k ∧
    T_2_dual - S_2_dual * N = - r * m * a i2_fin ∧
    T_1_dual - S_1_dual * N = - r * m * a i1_fin ∧
    T_0_dual - S_0_dual * N = - r * m * a i0_fin ∧
    bt_2 = ((N + P.coeff 2) * a i2_fin - a i1_fin) * k - a i2_fin ^ 2 * m ∧
    bt_1 = (a i0_fin - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i2_fin) * k +
      a i2_fin * (a i2_fin * N + a i1_fin) * m ∧
    bt_0 = ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i1_fin - (N + P.coeff 2) * a i0_fin) * k +
      (a i0_fin * a i2_fin - a i1_fin * (a i2_fin * N + a i1_fin)) * m ∧
    S_1_dual * a i2_fin - S_2_dual * a i1_fin = r * bt_2 ∧
    S_2_dual * a i0_fin - S_0_dual * a i2_fin = r * bt_1 ∧
    S_0_dual * a i1_fin - S_1_dual * a i0_fin = r * bt_0 ∧
    (S_2_dual * a i0_fin - S_0_dual * a i2_fin) ^ 2 -
      (S_1_dual * a i2_fin - S_2_dual * a i1_fin) * (S_0_dual * a i1_fin - S_1_dual * a i0_fin) =
      r ^ 2 * S_2_dual ∧
    (W_Γ + P.coeff 2 * V_Γ) * W_Γ - V_Γ * U_Γ = N_Γ * A_2_Γ ∧
    - (U_Γ + P.coeff 1 * V_Γ) * W_Γ - P.coeff 0 * V_Γ ^ 2 = N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) ∧
    (U_Γ + P.coeff 1 * V_Γ) * (U_Γ - P.coeff 2 * W_Γ) + P.coeff 0 * V_Γ * W_Γ =
      N_Γ * (A_0_Γ - P.coeff 1 * A_2_Γ) ∧
    A_0_Γ * (P.coeff 2 * A_2_Γ - A_1_Γ) - P.coeff 0 * A_2_Γ ^ 2 =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * W_Γ ∧
    A_0_Γ * Ã_0_Γ + P.coeff 0 * A_2_Γ * Ã_1_Γ =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * U_Γ ∧
    N_P A_0_Γ A_1_Γ A_2_Γ = N_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 ∧
    A_2_Γ ^ 2 - (u j0_fin * A_2_Γ + u j1_fin * (A_1_Γ - P.coeff 2 * A_2_Γ)) * S_2_V =
      u j1_fin ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin ∧
    W_Γ + P.coeff 2 * V_Γ =
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i1_fin -
        u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin ∧
    U_Γ + P.coeff 1 * V_Γ =
      P.coeff 0 * u j0_fin * u j1_fin * v i2_fin -
        P.coeff 0 * u j1_fin ^ 2 * v i1_fin +
        (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * v i0_fin ∧
    N_Γ * T_2_V =
      (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * A_2_Γ +
        u j0_fin ^ 2 * A_1_Γ - u j0_fin * u j1_fin * A_0_Γ ∧
    N_Γ * S_1_V =
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_2_Γ +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_1_Γ -
        u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_0_Γ ∧
    N_Γ * T_1_V =
      - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_2_Γ +
        u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_1_Γ +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_0_Γ ∧
    N_Γ * S_0_V =
      P.coeff 0 * u j0_fin * u j1_fin * A_2_Γ -
        P.coeff 0 * u j1_fin ^ 2 * A_1_Γ +
        (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * A_0_Γ := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin
    bt_2 bt_1 bt_0 S_2_dual T_2_dual S_1_dual T_1_dual S_0_dual T_0_dual
    S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ Ã_1_Γ Ã_0_Γ
    N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb hm_Γ hr_Γ hm hk
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
    a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
  let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
    P.coeff 0 * a i2_fin ^ 2
  let S_1 : ℤ := T_2 + P.coeff 2 * S_2
  let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
    a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
  let S_0 : ℤ := T_1 + P.coeff 1 * S_2
  let T_0 : ℤ := - P.coeff 0 * S_2
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm_x hdb
  have hdb2 : (d : ℤ) * b i2_fin = T_2 - S_2 * N := hun.2.2.2.2.2.2.2.2.1
  have hdb1 : (d : ℤ) * b i1_fin = T_1 - S_1 * N := by
    rw [hun.2.2.2.2.2.2.2.2.2.2.1]
    dsimp [S_1, T_1]
    have hT2 := hun.2.1
    linear_combination - N * hT2
  have hdb0 : (d : ℤ) * b i0_fin = T_0 - S_0 * N := by
    rw [hun.2.2.2.2.2.2.2.2.2.2.2.1]
    dsimp [S_0, T_0, T_1, S_2]
    ring
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hS2d_rk : S_2_dual = r * k := hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2d_m : T_2_dual - S_2_dual * N = - r * a i2_fin * m :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2d : T_2_dual = r * (N * k - a i2_fin * m) := by
    linear_combination hT2d_m + N * hS2d_rk
  have hS1d : S_1_dual = r * ((N + P.coeff 2) * k - a i2_fin * m) := by
    dsimp [S_1_dual]
    linear_combination hT2d + P.coeff 2 * hS2d_rk
  have hT2d_eval : T_2_dual - S_2_dual * N = - r * m * a i2_fin := by
    linear_combination hT2d_m
  have hb2_km : bt_2 = ((N + P.coeff 2) * a i2_fin - a i1_fin) * k - a i2_fin ^ 2 * m := by
    apply mul_left_cancel₀ hd_ne
    have h_id : T_2 - S_2 * N =
        ((N + P.coeff 2) * a i2_fin - a i1_fin) * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) -
        a i2_fin ^ 2 * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
      dsimp [T_2, S_2]; ring
    dsimp [bt_2]
    linear_combination hdb2 - h_id + ((N + P.coeff 2) * a i2_fin - a i1_fin) * hk - a i2_fin ^ 2 * hm
  have hb1_km : bt_1 = (a i0_fin - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i2_fin) * k +
      a i2_fin * (a i2_fin * N + a i1_fin) * m := by
    apply mul_left_cancel₀ hd_ne
    have h_id : (T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N) =
        (a i0_fin - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i2_fin) * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) +
        a i2_fin * (a i2_fin * N + a i1_fin) * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
      dsimp [T_1, S_1, T_2, S_2]; ring
    dsimp [bt_1]
    linear_combination hdb1 - P.coeff 2 * hdb2 - h_id +
      (a i0_fin - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i2_fin) * hk +
      a i2_fin * (a i2_fin * N + a i1_fin) * hm
  have hb0_km : bt_0 = ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i1_fin - (N + P.coeff 2) * a i0_fin) * k +
      (a i0_fin * a i2_fin - a i1_fin * (a i2_fin * N + a i1_fin)) * m := by
    apply mul_left_cancel₀ hd_ne
    have h_id : (T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N) -
        P.coeff 2 * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) =
        ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i1_fin - (N + P.coeff 2) * a i0_fin) *
          (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) +
        (a i0_fin * a i2_fin - a i1_fin * (a i2_fin * N + a i1_fin)) *
          (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) := by
      dsimp [T_0, S_0, T_1, S_1, T_2, S_2]; ring
    dsimp [bt_0]
    linear_combination hdb0 - P.coeff 1 * hdb2 - P.coeff 2 * (hdb1 - P.coeff 2 * hdb2) - h_id +
      ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i1_fin - (N + P.coeff 2) * a i0_fin) * hk +
      (a i0_fin * a i2_fin - a i1_fin * (a i2_fin * N + a i1_fin)) * hm
  have hS2d_bt : S_2_dual = bt_1 ^ 2 - bt_2 * bt_0 := by
    dsimp [S_2_dual, bt_2, bt_1, bt_0]; ring
  have hS0d : S_0_dual = r * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * k - (a i2_fin * N + a i1_fin) * m) := by
    apply mul_left_cancel₀ hd_ne
    apply mul_left_cancel₀ hd_ne
    have hS0d_d2 : (d : ℤ) * ((d : ℤ) * S_0_dual) =
        ((d : ℤ) * b i0_fin) * ((d : ℤ) * b i0_fin - P.coeff 1 * ((d : ℤ) * b i2_fin) -
          P.coeff 2 * ((d : ℤ) * b i1_fin - P.coeff 2 * ((d : ℤ) * b i2_fin))) -
        ((d : ℤ) * b i2_fin) * (- P.coeff 0 * ((d : ℤ) * b i1_fin - P.coeff 2 * ((d : ℤ) * b i2_fin))) +
        P.coeff 1 * (((d : ℤ) * b i1_fin) * ((d : ℤ) * b i1_fin - P.coeff 2 * ((d : ℤ) * b i2_fin)) -
          ((d : ℤ) * b i2_fin) * ((d : ℤ) * b i0_fin - P.coeff 1 * ((d : ℤ) * b i2_fin))) := by
      dsimp [S_0_dual, T_1_dual, S_2_dual]; ring
    have h_aux : (T_0 - S_0 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N) -
          P.coeff 2 * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N))) -
        (T_2 - S_2 * N) * (- P.coeff 0 * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N))) +
        P.coeff 1 * ((T_1 - S_1 * N) * ((T_1 - S_1 * N) - P.coeff 2 * (T_2 - S_2 * N)) -
          (T_2 - S_2 * N) * ((T_0 - S_0 * N) - P.coeff 1 * (T_2 - S_2 * N))) =
        N_P (a i0_fin) (a i1_fin) (a i2_fin) *
          ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) -
            (a i2_fin * N + a i1_fin) * (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0)) := by
      dsimp [S_0, S_1, S_2, T_0, T_1, T_2, N_P]; ring
    have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
    rw [hS0d_d2, hdb0, hdb1, hdb2, h_aux, ← hdr, hk, hm]
    ring
  have hT1d : T_1_dual = r * (N * (N + P.coeff 2) * k - (a i2_fin * N + a i1_fin) * m) := by
    have hS0_def : T_1_dual = S_0_dual - P.coeff 1 * S_2_dual := by dsimp [S_0_dual]; ring
    rw [hS0_def, hS0d, hS2d_rk]; ring
  have hT0d : T_0_dual = - P.coeff 0 * r * k := by
    dsimp [T_0_dual]; rw [hS2d_rk]; ring
  have hT1d_eval : T_1_dual - S_1_dual * N = - r * m * a i1_fin := by
    rw [hT1d, hS1d]; ring
  have hT0d_eval : T_0_dual - S_0_dual * N = - r * m * a i0_fin := by
    rw [hT0d, hS0d]
    linear_combination r * m * hk - r * k * hm
  have hcr_dual_2 : S_1_dual * a i2_fin - S_2_dual * a i1_fin = r * bt_2 := by
    rw [hS1d, hS2d_rk, hb2_km]; ring
  have hcr_dual_1 : S_2_dual * a i0_fin - S_0_dual * a i2_fin = r * bt_1 := by
    rw [hS2d_rk, hS0d, hb1_km]; ring
  have hcr_dual_0 : S_0_dual * a i1_fin - S_1_dual * a i0_fin = r * bt_0 := by
    rw [hS0d, hS1d, hb0_km]; ring
  have hcr_dual_quad : (S_2_dual * a i0_fin - S_0_dual * a i2_fin) ^ 2 -
      (S_1_dual * a i2_fin - S_2_dual * a i1_fin) * (S_0_dual * a i1_fin - S_1_dual * a i0_fin) =
      r ^ 2 * S_2_dual := by
    rw [hcr_dual_2, hcr_dual_1, hcr_dual_0, hS2d_bt]; ring
  have hSG_AG_2 : (W_Γ + P.coeff 2 * V_Γ) * W_Γ - V_Γ * U_Γ = N_Γ * A_2_Γ := by
    dsimp [W_Γ, V_Γ, U_Γ, N_Γ, A_2_Γ, T_2_V, S_2_V]; ring
  have hSG_AG_1 : - (U_Γ + P.coeff 1 * V_Γ) * W_Γ - P.coeff 0 * V_Γ ^ 2 =
      N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) := by
    dsimp [W_Γ, V_Γ, U_Γ, N_Γ, A_1_Γ, A_2_Γ, T_1_V, S_1_V, T_2_V, S_2_V]; ring
  have hSG_AG_0 : (U_Γ + P.coeff 1 * V_Γ) * (U_Γ - P.coeff 2 * W_Γ) + P.coeff 0 * V_Γ * W_Γ =
      N_Γ * (A_0_Γ - P.coeff 1 * A_2_Γ) := by
    dsimp [W_Γ, V_Γ, U_Γ, N_Γ, A_0_Γ, A_2_Γ, T_0_V, S_0_V, T_1_V, T_2_V, S_2_V]; ring
  have hAG_SG_W : A_0_Γ * (P.coeff 2 * A_2_Γ - A_1_Γ) - P.coeff 0 * A_2_Γ ^ 2 =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * W_Γ := by
    dsimp [A_0_Γ, A_1_Γ, A_2_Γ, T_0_V, S_0_V, T_1_V, S_1_V, T_2_V, S_2_V, N_P, W_Γ]; ring
  have hAG_SG_U : A_0_Γ * Ã_0_Γ + P.coeff 0 * A_2_Γ * Ã_1_Γ =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * U_Γ := by
    dsimp [Ã_0_Γ, Ã_1_Γ, A_0_Γ, A_1_Γ, A_2_Γ, T_0_V, S_0_V, T_1_V, S_1_V, T_2_V, S_2_V, N_P, U_Γ]; ring
  have hNP_AG : N_P A_0_Γ A_1_Γ A_2_Γ = N_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 := by
    dsimp [A_0_Γ, A_1_Γ, A_2_Γ, T_0_V, S_0_V, T_1_V, S_1_V, T_2_V, S_2_V, N_P, N_Γ]; ring
  have hA2_S2V_v2 : A_2_Γ ^ 2 - (u j0_fin * A_2_Γ + u j1_fin * (A_1_Γ - P.coeff 2 * A_2_Γ)) * S_2_V =
      u j1_fin ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin := by
    dsimp [A_2_Γ, A_1_Γ, T_2_V, S_2_V, T_1_V, S_1_V, N_P]; ring
  have hWG_P2 : W_Γ + P.coeff 2 * V_Γ =
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i1_fin -
        u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin := by
    dsimp [W_Γ, V_Γ]; ring
  have hUG_P1 : U_Γ + P.coeff 1 * V_Γ =
      P.coeff 0 * u j0_fin * u j1_fin * v i2_fin -
        P.coeff 0 * u j1_fin ^ 2 * v i1_fin +
        (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * v i0_fin := by
    dsimp [U_Γ, V_Γ]; ring
  have hNG_T2V : N_Γ * T_2_V =
      (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * A_2_Γ +
        u j0_fin ^ 2 * A_1_Γ - u j0_fin * u j1_fin * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]; ring
  have hNG_S1V : N_Γ * S_1_V =
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_2_Γ +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_1_Γ -
        u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]; ring
  have hNG_T1V : N_Γ * T_1_V =
      - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_2_Γ +
        u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_1_Γ +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]; ring
  have hNG_S0V : N_Γ * S_0_V =
      P.coeff 0 * u j0_fin * u j1_fin * A_2_Γ -
        P.coeff 0 * u j1_fin ^ 2 * A_1_Γ +
        (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]; ring
  exact ⟨hS2d_rk, hT2d, hS1d, hT1d, hS0d, hT0d, hT2d_eval, hT1d_eval, hT0d_eval,
    hb2_km, hb1_km, hb0_km, hcr_dual_2, hcr_dual_1, hcr_dual_0, hcr_dual_quad,
    hSG_AG_2, hSG_AG_1, hSG_AG_0, hAG_SG_W, hAG_SG_U, hNP_AG, hA2_S2V_v2,
    hWG_P2, hUG_P1, hNG_T2V, hNG_S1V, hNG_T1V, hNG_S0V⟩

set_option maxHeartbeats 800000 in
/-- **Universal `(S_Γ, A_Γ)` Bilinear Orthogonality and Full `m_Γ`-Quadratic Dual Adjugate System (`g = 3`)**:
Under the hypotheses of `cubic_codim_one_cofactor_m_gamma_r_gamma_system`:
1. Universal `(u, v)`-orthogonality and norm-trace identities between `(V_Γ, W_Γ, U_Γ)` and `(A_{0,Γ}, A_{1,Γ}, A_{2,Γ})`:
   `U_Γ * A_{2,Γ} + W_Γ * (A_{1,Γ} - P.coeff 2 * A_{2,Γ}) + V_Γ * A_{0,Γ} = 0`,
   `- P.coeff 0 * V_Γ * A_{2,Γ} + U_Γ * Ã_{1,Γ} + W_Γ * Ã_{0,Γ} = 0`,
   `(U_Γ + P.coeff 1 * V_Γ) * A_{0,Γ} - P.coeff 0 * V_Γ * A_{1,Γ} - P.coeff 0 * W_Γ * A_{2,Γ} = N_Γ * N_P(v)`,
   `- P.coeff 0 * V_Γ * A_{1,Γ} + U_Γ * (A_{0,Γ} - P.coeff 1 * A_{2,Γ}) - W_Γ * (P.coeff 1 * (A_{1,Γ} - P.coeff 2 * A_{2,Γ}) + P.coeff 0 * A_{2,Γ}) = N_Γ * N_P(v)`.
2. `d`-canceled dual evaluation equations in terms of `(r_Γ, A_{i,Γ}, m)`:
   `r_Γ * (T_{2,dual} - S_{2,dual} * N) = - A_{2,Γ} * m`,
   `r_Γ * (T_{1,dual} - S_{1,dual} * N) = - A_{1,Γ} * m`,
   `r_Γ * (T_{0,dual} - S_{0,dual} * N) = - A_{0,Γ} * m`.
3. Explicit quadratic expansions in `m_Γ` of all six dual adjugate coordinates:
   `r_Γ ^ 2 * u_1 ^ 2 * S_{2,dual} = r_Γ ^ 2 * S_{2,V} - r_Γ * (2 * u_0 * A_{2,Γ} - u_1 * A_{1,Γ}) * m_Γ + N_Γ * A_{2,Γ} * m_Γ ^ 2`,
   `r_Γ ^ 2 * u_1 ^ 2 * T_{2,dual} = r_Γ ^ 2 * T_{2,V} - r_Γ * (2 * u_0 * (A_{1,Γ} - P.coeff 2 * A_{2,Γ}) - u_1 * (A_{0,Γ} - P.coeff 1 * A_{2,Γ})) * m_Γ + N_Γ * (A_{1,Γ} - P.coeff 2 * A_{2,Γ}) * m_Γ ^ 2`,
   `r_Γ ^ 2 * u_1 ^ 2 * S_{1,dual} = r_Γ ^ 2 * S_{1,V} - r_Γ * (2 * u_0 * A_{1,Γ} - u_1 * (A_{0,Γ} + P.coeff 2 * A_{1,Γ} - P.coeff 1 * A_{2,Γ})) * m_Γ + N_Γ * A_{1,Γ} * m_Γ ^ 2`,
   `r_Γ ^ 2 * u_1 ^ 2 * T_{1,dual} = r_Γ ^ 2 * T_{1,V} - r_Γ * (2 * u_0 * (A_{0,Γ} - P.coeff 1 * A_{2,Γ}) - u_1 * (P.coeff 2 * A_{0,Γ} - P.coeff 1 * A_{1,Γ} - P.coeff 0 * A_{2,Γ})) * m_Γ + N_Γ * (A_{0,Γ} - P.coeff 1 * A_{2,Γ}) * m_Γ ^ 2`,
   `r_Γ ^ 2 * u_1 ^ 2 * S_{0,dual} = r_Γ ^ 2 * S_{0,V} - r_Γ * (2 * u_0 * A_{0,Γ} - u_1 * (P.coeff 2 * A_{0,Γ} - P.coeff 0 * A_{2,Γ})) * m_Γ + N_Γ * A_{0,Γ} * m_Γ ^ 2`,
   `r_Γ ^ 2 * u_1 ^ 2 * T_{0,dual} = r_Γ ^ 2 * T_{0,V} + P.coeff 0 * r_Γ * (2 * u_0 * A_{2,Γ} - u_1 * A_{1,Γ}) * m_Γ - P.coeff 0 * N_Γ * A_{2,Γ} * m_Γ ^ 2`. -/
lemma cubic_codim_one_dual_adjugate_m_gamma_quadratic_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let S_1_dual : ℤ := T_2_dual + P.coeff 2 * S_2_dual
    let T_1_dual : ℤ := b i0_fin * (b i0_fin - P.coeff 1 * b i2_fin - P.coeff 2 * (b i1_fin - P.coeff 2 * b i2_fin)) -
      b i2_fin * (- P.coeff 0 * (b i1_fin - P.coeff 2 * b i2_fin))
    let S_0_dual : ℤ := T_1_dual + P.coeff 1 * S_2_dual
    let T_0_dual : ℤ := - P.coeff 0 * S_2_dual
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let Ã_1_Γ : ℤ := A_1_Γ - P.coeff 2 * A_2_Γ
    let Ã_0_Γ : ℤ := A_0_Γ - P.coeff 1 * A_2_Γ - P.coeff 2 * (A_1_Γ - P.coeff 2 * A_2_Γ)
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ →
    N_Γ = (d : ℤ) * r_Γ →
    N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m →
    a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k →
    U_Γ * A_2_Γ + W_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) + V_Γ * A_0_Γ = 0 ∧
    - P.coeff 0 * V_Γ * A_2_Γ + U_Γ * Ã_1_Γ + W_Γ * Ã_0_Γ = 0 ∧
    (U_Γ + P.coeff 1 * V_Γ) * A_0_Γ - P.coeff 0 * V_Γ * A_1_Γ - P.coeff 0 * W_Γ * A_2_Γ =
      N_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) ∧
    - P.coeff 0 * V_Γ * A_1_Γ + U_Γ * (A_0_Γ - P.coeff 1 * A_2_Γ) -
      W_Γ * (P.coeff 1 * (A_1_Γ - P.coeff 2 * A_2_Γ) + P.coeff 0 * A_2_Γ) =
      N_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) ∧
    r_Γ * (T_2_dual - S_2_dual * N) = - A_2_Γ * m ∧
    r_Γ * (T_1_dual - S_1_dual * N) = - A_1_Γ * m ∧
    r_Γ * (T_0_dual - S_0_dual * N) = - A_0_Γ * m ∧
    r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual =
      r_Γ ^ 2 * S_2_V - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ +
        N_Γ * A_2_Γ * m_Γ ^ 2 ∧
    r_Γ ^ 2 * u j1_fin ^ 2 * T_2_dual =
      r_Γ ^ 2 * T_2_V -
        r_Γ * (2 * u j0_fin * (A_1_Γ - P.coeff 2 * A_2_Γ) - u j1_fin * (A_0_Γ - P.coeff 1 * A_2_Γ)) * m_Γ +
        N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) * m_Γ ^ 2 ∧
    r_Γ ^ 2 * u j1_fin ^ 2 * S_1_dual =
      r_Γ ^ 2 * S_1_V -
        r_Γ * (2 * u j0_fin * A_1_Γ - u j1_fin * (A_0_Γ + P.coeff 2 * A_1_Γ - P.coeff 1 * A_2_Γ)) * m_Γ +
        N_Γ * A_1_Γ * m_Γ ^ 2 ∧
    r_Γ ^ 2 * u j1_fin ^ 2 * T_1_dual =
      r_Γ ^ 2 * T_1_V -
        r_Γ * (2 * u j0_fin * (A_0_Γ - P.coeff 1 * A_2_Γ) -
          u j1_fin * (P.coeff 2 * A_0_Γ - P.coeff 1 * A_1_Γ - P.coeff 0 * A_2_Γ)) * m_Γ +
        N_Γ * (A_0_Γ - P.coeff 1 * A_2_Γ) * m_Γ ^ 2 ∧
    r_Γ ^ 2 * u j1_fin ^ 2 * S_0_dual =
      r_Γ ^ 2 * S_0_V -
        r_Γ * (2 * u j0_fin * A_0_Γ - u j1_fin * (P.coeff 2 * A_0_Γ - P.coeff 0 * A_2_Γ)) * m_Γ +
        N_Γ * A_0_Γ * m_Γ ^ 2 ∧
    r_Γ ^ 2 * u j1_fin ^ 2 * T_0_dual =
      r_Γ ^ 2 * T_0_V + P.coeff 0 * r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ -
        P.coeff 0 * N_Γ * A_2_Γ * m_Γ ^ 2 := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin
    S_2_dual T_2_dual S_1_dual T_1_dual S_0_dual T_0_dual
    S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ Ã_1_Γ Ã_0_Γ
    N_P N_Γ V_Γ W_Γ U_Γ hnorm_x hdb hm_Γ hr_Γ hm hk
  have h1 : U_Γ * A_2_Γ + W_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) + V_Γ * A_0_Γ = 0 := by
    dsimp [U_Γ, W_Γ, V_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]; ring
  have h2 : - P.coeff 0 * V_Γ * A_2_Γ + U_Γ * Ã_1_Γ + W_Γ * Ã_0_Γ = 0 := by
    dsimp [U_Γ, W_Γ, V_Γ, Ã_1_Γ, Ã_0_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]; ring
  have h3 : (U_Γ + P.coeff 1 * V_Γ) * A_0_Γ - P.coeff 0 * V_Γ * A_1_Γ - P.coeff 0 * W_Γ * A_2_Γ =
      N_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
    dsimp [U_Γ, W_Γ, V_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V, N_Γ, N_P]; ring
  have h4 : - P.coeff 0 * V_Γ * A_1_Γ + U_Γ * (A_0_Γ - P.coeff 1 * A_2_Γ) -
      W_Γ * (P.coeff 1 * (A_1_Γ - P.coeff 2 * A_2_Γ) + P.coeff 0 * A_2_Γ) =
      N_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
    dsimp [U_Γ, W_Γ, V_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V, N_Γ, N_P]; ring
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hA2_a2 : A_2_Γ = r * r_Γ * a i2_fin := hcof.2.2.1
  have hA1_a1 : A_1_Γ = r * r_Γ * a i1_fin := hcof.2.2.2.1
  have hA0_a0 : A_0_Γ = r * r_Γ * a i0_fin := hcof.2.2.2.2.1
  have hfull := cubic_codim_one_full_dual_adjugate_and_cross_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hT2d_eval : T_2_dual - S_2_dual * N = - r * m * a i2_fin := hfull.2.2.2.2.2.2.1
  have hT1d_eval : T_1_dual - S_1_dual * N = - r * m * a i1_fin := hfull.2.2.2.2.2.2.2.1
  have hT0d_eval : T_0_dual - S_0_dual * N = - r * m * a i0_fin := hfull.2.2.2.2.2.2.2.2.1
  have h5 : r_Γ * (T_2_dual - S_2_dual * N) = - A_2_Γ * m := by
    linear_combination r_Γ * hT2d_eval + m * hA2_a2
  have h6 : r_Γ * (T_1_dual - S_1_dual * N) = - A_1_Γ * m := by
    linear_combination r_Γ * hT1d_eval + m * hA1_a1
  have h7 : r_Γ * (T_0_dual - S_0_dual * N) = - A_0_Γ * m := by
    linear_combination r_Γ * hT0d_eval + m * hA0_a0
  have hpelim := cubic_codim_one_m_gamma_polynomial_elimination
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have h8 : r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual =
      r_Γ ^ 2 * S_2_V - r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ +
        N_Γ * A_2_Γ * m_Γ ^ 2 := hpelim.2.2.2.2.2.2.1
  have hdual_q := cubic_codim_one_cross_product_and_quadratic_duality
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hb2_rec : u j1_fin * r_Γ * b i2_fin = r_Γ * v i2_fin - m_Γ * V_Γ :=
    hdual_q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb1_rec : u j1_fin * r_Γ * b i1_fin = r_Γ * v i1_fin - m_Γ * (W_Γ + P.coeff 2 * V_Γ) :=
    hdual_q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0_rec : u j1_fin * r_Γ * b i0_fin = r_Γ * v i0_fin - m_Γ * (U_Γ + P.coeff 1 * V_Γ) :=
    hdual_q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h9 : r_Γ ^ 2 * u j1_fin ^ 2 * T_2_dual =
      r_Γ ^ 2 * T_2_V -
        r_Γ * (2 * u j0_fin * (A_1_Γ - P.coeff 2 * A_2_Γ) - u j1_fin * (A_0_Γ - P.coeff 1 * A_2_Γ)) * m_Γ +
        N_Γ * (A_1_Γ - P.coeff 2 * A_2_Γ) * m_Γ ^ 2 := by
    have hT2_scale : r_Γ ^ 2 * u j1_fin ^ 2 * T_2_dual =
        (u j1_fin * r_Γ * b i0_fin) * ((u j1_fin * r_Γ * b i2_fin) * P.coeff 2 - (u j1_fin * r_Γ * b i1_fin)) -
        P.coeff 0 * (u j1_fin * r_Γ * b i2_fin) ^ 2 := by
      dsimp [T_2_dual]; ring
    rw [hT2_scale, hb0_rec, hb1_rec, hb2_rec]
    dsimp [V_Γ, W_Γ, U_Γ, N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]
    ring
  have h10 : r_Γ ^ 2 * u j1_fin ^ 2 * S_1_dual =
      r_Γ ^ 2 * S_1_V -
        r_Γ * (2 * u j0_fin * A_1_Γ - u j1_fin * (A_0_Γ + P.coeff 2 * A_1_Γ - P.coeff 1 * A_2_Γ)) * m_Γ +
        N_Γ * A_1_Γ * m_Γ ^ 2 := by
    have hS1_def : r_Γ ^ 2 * u j1_fin ^ 2 * S_1_dual =
        r_Γ ^ 2 * u j1_fin ^ 2 * T_2_dual + P.coeff 2 * (r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual) := by
      dsimp [S_1_dual]; ring
    have hS1V_def : S_1_V = T_2_V + P.coeff 2 * S_2_V := rfl
    rw [hS1_def, h9, h8, hS1V_def]
    ring
  have h11 : r_Γ ^ 2 * u j1_fin ^ 2 * T_1_dual =
      r_Γ ^ 2 * T_1_V -
        r_Γ * (2 * u j0_fin * (A_0_Γ - P.coeff 1 * A_2_Γ) -
          u j1_fin * (P.coeff 2 * A_0_Γ - P.coeff 1 * A_1_Γ - P.coeff 0 * A_2_Γ)) * m_Γ +
        N_Γ * (A_0_Γ - P.coeff 1 * A_2_Γ) * m_Γ ^ 2 := by
    have hT1_scale : r_Γ ^ 2 * u j1_fin ^ 2 * T_1_dual =
        (u j1_fin * r_Γ * b i0_fin) *
          ((u j1_fin * r_Γ * b i0_fin) - P.coeff 1 * (u j1_fin * r_Γ * b i2_fin) -
            P.coeff 2 * ((u j1_fin * r_Γ * b i1_fin) - P.coeff 2 * (u j1_fin * r_Γ * b i2_fin))) -
        (u j1_fin * r_Γ * b i2_fin) *
          (- P.coeff 0 * ((u j1_fin * r_Γ * b i1_fin) - P.coeff 2 * (u j1_fin * r_Γ * b i2_fin))) := by
      dsimp [T_1_dual]; ring
    rw [hT1_scale, hb0_rec, hb1_rec, hb2_rec]
    dsimp [V_Γ, W_Γ, U_Γ, N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, T_2_V, S_2_V, T_1_V, S_1_V, T_0_V, S_0_V]
    ring
  have h12 : r_Γ ^ 2 * u j1_fin ^ 2 * S_0_dual =
      r_Γ ^ 2 * S_0_V -
        r_Γ * (2 * u j0_fin * A_0_Γ - u j1_fin * (P.coeff 2 * A_0_Γ - P.coeff 0 * A_2_Γ)) * m_Γ +
        N_Γ * A_0_Γ * m_Γ ^ 2 := by
    have hS0_def : r_Γ ^ 2 * u j1_fin ^ 2 * S_0_dual =
        r_Γ ^ 2 * u j1_fin ^ 2 * T_1_dual + P.coeff 1 * (r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual) := by
      dsimp [S_0_dual]; ring
    have hS0V_def : S_0_V = T_1_V + P.coeff 1 * S_2_V := rfl
    rw [hS0_def, h11, h8, hS0V_def]
    ring
  have h13 : r_Γ ^ 2 * u j1_fin ^ 2 * T_0_dual =
      r_Γ ^ 2 * T_0_V + P.coeff 0 * r_Γ * (2 * u j0_fin * A_2_Γ - u j1_fin * A_1_Γ) * m_Γ -
        P.coeff 0 * N_Γ * A_2_Γ * m_Γ ^ 2 := by
    have hT0_def : r_Γ ^ 2 * u j1_fin ^ 2 * T_0_dual = - P.coeff 0 * (r_Γ ^ 2 * u j1_fin ^ 2 * S_2_dual) := by
      dsimp [T_0_dual]; ring
    have hT0V_def : T_0_V = - P.coeff 0 * S_2_V := rfl
    rw [hT0_def, h8, hT0V_def]
    ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

set_option maxHeartbeats 800000 in
/-- **Direct `a, d, N, r`-Free Cross Products `S_{dual} × A_Γ = N_P(v) * bt` and `(S_{2,dual}, m)` Reconstruction (`g = 3`)**:
Under the hypotheses of `cubic_codim_one_cofactor_m_gamma_r_gamma_system`:
1. `a, d, N, r, r_Γ, m_Γ`-free 3D cross products between `(S_{0,dual}, S_{1,dual}, S_{2,dual})` and `(A_{0,Γ}, A_{1,Γ}, A_{2,Γ})`:
   `S_{1,dual} * A_{2,Γ} - S_{2,dual} * A_{1,Γ} = N_P(v) * bt_2`,
   `S_{2,dual} * A_{0,Γ} - S_{0,dual} * A_{2,Γ} = N_P(v) * bt_1`,
   `S_{0,dual} * A_{1,Γ} - S_{1,dual} * A_{0,Γ} = N_P(v) * bt_0`,
   `(S_{2,dual} * A_{0,Γ} - S_{0,dual} * A_{2,Γ}) ^ 2 - (S_{1,dual} * A_{2,Γ} - S_{2,dual} * A_{1,Γ}) * (S_{0,dual} * A_{1,Γ} - S_{1,dual} * A_{0,Γ}) = N_P(v) ^ 2 * S_{2,dual}`.
2. Universal `(u, v)`-cross products `(S_{0,V}, S_{1,V}, S_{2,V}) × A_Γ = u_1 * N_P(v) * vt`:
   `S_{1,V} * A_{2,Γ} - S_{2,V} * A_{1,Γ} = u_1 * N_P(v) * v_2`,
   `S_{2,V} * A_{0,Γ} - S_{0,V} * A_{2,Γ} = u_1 * N_P(v) * (v_1 - P.coeff 2 * v_2)`,
   `S_{0,V} * A_{1,Γ} - S_{1,V} * A_{0,Γ} = u_1 * N_P(v) * (v_0 - P.coeff 1 * v_2 - P.coeff 2 * (v_1 - P.coeff 2 * v_2))`.
3. `a, d, r`-free `(S_{2,dual}, m)`-reconstruction of `N_P(v) * r_Γ * bt`:
   `N_P(v) * r_Γ * bt_2 = r_Γ * ((N + P.coeff 2) * A_{2,Γ} - A_{1,Γ}) * S_{2,dual} - A_{2,Γ} ^ 2 * m`,
   `N_P(v) * r_Γ * bt_1 = r_Γ * (A_{0,Γ} - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * A_{2,Γ}) * S_{2,dual} + A_{2,Γ} * (A_{2,Γ} * N + A_{1,Γ}) * m`,
   `N_P(v) * r_Γ * bt_0 = r_Γ * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * A_{1,Γ} - (N + P.coeff 2) * A_{0,Γ}) * S_{2,dual} + (A_{0,Γ} * A_{2,Γ} - A_{1,Γ} * (A_{2,Γ} * N + A_{1,Γ})) * m`. -/
lemma cubic_codim_one_agamma_dual_cross_and_km_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let bt_2 : ℤ := b i2_fin
    let bt_1 : ℤ := b i1_fin - P.coeff 2 * b i2_fin
    let bt_0 : ℤ := b i0_fin - P.coeff 1 * b i2_fin - P.coeff 2 * (b i1_fin - P.coeff 2 * b i2_fin)
    let S_2_dual : ℤ := b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)
    let T_2_dual : ℤ := b i0_fin * (b i2_fin * P.coeff 2 - b i1_fin) -
      P.coeff 0 * b i2_fin ^ 2
    let S_1_dual : ℤ := T_2_dual + P.coeff 2 * S_2_dual
    let T_1_dual : ℤ := b i0_fin * (b i0_fin - P.coeff 1 * b i2_fin - P.coeff 2 * (b i1_fin - P.coeff 2 * b i2_fin)) -
      b i2_fin * (- P.coeff 0 * (b i1_fin - P.coeff 2 * b i2_fin))
    let S_0_dual : ℤ := T_1_dual + P.coeff 1 * S_2_dual
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 -
      P.coeff 0 * u1 ^ 3 + P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 -
      P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 + P.coeff 0 ^ 2 * u2 ^ 3
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ →
    N_Γ = (d : ℤ) * r_Γ →
    N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m →
    a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k →
    S_1_dual * A_2_Γ - S_2_dual * A_1_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * bt_2 ∧
    S_2_dual * A_0_Γ - S_0_dual * A_2_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * bt_1 ∧
    S_0_dual * A_1_Γ - S_1_dual * A_0_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * bt_0 ∧
    (S_2_dual * A_0_Γ - S_0_dual * A_2_Γ) ^ 2 -
      (S_1_dual * A_2_Γ - S_2_dual * A_1_Γ) * (S_0_dual * A_1_Γ - S_1_dual * A_0_Γ) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * S_2_dual ∧
    S_1_V * A_2_Γ - S_2_V * A_1_Γ = u j1_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin ∧
    S_2_V * A_0_Γ - S_0_V * A_2_Γ =
      u j1_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (v i1_fin - P.coeff 2 * v i2_fin) ∧
    S_0_V * A_1_Γ - S_1_V * A_0_Γ =
      u j1_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) *
        (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * r_Γ * bt_2 =
      r_Γ * ((N + P.coeff 2) * A_2_Γ - A_1_Γ) * S_2_dual - A_2_Γ ^ 2 * m ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * r_Γ * bt_1 =
      r_Γ * (A_0_Γ - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * A_2_Γ) * S_2_dual +
        A_2_Γ * (A_2_Γ * N + A_1_Γ) * m ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * r_Γ * bt_0 =
      r_Γ * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * A_1_Γ - (N + P.coeff 2) * A_0_Γ) * S_2_dual +
        (A_0_Γ * A_2_Γ - A_1_Γ * (A_2_Γ * N + A_1_Γ)) * m := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin
    bt_2 bt_1 bt_0 S_2_dual T_2_dual S_1_dual T_1_dual S_0_dual
    S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ
    N_P N_Γ hnorm_x hdb hm_Γ hr_Γ hm hk
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hNPv_rG : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := hcof.1
  have hA2_a2 : A_2_Γ = r * r_Γ * a i2_fin := hcof.2.2.1
  have hA1_a1 : A_1_Γ = r * r_Γ * a i1_fin := hcof.2.2.2.1
  have hA0_a0 : A_0_Γ = r * r_Γ * a i0_fin := hcof.2.2.2.2.1
  have hfull := cubic_codim_one_full_dual_adjugate_and_cross_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hS2d_rk : S_2_dual = r * k := hfull.1
  have hb2_km : bt_2 = ((N + P.coeff 2) * a i2_fin - a i1_fin) * k - a i2_fin ^ 2 * m :=
    hfull.2.2.2.2.2.2.2.2.2.1
  have hb1_km : bt_1 = (a i0_fin - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i2_fin) * k +
      a i2_fin * (a i2_fin * N + a i1_fin) * m :=
    hfull.2.2.2.2.2.2.2.2.2.2.1
  have hb0_km : bt_0 = ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * a i1_fin - (N + P.coeff 2) * a i0_fin) * k +
      (a i0_fin * a i2_fin - a i1_fin * (a i2_fin * N + a i1_fin)) * m :=
    hfull.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_dual_2 : S_1_dual * a i2_fin - S_2_dual * a i1_fin = r * bt_2 :=
    hfull.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_dual_1 : S_2_dual * a i0_fin - S_0_dual * a i2_fin = r * bt_1 :=
    hfull.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_dual_0 : S_0_dual * a i1_fin - S_1_dual * a i0_fin = r * bt_0 :=
    hfull.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcr_dual_quad : (S_2_dual * a i0_fin - S_0_dual * a i2_fin) ^ 2 -
      (S_1_dual * a i2_fin - S_2_dual * a i1_fin) * (S_0_dual * a i1_fin - S_1_dual * a i0_fin) =
      r ^ 2 * S_2_dual :=
    hfull.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : S_1_dual * A_2_Γ - S_2_dual * A_1_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * bt_2 := by
    linear_combination r * r_Γ * hcr_dual_2 + S_1_dual * hA2_a2 - S_2_dual * hA1_a1 - bt_2 * hNPv_rG
  have h2 : S_2_dual * A_0_Γ - S_0_dual * A_2_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * bt_1 := by
    linear_combination r * r_Γ * hcr_dual_1 + S_2_dual * hA0_a0 - S_0_dual * hA2_a2 - bt_1 * hNPv_rG
  have h3 : S_0_dual * A_1_Γ - S_1_dual * A_0_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) * bt_0 := by
    linear_combination r * r_Γ * hcr_dual_0 + S_0_dual * hA1_a1 - S_1_dual * hA0_a0 - bt_0 * hNPv_rG
  have h4 : (S_2_dual * A_0_Γ - S_0_dual * A_2_Γ) ^ 2 -
      (S_1_dual * A_2_Γ - S_2_dual * A_1_Γ) * (S_0_dual * A_1_Γ - S_1_dual * A_0_Γ) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * S_2_dual := by
    have hS2d_bt : S_2_dual = bt_1 ^ 2 - bt_2 * bt_0 := by dsimp [S_2_dual, bt_2, bt_1, bt_0]; ring
    rw [h1, h2, h3, hS2d_bt]; ring
  have h5 : S_1_V * A_2_Γ - S_2_V * A_1_Γ = u j1_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin := by
    dsimp [A_2_Γ, A_1_Γ, S_1_V, T_2_V, S_2_V, T_1_V, N_P]; ring
  have h6 : S_2_V * A_0_Γ - S_0_V * A_2_Γ =
      u j1_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (v i1_fin - P.coeff 2 * v i2_fin) := by
    dsimp [A_2_Γ, A_0_Γ, S_0_V, T_0_V, T_2_V, S_2_V, T_1_V, N_P]; ring
  have h7 : S_0_V * A_1_Γ - S_1_V * A_0_Γ =
      u j1_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) *
        (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) := by
    dsimp [A_1_Γ, A_0_Γ, S_1_V, S_0_V, T_0_V, T_2_V, S_2_V, T_1_V, N_P]; ring
  have h8 : N_P (v i0_fin) (v i1_fin) (v i2_fin) * r_Γ * bt_2 =
      r_Γ * ((N + P.coeff 2) * A_2_Γ - A_1_Γ) * S_2_dual - A_2_Γ ^ 2 * m := by
    rw [hNPv_rG, hA2_a2, hA1_a1, hS2d_rk, hb2_km]; ring
  have h9 : N_P (v i0_fin) (v i1_fin) (v i2_fin) * r_Γ * bt_1 =
      r_Γ * (A_0_Γ - (N ^ 2 + P.coeff 2 * N + P.coeff 1) * A_2_Γ) * S_2_dual +
        A_2_Γ * (A_2_Γ * N + A_1_Γ) * m := by
    rw [hNPv_rG, hA2_a2, hA1_a1, hA0_a0, hS2d_rk, hb1_km]; ring
  have h10 : N_P (v i0_fin) (v i1_fin) (v i2_fin) * r_Γ * bt_0 =
      r_Γ * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * A_1_Γ - (N + P.coeff 2) * A_0_Γ) * S_2_dual +
        (A_0_Γ * A_2_Γ - A_1_Γ * (A_2_Γ * N + A_1_Γ)) * m := by
    rw [hNPv_rG, hA2_a2, hA1_a1, hA0_a0, hS2d_rk, hb0_km]; ring
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

set_option maxHeartbeats 800000 in
/-- **Master Existence Theorem for the Unscaled Cubic `(r, u, v, r_Γ, m_Γ)` Parametrization (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) with `IsDomain (AdjoinRoot P)`,
there exists a constant `C_P ≥ 1` (depending only on `P`) such that for every `d ≥ 1` and `N : ℤ`
with `(d : ℤ) ∣ P.eval N`, there exist scales `B₁, B₂ ≥ 1`, integer tuples `a, b, v : Fin P.natDegree → ℤ`
and `u : Fin (P.natDegree - 1) → ℤ`, integer cofactors `r, m_Γ, r_Γ, m, k : ℤ`, and quotient
polynomials `Q_AB, Q_AV : ℤ[X]` satisfying all hypotheses of the unscaled cubic elimination system
(`cubic_codim_one_cofactor_m_gamma_r_gamma_system`, `unique_of_cubic_codim_one_uv_and_m_gamma`,
`cubic_codim_one_m_gamma_polynomial_elimination`, `cubic_codim_one_full_dual_adjugate_and_cross_system`,
`cubic_codim_one_dual_adjugate_m_gamma_quadratic_system`, `cubic_codim_one_agamma_dual_cross_and_km_system`),
together with uniform bounds `1 ≤ r.natAbs ≤ C_P`, `1 ≤ r_Γ.natAbs ≤ C_P * B₂`, `(B₂ : ℤ) * |m_Γ| ≤ 1 + |N|`,
and unconditional non-vanishing `u j1_fin ≠ 0 ∧ m_Γ ≠ 0` whenever `(B₂ : ℤ) < |N|`. -/
theorem exists_cubic_codim_one_uv_m_gamma_parametrization
    {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B₁ B₂ : ℕ) (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
        (r m_Γ r_Γ m k : ℤ) (Q_AB Q_AV : ℤ[X]),
        let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
        let M := Algebra.leftMulMatrix pb.basis x
        let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
          P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
        1 ≤ B₁ ∧ B₁ ^ P.natDegree ≤ d ∧ d < (B₁ + 1) ^ P.natDegree ∧
        1 ≤ B₂ ∧ B₂ ^ (P.natDegree - 1) ≤ d ∧ d < (B₂ + 1) ^ (P.natDegree - 1) ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B₁ : ℤ)) ∧
        (∀ i, (B₁ : ℤ) * |b i| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∀ i j, |a i * b j| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∃ j, u j ≠ 0) ∧ (∀ j, |u j| ≤ (B₂ : ℤ)) ∧
        (∃ i, v i ≠ 0) ∧
        (∀ i, (B₁ : ℤ) * |v i| ≤ (C_P : ℤ) * (B₂ : ℤ)) ∧
        (∀ i, |v i| ^ (P.natDegree - 1) ≤ (C_P : ℤ) * (B₁ : ℤ)) ∧
        1 ≤ r.natAbs ∧ r.natAbs ≤ C_P ∧ r ≠ 0 ∧
        1 ≤ r_Γ.natAbs ∧ r_Γ.natAbs ≤ C_P * B₂ ∧ r_Γ ≠ 0 ∧ N_Γ ≠ 0 ∧
        (B₂ : ℤ) * |m_Γ| ≤ 1 + |N| ∧
        Algebra.norm ℤ x = (d : ℤ) * r ∧
        (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) ∧
        (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB ∧
        (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
          C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV ∧
        u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ ∧
        N_Γ = (d : ℤ) * r_Γ ∧
        N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m ∧
        a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k ∧
        (2 ≤ d → (B₂ : ℤ) < |N| → u j1_fin ≠ 0 ∧ u j0_fin + u j1_fin * N ≠ 0 ∧ m_Γ ≠ 0) := by
  intro pb hdim i0_fin i1_fin i2_fin j0_fin j1_fin
  have hdeg2 : 2 ≤ P.natDegree := by omega
  obtain ⟨C₁, hC₁_pos, h_full⟩ := exists_bounded_norm_cofactor hmonic (by omega)
  obtain ⟨C₂, hC₂_pos, h_codim⟩ := exists_codim_one_norm_cofactor hmonic hdeg2
  obtain ⟨C₃, hC₃_pos, h_adj⟩ := exists_adjugate_adjoinRoot_bound hmonic
  let C_mid : ℕ := P.natDegree * C₃ + C₁ + C₂
  let C_tot : ℕ := C_mid ^ (P.natDegree - 1) * 2 ^ (P.natDegree * (P.natDegree - 1))
  have hC_mid_pos : 1 ≤ C_mid := by dsimp [C_mid]; omega
  have hC_tot_pos : 1 ≤ C_tot :=
    Nat.mul_pos (Nat.one_le_pow _ _ hC_mid_pos) (Nat.one_le_pow _ _ (by omega))
  have hC_mid_le_tot : C_mid ≤ C_tot := by
    have h1 : C_mid ≤ C_mid ^ (P.natDegree - 1) := Nat.le_self_pow (by omega) C_mid
    have h2 : C_mid ^ (P.natDegree - 1) ≤ C_tot :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    exact le_trans h1 h2
  refine ⟨C_tot, hC_tot_pos, fun d hd N hPN ↦ ?_⟩
  have hd_ne0 : d ≠ 0 := by omega
  have hd_z_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne0
  obtain ⟨B₁, a, r', hB₁_pos, hB₁_le, hd_lt₁, ha_ne, ha_le, hr'_pos, hr'_le, ha_dvd, hr'_eq⟩ :=
    h_full d hd N hPN
  obtain ⟨B₂, u, d₂', hB₂_pos, hB₂_le, hd_lt₂, hu_ne, hu_le, hd₂'_pos, hd₂'_le, hu_dvd, hd₂'_eq⟩ :=
    h_codim d hd N hPN
  let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
  have hx_eq_root : x = ∑ i : Fin P.natDegree, a i • (AdjoinRoot.root P) ^ (i : ℕ) := by
    dsimp [x]
    have hgen : pb.gen = AdjoinRoot.root P := AdjoinRoot.powerBasis'_gen hmonic
    let e_dim : Fin pb.dim ≃ Fin P.natDegree := finCongr hdim
    rw [← Equiv.sum_comp e_dim (fun i ↦ a i • (AdjoinRoot.root P) ^ (i : ℕ))]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [pb.basis_eq_pow, hgen]; rfl
  let M := Algebra.leftMulMatrix pb.basis x
  let i₀ : Fin pb.dim := ⟨0, by omega⟩
  let i₁ : Fin pb.dim := ⟨1, by omega⟩
  have hd_dvd_norm : (d : ℤ) ∣ Algebra.norm ℤ x := by
    rw [hx_eq_root]
    exact dvd_norm_adjoinRoot_of_dvd_eval hmonic (by omega) d hd N a hPN ha_dvd
  let r : ℤ := Algebra.norm ℤ x / (d : ℤ)
  have hnorm_x : Algebra.norm ℤ x = (d : ℤ) * r := (Int.mul_ediv_cancel' hd_dvd_norm).symm
  have hr_abs : r.natAbs = r' := by
    have h1 : (Algebra.norm ℤ x).natAbs = d * r.natAbs := by
      rw [hnorm_x, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hx_eq_root] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.symm.trans hr'_eq)
  have hr_pos : 1 ≤ r.natAbs := hr_abs.symm ▸ hr'_pos
  have hr_le_tot : r.natAbs ≤ C_tot := by
    rw [hr_abs]
    have h1 : r' ≤ C_mid := by dsimp [C_mid]; omega
    exact le_trans h1 hC_mid_le_tot
  have hr_ne : r ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hcol_dvd : ∀ (i j : Fin pb.dim), (d : ℤ) ∣ (M.adjugate i j - M.adjugate i i₀ * N ^ (j : ℕ)) := by
    have h := dvd_adjugate_sub_mul_pow_of_dvd_eval hmonic (by omega) d hd N a hPN ha_dvd
    intro i j
    have hij := h i j
    change (d : ℤ) ∣ ((Algebra.leftMulMatrix pb.basis (∑ k : Fin P.natDegree, a k • AdjoinRoot.root P ^ (k : ℕ))).adjugate i j -
      (Algebra.leftMulMatrix pb.basis (∑ k : Fin P.natDegree, a k • AdjoinRoot.root P ^ (k : ℕ))).adjugate i i₀ * N ^ (j : ℕ)) at hij
    rwa [← hx_eq_root] at hij
  have hcol1 : ∀ i : Fin P.natDegree, (d : ℤ) ∣ (M.adjugate ⟨(i : ℕ), by omega⟩ i₁ - M.adjugate ⟨(i : ℕ), by omega⟩ i₀ * N) := by
    intro i
    have h1 := hcol_dvd ⟨(i : ℕ), by omega⟩ i₁
    rwa [pow_one] at h1
  let b : Fin P.natDegree → ℤ := fun i ↦
    (M.adjugate ⟨(i : ℕ), by omega⟩ i₁ - M.adjugate ⟨(i : ℕ), by omega⟩ i₀ * N) / (d : ℤ)
  have hdb_fin : ∀ i : Fin P.natDegree,
      (d : ℤ) * b i = M.adjugate ⟨(i : ℕ), by omega⟩ i₁ - M.adjugate ⟨(i : ℕ), by omega⟩ i₀ * N :=
    fun i ↦ Int.mul_ediv_cancel' (hcol1 i)
  have hdb : ∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i i₁ - M.adjugate i i₀ * N := by
    intro i
    rw [mul_comm]
    exact hdb_fin (i.cast hdim)
  have hadj_le : ∀ (i : Fin P.natDegree) (j : Fin pb.dim),
      |M.adjugate ⟨(i : ℕ), by omega⟩ j| ≤ (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) := by
    intro i j
    have h := h_adj (B₁ : ℤ) (by positivity) a ha_le i j
    change |(Algebra.leftMulMatrix pb.basis (∑ k : Fin P.natDegree, a k • AdjoinRoot.root P ^ (k : ℕ))).adjugate ⟨(i : ℕ), _⟩ j| ≤ _ at h
    rwa [← hx_eq_root] at h
  have hb_bound_mid : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |b i| ≤ (C_mid : ℤ) * (1 + |N|) := by
    intro i
    have hadj1 := hadj_le i i₁
    have hadj0 := hadj_le i i₀
    have hdb_abs : (d : ℤ) * |b i| ≤ (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (1 + |N|) := by
      have h1 : |(d : ℤ) * b i| = (d : ℤ) * |b i| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      rw [← h1, hdb_fin i]
      calc |M.adjugate ⟨(i : ℕ), by omega⟩ i₁ - M.adjugate ⟨(i : ℕ), by omega⟩ i₀ * N|
        _ ≤ |M.adjugate ⟨(i : ℕ), by omega⟩ i₁| + |M.adjugate ⟨(i : ℕ), by omega⟩ i₀ * N| := abs_sub _ _
        _ = |M.adjugate ⟨(i : ℕ), by omega⟩ i₁| + |M.adjugate ⟨(i : ℕ), by omega⟩ i₀| * |N| := by rw [abs_mul]
        _ ≤ (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) +
            ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1)) * |N| := by gcongr
        _ = (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (1 + |N|) := by ring
    have hpow_eq : (B₁ : ℤ) ^ P.natDegree = (B₁ : ℤ) ^ (P.natDegree - 1) * (B₁ : ℤ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hB₁_le' : (B₁ : ℤ) ^ P.natDegree ≤ (d : ℤ) := by exact_mod_cast hB₁_le
    have hB_pow : (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |b i|) ≤
        (B₁ : ℤ) ^ (P.natDegree - 1) * ((C₃ : ℤ) * (1 + |N|)) := by
      calc (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |b i|)
        _ = (B₁ : ℤ) ^ P.natDegree * |b i| := by rw [hpow_eq, mul_assoc]
        _ ≤ (d : ℤ) * |b i| := mul_le_mul_of_nonneg_right hB₁_le' (abs_nonneg _)
        _ ≤ (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (1 + |N|) := hdb_abs
        _ = (B₁ : ℤ) ^ (P.natDegree - 1) * ((C₃ : ℤ) * (1 + |N|)) := by ring
    have hB_pow_pos : (0 : ℤ) < (B₁ : ℤ) ^ (P.natDegree - 1) := by positivity
    have hle_C3 : (B₁ : ℤ) * |b i| ≤ (C₃ : ℤ) * (1 + |N|) :=
      le_of_mul_le_mul_left hB_pow hB_pow_pos
    have hC₃_le : C₃ ≤ P.natDegree * C₃ := Nat.le_mul_of_pos_left _ (by omega)
    refine hle_C3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by dsimp [C_mid]; omega : C₃ ≤ C_mid)
  have hb_bound_tot : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |b i| ≤ (C_tot : ℤ) * (1 + |N|) :=
    fun i ↦ (hb_bound_mid i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC_mid_le_tot) (by positivity))
  have hab_bound : ∀ i j : Fin P.natDegree, |a i * b j| ≤ (C_tot : ℤ) * (1 + |N|) := by
    intro i j
    have hB₁_zpos : (0 : ℤ) < (B₁ : ℤ) := by positivity
    have h_mul : (B₁ : ℤ) * |a i * b j| ≤ (B₁ : ℤ) * ((C_tot : ℤ) * (1 + |N|)) := by
      rw [abs_mul, ← mul_assoc, mul_comm (B₁ : ℤ) |a i|, mul_assoc]
      exact mul_le_mul (ha_le i) (hb_bound_tot j) (by positivity) (by positivity)
    exact le_of_mul_le_mul_left h_mul hB₁_zpos
  let S_vec : Fin P.natDegree → ℤ := fun i ↦
    ∑ j : Fin (P.natDegree - 1), u j * M.adjugate ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩
  have h_dvd_S : ∀ i : Fin P.natDegree, (d : ℤ) ∣ S_vec i := by
    intro i
    have h_split : S_vec i = (∑ j : Fin (P.natDegree - 1),
        u j * (M.adjugate ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩ -
          M.adjugate ⟨(i : ℕ), by omega⟩ i₀ * N ^ (j : ℕ))) +
        M.adjugate ⟨(i : ℕ), by omega⟩ i₀ * (∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) := by
      dsimp [S_vec]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [h_split]
    refine dvd_add ?_ (dvd_mul_of_dvd_right hu_dvd _)
    refine Finset.dvd_sum (fun j _ ↦ dvd_mul_of_dvd_right ?_ _)
    exact hcol_dvd ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩
  let v : Fin P.natDegree → ℤ := fun i ↦ S_vec i / (d : ℤ)
  have hdv : ∀ i : Fin P.natDegree, (d : ℤ) * v i = S_vec i :=
    fun i ↦ Int.mul_ediv_cancel' (h_dvd_S i)
  have hS_le : ∀ i : Fin P.natDegree,
      |S_vec i| ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := by
    intro i
    dsimp [S_vec]
    calc |∑ j : Fin (P.natDegree - 1), u j * M.adjugate ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩|
        ≤ ∑ j : Fin (P.natDegree - 1), |u j * M.adjugate ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (P.natDegree - 1), (B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1)) := by
          refine Finset.sum_le_sum (fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul (hu_le j) (hadj_le i _) (abs_nonneg _) (by positivity)
      _ = ((P.natDegree - 1 : ℕ) : ℤ) * ((B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1))) := by
          simp [Finset.sum_const]
      _ ≤ (P.natDegree : ℤ) * ((B₂ : ℤ) * ((C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le P.natDegree 1
      _ = (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := by ring
  have hv_bound_mid : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |v i| ≤ (C_mid : ℤ) * (B₂ : ℤ) := by
    intro i
    have hd_ge_pow : (B₁ : ℤ) ^ P.natDegree ≤ (d : ℤ) := by exact_mod_cast hB₁_le
    have hpow_split : (B₁ : ℤ) ^ P.natDegree = (B₁ : ℤ) ^ (P.natDegree - 1) * (B₁ : ℤ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h1 : (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |v i|) ≤
        (B₁ : ℤ) ^ (P.natDegree - 1) * ((P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ)) := by
      calc (B₁ : ℤ) ^ (P.natDegree - 1) * ((B₁ : ℤ) * |v i|)
          = (B₁ : ℤ) ^ P.natDegree * |v i| := by rw [hpow_split]; ring
        _ ≤ (d : ℤ) * |v i| := mul_le_mul_of_nonneg_right hd_ge_pow (abs_nonneg _)
        _ = |(d : ℤ) * v i| := by symm; rw [abs_mul, abs_of_nonneg (by positivity)]
        _ = |S_vec i| := by rw [hdv i]
        _ ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₁ : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) := hS_le i
        _ = (B₁ : ℤ) ^ (P.natDegree - 1) * ((P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ)) := by ring
    have hB₁_pow_pos : 0 < (B₁ : ℤ) ^ (P.natDegree - 1) := by positivity
    have h2 : (B₁ : ℤ) * |v i| ≤ (P.natDegree : ℤ) * (C₃ : ℤ) * (B₂ : ℤ) :=
      le_of_mul_le_mul_left h1 hB₁_pow_pos
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    dsimp [C_mid]; linarith
  have hv_bound₁ : ∀ i : Fin P.natDegree, (B₁ : ℤ) * |v i| ≤ (C_tot : ℤ) * (B₂ : ℤ) :=
    fun i ↦ (hv_bound_mid i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC_mid_le_tot) (by positivity))
  have hv_bound₂ : ∀ i : Fin P.natDegree, |v i| ^ (P.natDegree - 1) ≤ (C_tot : ℤ) * (B₁ : ℤ) := by
    intro i
    have h_pow_ineq : (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1) ≤
        (C_mid : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) ^ (P.natDegree - 1) := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hv_bound_mid i) (P.natDegree - 1)
    have hB₂_le_B₁ : (B₂ : ℤ) ^ (P.natDegree - 1) ≤
        (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) ^ P.natDegree := by
      have h2B₁ : B₁ + 1 ≤ 2 * B₁ := by omega
      have hd_le : d ≤ (2 * B₁) ^ P.natDegree :=
        le_trans (le_of_lt hd_lt₁) (Nat.pow_le_pow_left h2B₁ P.natDegree)
      have hB₂_d : B₂ ^ (P.natDegree - 1) ≤ (2 * B₁) ^ P.natDegree := le_trans hB₂_le hd_le
      rw [Nat.mul_pow] at hB₂_d
      exact_mod_cast hB₂_d
    have h_comb : (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1) ≤
        (B₁ : ℤ) ^ (P.natDegree - 1) *
          ((C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ)) := by
      calc (B₁ : ℤ) ^ (P.natDegree - 1) * |v i| ^ (P.natDegree - 1)
          ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * (B₂ : ℤ) ^ (P.natDegree - 1) := h_pow_ineq
        _ ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * ((2 ^ P.natDegree : ℤ) * (B₁ : ℤ) ^ P.natDegree) :=
            mul_le_mul_of_nonneg_left hB₂_le_B₁ (by positivity)
        _ = (B₁ : ℤ) ^ (P.natDegree - 1) *
              ((C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ)) := by
            have hpow_split : (B₁ : ℤ) ^ P.natDegree = (B₁ : ℤ) ^ (P.natDegree - 1) * (B₁ : ℤ) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow_split]; ring
    have hB₁_pow_pos : 0 < (B₁ : ℤ) ^ (P.natDegree - 1) := by positivity
    have h_cancel : |v i| ^ (P.natDegree - 1) ≤
        (C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) :=
      le_of_mul_le_mul_left h_comb hB₁_pow_pos
    calc |v i| ^ (P.natDegree - 1)
        ≤ (C_mid : ℤ) ^ (P.natDegree - 1) * (2 ^ P.natDegree : ℤ) * (B₁ : ℤ) := h_cancel
      _ ≤ (C_tot : ℤ) * (B₁ : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [C_tot]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow2 : 2 ^ P.natDegree ≤ 2 ^ (P.natDegree * (P.natDegree - 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          exact_mod_cast hpow2
  let β : AdjoinRoot P := ∑ i : Fin P.natDegree, b i • (AdjoinRoot.root P) ^ (i : ℕ)
  let δ : AdjoinRoot P := ∑ i : Fin P.natDegree, v i • (AdjoinRoot.root P) ^ (i : ℕ)
  let γ : AdjoinRoot P := ∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ)
  have hmul_β : x * β = r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
    let y₁ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₁)
    let y₀ : AdjoinRoot P := pb.basis.equivFun.symm (fun i ↦ M.adjugate i i₀)
    have hy1_sum : y₁ = ∑ i : Fin P.natDegree, (M.adjugate ⟨(i : ℕ), by omega⟩ i₁) • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₁)).trans ?_
      let e_dim : Fin pb.dim ≃ Fin P.natDegree := finCongr hdim
      rw [← Equiv.sum_comp e_dim]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    have hy0_sum : y₀ = ∑ i : Fin P.natDegree, (M.adjugate ⟨(i : ℕ), by omega⟩ i₀) • (AdjoinRoot.root P) ^ (i : ℕ) := by
      refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i i₀)).trans ?_
      let e_dim : Fin pb.dim ≃ Fin P.natDegree := finCongr hdim
      rw [← Equiv.sum_comp e_dim]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow]; rfl
    have hdβ : (d : ℤ) • β = y₁ - N • y₀ := by
      dsimp [β]
      rw [hy1_sum, hy0_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, ← sub_smul,
        hdb_fin i, mul_comm N (M.adjugate ⟨(i : ℕ), by omega⟩ i₀)]
    have hx_dβ : (d : ℤ) • (x * β) = (d : ℤ) • (r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N)) := by
      rw [← mul_smul_comm, hdβ, mul_sub, mul_smul_comm]
      have hy1 := mul_adjugate_powerBasis_col pb i₁ x
      have hy0 := mul_adjugate_powerBasis_col pb i₀ x
      change x * y₁ = (Algebra.norm ℤ x) • pb.basis i₁ at hy1
      change x * y₀ = (Algebra.norm ℤ x) • pb.basis i₀ at hy0
      rw [hy1, hy0, hnorm_x]
      have hb1 : pb.basis i₁ = AdjoinRoot.root P := by
        rw [pb.basis_eq_pow]; simp [i₁]; rfl
      have hb0 : pb.basis i₀ = 1 := by
        rw [pb.basis_eq_pow]; simp [i₀]
      rw [hb1, hb0]
      simp only [Algebra.smul_def, map_mul, mul_sub]
      ring
    apply pb.basis.equivFun.injective
    ext i
    have hi := congr_fun (congr_arg pb.basis.equivFun hx_dβ) i
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    exact mul_left_cancel₀ hd_z_ne hi
  have hmul_δ : x * δ = r • γ := by
    let y_col : Fin (P.natDegree - 1) → AdjoinRoot P :=
      fun j ↦ pb.basis.equivFun.symm (fun i ↦ M.adjugate i ⟨(j : ℕ), by omega⟩)
    have hdδ : (d : ℤ) • δ = ∑ j : Fin (P.natDegree - 1), u j • y_col j := by
      have hy_sum : ∀ j : Fin (P.natDegree - 1),
          y_col j = ∑ i : Fin P.natDegree, M.adjugate ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩ • (AdjoinRoot.root P) ^ (i : ℕ) := by
        intro j
        refine (Module.Basis.equivFun_symm_apply pb.basis (fun i ↦ M.adjugate i ⟨(j : ℕ), by omega⟩)).trans ?_
        let e_dim : Fin pb.dim ≃ Fin P.natDegree := finCongr hdim
        rw [← Equiv.sum_comp e_dim]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [pb.basis_eq_pow]; rfl
      dsimp [δ]
      rw [Finset.smul_sum]
      have h1 : (∑ i : Fin P.natDegree, (d : ℤ) • v i • (AdjoinRoot.root P) ^ (i : ℕ)) =
          ∑ i : Fin P.natDegree, ∑ j : Fin (P.natDegree - 1),
            (u j * M.adjugate ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩) • (AdjoinRoot.root P) ^ (i : ℕ) := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [← smul_assoc, smul_eq_mul, hdv i]
        dsimp [S_vec]
        rw [Finset.sum_smul]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [hy_sum j, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [← smul_assoc, smul_eq_mul]
    have hx_dδ : (d : ℤ) • (x * δ) = (d : ℤ) • (r • γ) := by
      rw [← mul_smul_comm, hdδ, Finset.mul_sum]
      have h_rhs : (d : ℤ) • (r • γ) = ∑ j : Fin (P.natDegree - 1), u j • (x * y_col j) := by
        dsimp [γ]
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        have hyj := mul_adjugate_powerBasis_col pb ⟨(j : ℕ), by omega⟩ x
        change x * y_col j = (Algebra.norm ℤ x) • pb.basis ⟨(j : ℕ), by omega⟩ at hyj
        have hbj : pb.basis ⟨(j : ℕ), by omega⟩ = (AdjoinRoot.root P) ^ (j : ℕ) := by
          rw [pb.basis_eq_pow]; rfl
        rw [hyj, hbj, hnorm_x, ← smul_assoc, ← smul_assoc, ← smul_assoc]
        congr 1; ring
      rw [h_rhs]
      refine Finset.sum_congr rfl (fun j _ ↦ mul_smul_comm (u j) x (y_col j))
    apply pb.basis.equivFun.injective
    ext i
    have hi := congr_fun (congr_arg pb.basis.equivFun hx_dδ) i
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hi
    exact mul_left_cancel₀ hd_z_ne hi
  have hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0 := by
    by_contra! hv_zero
    have hδ_zero : δ = 0 := by dsimp [δ]; simp [hv_zero]
    have hrγ_zero : r • γ = 0 := by rw [← hmul_δ, hδ_zero, mul_zero]
    have hγ_zero : γ = 0 := by
      apply pb.basis.equivFun.injective
      ext k
      have hk := congr_fun (congr_arg pb.basis.equivFun hrγ_zero) k
      rw [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
      have hk0 : pb.basis.equivFun γ k = 0 := mul_left_cancel₀ hr_ne (hk.trans (mul_zero r).symm)
      rw [hk0, map_zero, Pi.zero_apply]
    have hnorm_γ : (Algebra.norm ℤ γ).natAbs = 0 := by
      have : Nonempty (Fin pb.dim) := ⟨i₀⟩
      rw [hγ_zero, Algebra.norm_eq_matrix_det pb.basis, map_zero, Matrix.det_zero, Int.natAbs_zero]
    have hnorm_pos : 1 ≤ (Algebra.norm ℤ γ).natAbs := by
      rw [hd₂'_eq]; exact Nat.mul_pos hd hd₂'_pos
    omega
  let A_poly : ℤ[X] := ∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)
  let B_poly : ℤ[X] := ∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)
  let V_poly : ℤ[X] := ∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)
  let U_poly : ℤ[X] := ∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)
  have hmk_A : AdjoinRoot.mk P A_poly = x := by
    dsimp [A_poly]
    rw [hx_eq_root, map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_B : AdjoinRoot.mk P B_poly = β := by
    dsimp [B_poly, β]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_V : AdjoinRoot.mk P V_poly = δ := by
    dsimp [V_poly, δ]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_U : AdjoinRoot.mk P U_poly = γ := by
    dsimp [U_poly, γ]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
  have hmk_AB : AdjoinRoot.mk P (A_poly * B_poly - C r * (X - C N)) = 0 := by
    rw [map_sub, map_mul, map_mul, map_sub, hmk_A, hmk_B, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    have hr_smul : AdjoinRoot.of P r * (AdjoinRoot.root P - AdjoinRoot.of P N) =
        r • (AdjoinRoot.root P - algebraMap ℤ (AdjoinRoot P) N) := by
      rw [Algebra.smul_def]; rfl
    rw [hr_smul, hmul_β, sub_self]
  rcases AdjoinRoot.mk_eq_zero.mp hmk_AB with ⟨Q_AB, hQ_AB⟩
  have hmk_AV : AdjoinRoot.mk P (A_poly * V_poly - C r * U_poly) = 0 := by
    rw [map_sub, map_mul, map_mul, hmk_A, hmk_V, hmk_U, AdjoinRoot.mk_C]
    have hr_smul : AdjoinRoot.of P r * γ = r • γ := by rw [Algebra.smul_def]; rfl
    rw [hr_smul, hmul_δ, sub_self]
  rcases AdjoinRoot.mk_eq_zero.mp hmk_AV with ⟨Q_AV, hQ_AV⟩
  let e3 : Fin 3 ≃ Fin P.natDegree := finCongr hdeg3.symm
  have he3_0 : e3 0 = i0_fin := by ext; rfl
  have he3_1 : e3 1 = i1_fin := by ext; rfl
  have he3_2 : e3 2 = i2_fin := by ext; rfl
  have hsum3 : ∀ f : Fin P.natDegree → ℤ,
      ∑ i : Fin P.natDegree, f i = f i0_fin + f i1_fin + f i2_fin := by
    intro f
    rw [← Equiv.sum_comp e3 f, Fin.sum_univ_three, he3_0, he3_1, he3_2]
  have hdeg2_eq : P.natDegree - 1 = 2 := by omega
  let e2 : Fin 2 ≃ Fin (P.natDegree - 1) := finCongr hdeg2_eq.symm
  have he2_0 : e2 0 = j0_fin := by ext; rfl
  have he2_1 : e2 1 = j1_fin := by ext; rfl
  have hsum2 : ∀ f : Fin (P.natDegree - 1) → ℤ,
      ∑ j : Fin (P.natDegree - 1), f j = f j0_fin + f j1_fin := by
    intro f
    rw [← Equiv.sum_comp e2 f, Fin.sum_univ_two, he2_0, he2_1]
  have hu_dvd' : (d : ℤ) ∣ (u j0_fin + u j1_fin * N) := by
    have hsum_u : (∑ j : Fin (P.natDegree - 1), u j * N ^ (j : ℕ)) = u j0_fin + u j1_fin * N := by
      rw [hsum2]
      change u j0_fin * N ^ 0 + u j1_fin * N ^ 1 = _
      ring
    rwa [← hsum_u]
  let m_Γ : ℤ := (u j0_fin + u j1_fin * N) / (d : ℤ)
  have hm_Γ : u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ :=
    (Int.mul_ediv_cancel' hu_dvd').symm
  have hm_Γ_bound : (B₂ : ℤ) * |m_Γ| ≤ 1 + |N| := by
    have hB₂_d : (B₂ : ℤ) ^ 2 ≤ (d : ℤ) := by
      have hB₂_le' := hB₂_le
      rw [hdeg2_eq] at hB₂_le'
      exact_mod_cast hB₂_le'
    have h1 : (B₂ : ℤ) * ((B₂ : ℤ) * |m_Γ|) ≤ (B₂ : ℤ) * (1 + |N|) := by
      calc (B₂ : ℤ) * ((B₂ : ℤ) * |m_Γ|)
          = (B₂ : ℤ) ^ 2 * |m_Γ| := by ring
        _ ≤ (d : ℤ) * |m_Γ| := mul_le_mul_of_nonneg_right hB₂_d (abs_nonneg _)
        _ = |(d : ℤ) * m_Γ| := by symm; rw [abs_mul, abs_of_nonneg (by positivity)]
        _ = |u j0_fin + u j1_fin * N| := by rw [← hm_Γ]
        _ ≤ |u j0_fin| + |u j1_fin * N| := abs_add_le _ _
        _ = |u j0_fin| + |u j1_fin| * |N| := by rw [abs_mul]
        _ ≤ (B₂ : ℤ) + (B₂ : ℤ) * |N| := by
            have hu0 := hu_le j0_fin
            have hu1 := hu_le j1_fin
            exact add_le_add hu0 (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _))
        _ = (B₂ : ℤ) * (1 + |N|) := by ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
    P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
  let u_ext : Fin P.natDegree → ℤ := fun i ↦
    if i = i0_fin then u j0_fin else if i = i1_fin then u j1_fin else 0
  have hu_ext0 : u_ext i0_fin = u j0_fin := if_pos rfl
  have hu_ext1 : u_ext i1_fin = u j1_fin := by
    change (if i1_fin = i0_fin then _ else if i1_fin = i1_fin then _ else _) = _
    have h10 : i1_fin ≠ i0_fin := by intro h; have : (1 : ℕ) = 0 := congr_arg Fin.val h; omega
    rw [if_neg h10, if_pos rfl]
  have hu_ext2 : u_ext i2_fin = 0 := by
    change (if i2_fin = i0_fin then _ else if i2_fin = i1_fin then _ else _) = _
    have h20 : i2_fin ≠ i0_fin := by intro h; have : (2 : ℕ) = 0 := congr_arg Fin.val h; omega
    have h21 : i2_fin ≠ i1_fin := by intro h; have : (2 : ℕ) = 1 := congr_arg Fin.val h; omega
    rw [if_neg h20, if_neg h21]
  have hγ_eq_ext : γ = ∑ i : Fin pb.dim, u_ext (i.cast hdim) • pb.basis i := by
    have hgen : pb.gen = AdjoinRoot.root P := AdjoinRoot.powerBasis'_gen hmonic
    let e_dim : Fin pb.dim ≃ Fin P.natDegree := finCongr hdim
    have h_basis_sum : ∑ i : Fin pb.dim, u_ext (i.cast hdim) • pb.basis i =
        ∑ i : Fin P.natDegree, u_ext i • (AdjoinRoot.root P) ^ (i : ℕ) := by
      rw [← Equiv.sum_comp e_dim (fun i ↦ u_ext i • (AdjoinRoot.root P) ^ (i : ℕ))]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [pb.basis_eq_pow, hgen]; rfl
    rw [h_basis_sum]
    dsimp [γ]
    have h_lhs : ∑ j : Fin (P.natDegree - 1), u j • (AdjoinRoot.root P) ^ (j : ℕ) =
        u j0_fin • (AdjoinRoot.root P) ^ (0 : ℕ) + u j1_fin • (AdjoinRoot.root P) ^ (1 : ℕ) := by
      rw [← Equiv.sum_comp e2 (fun j ↦ u j • (AdjoinRoot.root P) ^ (j : ℕ)), Fin.sum_univ_two, he2_0, he2_1]
    have h_rhs : ∑ i : Fin P.natDegree, u_ext i • (AdjoinRoot.root P) ^ (i : ℕ) =
        u_ext i0_fin • (AdjoinRoot.root P) ^ (0 : ℕ) + u_ext i1_fin • (AdjoinRoot.root P) ^ (1 : ℕ) +
        u_ext i2_fin • (AdjoinRoot.root P) ^ (2 : ℕ) := by
      rw [← Equiv.sum_comp e3 (fun i ↦ u_ext i • (AdjoinRoot.root P) ^ (i : ℕ)), Fin.sum_univ_three, he3_0, he3_1, he3_2]
    rw [h_lhs, h_rhs, hu_ext0, hu_ext1, hu_ext2, zero_smul, add_zero]
  have hnorm_γ_eq : Algebra.norm ℤ γ = N_Γ := by
    have hnorm_u := (cubic_leftMulMatrix_and_norm hmonic hdeg3 u_ext).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hγ_eq_ext]
    refine hnorm_u.trans ?_
    rw [hu_ext0, hu_ext1, hu_ext2]
    dsimp [N_Γ]; ring
  have hd_dvd_NΓ : (d : ℤ) ∣ N_Γ := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, ← hnorm_γ_eq, hd₂'_eq]
    exact dvd_mul_right d d₂'
  let r_Γ : ℤ := N_Γ / (d : ℤ)
  have hr_Γ : N_Γ = (d : ℤ) * r_Γ := (Int.mul_ediv_cancel' hd_dvd_NΓ).symm
  have hr_Γ_abs : r_Γ.natAbs = d₂' := by
    have h1 : N_Γ.natAbs = d * r_Γ.natAbs := by
      rw [hr_Γ, Int.natAbs_mul, Int.natAbs_natCast]
    rw [← hnorm_γ_eq, hd₂'_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1.symm
  have hr_Γ_pos : 1 ≤ r_Γ.natAbs := hr_Γ_abs.symm ▸ hd₂'_pos
  have hr_Γ_le : r_Γ.natAbs ≤ C_tot * B₂ := by
    rw [hr_Γ_abs]
    refine hd₂'_le.trans (Nat.mul_le_mul_right B₂ ?_)
    have h1 : C₂ ≤ C_mid := by dsimp [C_mid]; omega
    exact le_trans h1 hC_mid_le_tot
  have hr_Γ_ne : r_Γ ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hN_Γ_ne : N_Γ ≠ 0 := by
    rw [hr_Γ]
    exact mul_ne_zero hd_z_ne hr_Γ_ne
  have hP_eval_eq : P.eval N = N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 := by
    have hP_exp : P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
      ext n
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      rcases lt_or_ge n 3 with hn | hn
      · interval_cases n <;> simp
      · rcases eq_or_lt_of_le hn with rfl | hn'
        · have hlead : P.coeff 3 = 1 := by rw [← hdeg3]; exact hmonic.leadingCoeff
          simp [hlead]
        · have hn0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hn0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
    have hev := congr_arg (fun p : ℤ[X] ↦ p.eval N) hP_exp
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    exact hev
  have hPN_dvd' : (d : ℤ) ∣ (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) :=
    hP_eval_eq ▸ hPN
  let m : ℤ := (N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0) / (d : ℤ)
  have hm : N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m :=
    (Int.mul_ediv_cancel' hPN_dvd').symm
  have ha_dvd' : (d : ℤ) ∣ (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) := by
    have hsum_a : (∑ i : Fin P.natDegree, a i * N ^ (i : ℕ)) = a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 := by
      rw [hsum3]
      change a i0_fin * N ^ 0 + a i1_fin * N ^ 1 + a i2_fin * N ^ 2 = _
      ring
    rwa [← hsum_a]
  let k : ℤ := (a i0_fin + a i1_fin * N + a i2_fin * N ^ 2) / (d : ℤ)
  have hk : a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k :=
    (Int.mul_ediv_cancel' ha_dvd').symm
  have h_nonvanish : 2 ≤ d → (B₂ : ℤ) < |N| → u j1_fin ≠ 0 ∧ u j0_fin + u j1_fin * N ≠ 0 ∧ m_Γ ≠ 0 := by
    intro hd2 hB₂_lt
    have hB₂_d : B₂ ^ 2 ≤ d := by
      have hB₂_le' := hB₂_le
      rwa [hdeg2_eq] at hB₂_le'
    have hu_ne2 : u j0_fin ≠ 0 ∨ u j1_fin ≠ 0 := by
      rcases hu_ne with ⟨j, hj⟩
      rcases e2.surjective j with ⟨j2, rfl⟩
      fin_cases j2
      · exact Or.inl (he2_0 ▸ hj)
      · exact Or.inr (he2_1 ▸ hj)
    have h_dvd_uN : (d : ℤ) ∣ (u j0_fin + u j1_fin * N) := ⟨m_Γ, hm_Γ⟩
    have h_B2_natAbs : B₂ < N.natAbs := by
      have h_abs : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
      rw [← h_abs] at hB₂_lt
      exact_mod_cast hB₂_lt
    have h_nz := cubic_codim_one_u1_and_eval_ne_zero (m_Γ := m_Γ) hd2 hB₂_d hu_ne2
      (hu_le j0_fin) (hu_le j1_fin) h_dvd_uN
    exact ⟨h_nz.1, (h_nz.2 h_B2_natAbs).1, (h_nz.2 h_B2_natAbs).2 hm_Γ⟩
  exact ⟨B₁, B₂, a, b, v, u, r, m_Γ, r_Γ, m, k, Q_AB, Q_AV,
    hB₁_pos, hB₁_le, hd_lt₁, hB₂_pos, hB₂_le, hd_lt₂,
    ha_ne, ha_le, hb_bound_tot, hab_bound, hu_ne, hu_le, hv_ne, hv_bound₁, hv_bound₂,
    hr_pos, hr_le_tot, hr_ne, hr_Γ_pos, hr_Γ_le, hr_Γ_ne, hN_Γ_ne, hm_Γ_bound,
    hnorm_x, hdb, hQ_AB, hQ_AV, hm_Γ, hr_Γ, hm, hk, h_nonvanish⟩

set_option maxHeartbeats 800000 in
/-- **Complete `r, r_Γ`-Canceled Dual Adjugate and `V`-Adjugate Divisibility System (`g = 3`)**:
Under the hypotheses of `cubic_codim_one_cofactor_m_gamma_r_gamma_system` with `r_Γ ≠ 0`:
1. Explicit `r_Γ`-free cofactor formulas proving `r ∣ S_{i,V}` and `r ∣ T_{i,V}` for all `i = 0, 1, 2`:
   `S_{2,V} = r * (u_1 ^ 2 * k + (2 * u_0 * a_2 - u_1 * a_1) * m_Γ - (d : ℤ) * a_2 * m_Γ ^ 2)`,
   `T_{2,V} = r * (u_1 ^ 2 * (N * k - a_2 * m) + (2 * u_0 * (a_1 - P_2 * a_2) - u_1 * (a_0 - P_1 * a_2)) * m_Γ - (d : ℤ) * (a_1 - P_2 * a_2) * m_Γ ^ 2)`,
   `S_{1,V} = r * (u_1 ^ 2 * ((N + P_2) * k - a_2 * m) + (2 * u_0 * a_1 - u_1 * (a_0 + P_2 * a_1 - P_1 * a_2)) * m_Γ - (d : ℤ) * a_1 * m_Γ ^ 2)`,
   `T_{1,V} = r * (u_1 ^ 2 * (N * (N + P_2) * k - (a_2 * N + a_1) * m) + (2 * u_0 * (a_0 - P_1 * a_2) - u_1 * (P_2 * a_0 - P_1 * a_1 - P_0 * a_2)) * m_Γ - (d : ℤ) * (a_0 - P_1 * a_2) * m_Γ ^ 2)`,
   `S_{0,V} = r * (u_1 ^ 2 * ((N ^ 2 + P_2 * N + P_1) * k - (a_2 * N + a_1) * m) + (2 * u_0 * a_0 - u_1 * (P_2 * a_0 - P_0 * a_2)) * m_Γ - (d : ℤ) * a_0 * m_Γ ^ 2)`,
   `T_{0,V} = - P_0 * r * (u_1 ^ 2 * k + (2 * u_0 * a_2 - u_1 * a_1) * m_Γ - (d : ℤ) * a_2 * m_Γ ^ 2)`.
2. `r_Γ`-canceled `(d, r)`-adjugate action of `M(γ)^adj` on `a`:
   `(d : ℤ) * S_{2,V} = r * (u_0 ^ 2 * a_2 - u_0 * u_1 * a_1 + u_1 ^ 2 * a_0)`,
   `(d : ℤ) * T_{2,V} = r * ((- P_2 * u_0 ^ 2 + P_1 * u_0 * u_1 - P_0 * u_1 ^ 2) * a_2 + u_0 ^ 2 * a_1 - u_0 * u_1 * a_0)`,
   `(d : ℤ) * S_{1,V} = r * (u_1 * (P_1 * u_0 - P_0 * u_1) * a_2 + u_0 * (u_0 - P_2 * u_1) * a_1 - u_1 * (u_0 - P_2 * u_1) * a_0)`,
   `(d : ℤ) * T_{1,V} = r * (- u_0 * (P_1 * u_0 - P_0 * u_1) * a_2 + u_1 * (P_1 * u_0 - P_0 * u_1) * a_1 + u_0 * (u_0 - P_2 * u_1) * a_0)`,
   `(d : ℤ) * S_{0,V} = r * (P_0 * u_0 * u_1 * a_2 - P_0 * u_1 ^ 2 * a_1 + (u_0 ^ 2 - P_2 * u_0 * u_1 + P_1 * u_1 ^ 2) * a_0)`.
3. `r_Γ`-canceled cross products `S_V × a = r * u_1 * vt` and quadratic equation:
   `S_{1,V} * a_2 - S_{2,V} * a_1 = r * u_1 * v_2`,
   `S_{2,V} * a_0 - S_{0,V} * a_2 = r * u_1 * (v_1 - P_2 * v_2)`,
   `S_{0,V} * a_1 - S_{1,V} * a_0 = r * u_1 * (v_0 - P_1 * v_2 - P_2 * (v_1 - P_2 * v_2))`,
   `r * r_Γ * a_2 ^ 2 - (u_0 * a_2 + u_1 * (a_1 - P_2 * a_2)) * S_{2,V} = r * u_1 ^ 2 * v_2`.
4. Jacobi `2 × 2` minor inversion `S_V × T_V = r ^ 2 * r_Γ * vt`:
   `S_{1,V} * T_{2,V} - S_{2,V} * T_{1,V} = r ^ 2 * r_Γ * v_2`,
   `S_{2,V} * T_{0,V} - S_{0,V} * T_{2,V} = r ^ 2 * r_Γ * (v_1 - P_2 * v_2)`,
   `S_{0,V} * T_{1,V} - S_{1,V} * T_{0,V} = r ^ 2 * r_Γ * (v_0 - P_1 * v_2 - P_2 * (v_1 - P_2 * v_2))`. -/
lemma cubic_codim_one_r_canceled_dual_adjugate_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
    let M := Algebra.leftMulMatrix pb.basis x
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    Algebra.norm ℤ x = (d : ℤ) * r →
    (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) →
    u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ →
    N_Γ = (d : ℤ) * r_Γ →
    N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m →
    a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k →
    S_2_V = r * (u j1_fin ^ 2 * k + (2 * u j0_fin * a i2_fin - u j1_fin * a i1_fin) * m_Γ -
      (d : ℤ) * a i2_fin * m_Γ ^ 2) ∧
    T_2_V = r * (u j1_fin ^ 2 * (N * k - a i2_fin * m) +
      (2 * u j0_fin * (a i1_fin - P.coeff 2 * a i2_fin) - u j1_fin * (a i0_fin - P.coeff 1 * a i2_fin)) * m_Γ -
      (d : ℤ) * (a i1_fin - P.coeff 2 * a i2_fin) * m_Γ ^ 2) ∧
    S_1_V = r * (u j1_fin ^ 2 * ((N + P.coeff 2) * k - a i2_fin * m) +
      (2 * u j0_fin * a i1_fin - u j1_fin * (a i0_fin + P.coeff 2 * a i1_fin - P.coeff 1 * a i2_fin)) * m_Γ -
      (d : ℤ) * a i1_fin * m_Γ ^ 2) ∧
    T_1_V = r * (u j1_fin ^ 2 * (N * (N + P.coeff 2) * k - (a i2_fin * N + a i1_fin) * m) +
      (2 * u j0_fin * (a i0_fin - P.coeff 1 * a i2_fin) -
        u j1_fin * (P.coeff 2 * a i0_fin - P.coeff 1 * a i1_fin - P.coeff 0 * a i2_fin)) * m_Γ -
      (d : ℤ) * (a i0_fin - P.coeff 1 * a i2_fin) * m_Γ ^ 2) ∧
    S_0_V = r * (u j1_fin ^ 2 * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * k - (a i2_fin * N + a i1_fin) * m) +
      (2 * u j0_fin * a i0_fin - u j1_fin * (P.coeff 2 * a i0_fin - P.coeff 0 * a i2_fin)) * m_Γ -
      (d : ℤ) * a i0_fin * m_Γ ^ 2) ∧
    T_0_V = - P.coeff 0 * r * (u j1_fin ^ 2 * k + (2 * u j0_fin * a i2_fin - u j1_fin * a i1_fin) * m_Γ -
      (d : ℤ) * a i2_fin * m_Γ ^ 2) ∧
    (d : ℤ) * S_2_V = r * (u j0_fin ^ 2 * a i2_fin - u j0_fin * u j1_fin * a i1_fin + u j1_fin ^ 2 * a i0_fin) ∧
    (d : ℤ) * T_2_V = r * ((- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * a i2_fin +
      u j0_fin ^ 2 * a i1_fin - u j0_fin * u j1_fin * a i0_fin) ∧
    (d : ℤ) * S_1_V = r * (u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * a i2_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * a i1_fin -
      u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * a i0_fin) ∧
    (d : ℤ) * T_1_V = r * (- u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * a i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * a i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * a i0_fin) ∧
    (d : ℤ) * S_0_V = r * (P.coeff 0 * u j0_fin * u j1_fin * a i2_fin -
      P.coeff 0 * u j1_fin ^ 2 * a i1_fin +
      (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * a i0_fin) ∧
    S_1_V * a i2_fin - S_2_V * a i1_fin = r * u j1_fin * v i2_fin ∧
    S_2_V * a i0_fin - S_0_V * a i2_fin = r * u j1_fin * (v i1_fin - P.coeff 2 * v i2_fin) ∧
    S_0_V * a i1_fin - S_1_V * a i0_fin =
      r * u j1_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) ∧
    r * r_Γ * a i2_fin ^ 2 - (u j0_fin * a i2_fin + u j1_fin * (a i1_fin - P.coeff 2 * a i2_fin)) * S_2_V =
      r * u j1_fin ^ 2 * v i2_fin ∧
    S_1_V * T_2_V - S_2_V * T_1_V = r ^ 2 * r_Γ * v i2_fin ∧
    S_2_V * T_0_V - S_0_V * T_2_V = r ^ 2 * r_Γ * (v i1_fin - P.coeff 2 * v i2_fin) ∧
    S_0_V * T_1_V - S_1_V * T_0_V =
      r ^ 2 * r_Γ * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) := by
  intro pb hdim x M i0_fin i1_fin i2_fin j0_fin j1_fin
    S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_Γ hnorm_x hdb hm_Γ hr_Γ hm hk
  have hr_Γ2_ne : r_Γ ^ 2 ≠ 0 := pow_ne_zero 2 hr_Γ_ne
  have hrr_Γ_ne : r * r_Γ ≠ 0 := mul_ne_zero hr hr_Γ_ne
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hNPv : (v i0_fin ^ 3 - P.coeff 2 * v i0_fin ^ 2 * v i1_fin +
      (P.coeff 2 ^ 2 - 2 * P.coeff 1) * v i0_fin ^ 2 * v i2_fin +
      P.coeff 1 * v i0_fin * v i1_fin ^ 2 -
      (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * v i0_fin * v i1_fin * v i2_fin +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * v i0_fin * v i2_fin ^ 2 -
      P.coeff 0 * v i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * v i1_fin ^ 2 * v i2_fin -
      P.coeff 0 * P.coeff 1 * v i1_fin * v i2_fin ^ 2 + P.coeff 0 ^ 2 * v i2_fin ^ 3) =
      r ^ 2 * r_Γ := hcof.1
  have hA2_a2 : u j1_fin * T_2_V + u j0_fin * S_2_V = r * r_Γ * a i2_fin := hcof.2.2.1
  have hA1_a1 : u j1_fin * T_1_V + u j0_fin * S_1_V = r * r_Γ * a i1_fin := hcof.2.2.2.1
  have hA0_a0 : u j1_fin * T_0_V + u j0_fin * S_0_V = r * r_Γ * a i0_fin := hcof.2.2.2.2.1
  have hfull := cubic_codim_one_full_dual_adjugate_and_cross_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hS2d := hfull.1
  have hT2d := hfull.2.1
  have hS1d := hfull.2.2.1
  have hT1d := hfull.2.2.2.1
  have hS0d := hfull.2.2.2.2.1
  have hT0d := hfull.2.2.2.2.2.1
  have hq := cubic_codim_one_dual_adjugate_m_gamma_quadratic_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hq8 := hq.2.2.2.2.2.2.2.1
  have hq9 := hq.2.2.2.2.2.2.2.2.1
  have hq10 := hq.2.2.2.2.2.2.2.2.2.1
  have hq11 := hq.2.2.2.2.2.2.2.2.2.2.1
  have hq12 := hq.2.2.2.2.2.2.2.2.2.2.2.1
  have hq13 := hq.2.2.2.2.2.2.2.2.2.2.2.2
  have h1 : S_2_V = r * (u j1_fin ^ 2 * k + (2 * u j0_fin * a i2_fin - u j1_fin * a i1_fin) * m_Γ -
      (d : ℤ) * a i2_fin * m_Γ ^ 2) := by
    apply mul_left_cancel₀ hr_Γ2_ne
    linear_combination - hq8 + r_Γ ^ 2 * u j1_fin ^ 2 * hS2d +
      r_Γ * m_Γ * (2 * u j0_fin * hA2_a2 - u j1_fin * hA1_a1) -
      m_Γ ^ 2 * N_Γ * hA2_a2 - r * r_Γ * a i2_fin * m_Γ ^ 2 * hr_Γ
  have h2 : T_2_V = r * (u j1_fin ^ 2 * (N * k - a i2_fin * m) +
      (2 * u j0_fin * (a i1_fin - P.coeff 2 * a i2_fin) - u j1_fin * (a i0_fin - P.coeff 1 * a i2_fin)) * m_Γ -
      (d : ℤ) * (a i1_fin - P.coeff 2 * a i2_fin) * m_Γ ^ 2) := by
    apply mul_left_cancel₀ hr_Γ2_ne
    linear_combination - hq9 + r_Γ ^ 2 * u j1_fin ^ 2 * hT2d +
      r_Γ * m_Γ * (2 * u j0_fin * (hA1_a1 - P.coeff 2 * hA2_a2) - u j1_fin * (hA0_a0 - P.coeff 1 * hA2_a2)) -
      m_Γ ^ 2 * N_Γ * (hA1_a1 - P.coeff 2 * hA2_a2) -
      r * r_Γ * (a i1_fin - P.coeff 2 * a i2_fin) * m_Γ ^ 2 * hr_Γ
  have h3 : S_1_V = r * (u j1_fin ^ 2 * ((N + P.coeff 2) * k - a i2_fin * m) +
      (2 * u j0_fin * a i1_fin - u j1_fin * (a i0_fin + P.coeff 2 * a i1_fin - P.coeff 1 * a i2_fin)) * m_Γ -
      (d : ℤ) * a i1_fin * m_Γ ^ 2) := by
    apply mul_left_cancel₀ hr_Γ2_ne
    linear_combination - hq10 + r_Γ ^ 2 * u j1_fin ^ 2 * hS1d +
      r_Γ * m_Γ * (2 * u j0_fin * hA1_a1 - u j1_fin * (hA0_a0 + P.coeff 2 * hA1_a1 - P.coeff 1 * hA2_a2)) -
      m_Γ ^ 2 * N_Γ * hA1_a1 - r * r_Γ * a i1_fin * m_Γ ^ 2 * hr_Γ
  have h4 : T_1_V = r * (u j1_fin ^ 2 * (N * (N + P.coeff 2) * k - (a i2_fin * N + a i1_fin) * m) +
      (2 * u j0_fin * (a i0_fin - P.coeff 1 * a i2_fin) -
        u j1_fin * (P.coeff 2 * a i0_fin - P.coeff 1 * a i1_fin - P.coeff 0 * a i2_fin)) * m_Γ -
      (d : ℤ) * (a i0_fin - P.coeff 1 * a i2_fin) * m_Γ ^ 2) := by
    apply mul_left_cancel₀ hr_Γ2_ne
    linear_combination - hq11 + r_Γ ^ 2 * u j1_fin ^ 2 * hT1d +
      r_Γ * m_Γ * (2 * u j0_fin * (hA0_a0 - P.coeff 1 * hA2_a2) -
        u j1_fin * (P.coeff 2 * hA0_a0 - P.coeff 1 * hA1_a1 - P.coeff 0 * hA2_a2)) -
      m_Γ ^ 2 * N_Γ * (hA0_a0 - P.coeff 1 * hA2_a2) -
      r * r_Γ * (a i0_fin - P.coeff 1 * a i2_fin) * m_Γ ^ 2 * hr_Γ
  have h5 : S_0_V = r * (u j1_fin ^ 2 * ((N ^ 2 + P.coeff 2 * N + P.coeff 1) * k - (a i2_fin * N + a i1_fin) * m) +
      (2 * u j0_fin * a i0_fin - u j1_fin * (P.coeff 2 * a i0_fin - P.coeff 0 * a i2_fin)) * m_Γ -
      (d : ℤ) * a i0_fin * m_Γ ^ 2) := by
    apply mul_left_cancel₀ hr_Γ2_ne
    linear_combination - hq12 + r_Γ ^ 2 * u j1_fin ^ 2 * hS0d +
      r_Γ * m_Γ * (2 * u j0_fin * hA0_a0 - u j1_fin * (P.coeff 2 * hA0_a0 - P.coeff 0 * hA2_a2)) -
      m_Γ ^ 2 * N_Γ * hA0_a0 - r * r_Γ * a i0_fin * m_Γ ^ 2 * hr_Γ
  have h6 : T_0_V = - P.coeff 0 * r * (u j1_fin ^ 2 * k + (2 * u j0_fin * a i2_fin - u j1_fin * a i1_fin) * m_Γ -
      (d : ℤ) * a i2_fin * m_Γ ^ 2) := by
    change - P.coeff 0 * S_2_V = _
    rw [h1]; ring
  let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
  let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
  let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
  have hNS2V : N_Γ * S_2_V = u j0_fin ^ 2 * A_2_Γ - u j0_fin * u j1_fin * A_1_Γ + u j1_fin ^ 2 * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, S_2_V, T_2_V, S_1_V, T_1_V, S_0_V, T_0_V]; ring
  have hNT2V : N_Γ * T_2_V =
      (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * A_2_Γ +
        u j0_fin ^ 2 * A_1_Γ - u j0_fin * u j1_fin * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, S_2_V, T_2_V, S_1_V, T_1_V, S_0_V, T_0_V]; ring
  have hNS1V : N_Γ * S_1_V =
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_2_Γ +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_1_Γ -
        u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, S_2_V, T_2_V, S_1_V, T_1_V, S_0_V, T_0_V]; ring
  have hNT1V : N_Γ * T_1_V =
      - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_2_Γ +
        u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * A_1_Γ +
        u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, S_2_V, T_2_V, S_1_V, T_1_V, S_0_V, T_0_V]; ring
  have hNS0V : N_Γ * S_0_V =
      P.coeff 0 * u j0_fin * u j1_fin * A_2_Γ -
        P.coeff 0 * u j1_fin ^ 2 * A_1_Γ +
        (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * A_0_Γ := by
    dsimp [N_Γ, A_2_Γ, A_1_Γ, A_0_Γ, S_2_V, T_2_V, S_1_V, T_1_V, S_0_V, T_0_V]; ring
  have h7 : (d : ℤ) * S_2_V = r * (u j0_fin ^ 2 * a i2_fin - u j0_fin * u j1_fin * a i1_fin + u j1_fin ^ 2 * a i0_fin) := by
    apply mul_left_cancel₀ hr_Γ_ne
    linear_combination - S_2_V * hr_Γ + hNS2V +
      u j0_fin ^ 2 * hA2_a2 - u j0_fin * u j1_fin * hA1_a1 + u j1_fin ^ 2 * hA0_a0
  have h8 : (d : ℤ) * T_2_V = r * ((- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * a i2_fin +
      u j0_fin ^ 2 * a i1_fin - u j0_fin * u j1_fin * a i0_fin) := by
    apply mul_left_cancel₀ hr_Γ_ne
    linear_combination - T_2_V * hr_Γ + hNT2V +
      (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * hA2_a2 +
      u j0_fin ^ 2 * hA1_a1 - u j0_fin * u j1_fin * hA0_a0
  have h9 : (d : ℤ) * S_1_V = r * (u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * a i2_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * a i1_fin -
      u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * a i0_fin) := by
    apply mul_left_cancel₀ hr_Γ_ne
    linear_combination - S_1_V * hr_Γ + hNS1V +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * hA2_a2 +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * hA1_a1 -
      u j1_fin * (u j0_fin - P.coeff 2 * u j1_fin) * hA0_a0
  have h10 : (d : ℤ) * T_1_V = r * (- u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * a i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * a i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * a i0_fin) := by
    apply mul_left_cancel₀ hr_Γ_ne
    linear_combination - T_1_V * hr_Γ + hNT1V -
      u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * hA2_a2 +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * hA1_a1 +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * hA0_a0
  have h11 : (d : ℤ) * S_0_V = r * (P.coeff 0 * u j0_fin * u j1_fin * a i2_fin -
      P.coeff 0 * u j1_fin ^ 2 * a i1_fin +
      (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * a i0_fin) := by
    apply mul_left_cancel₀ hr_Γ_ne
    linear_combination - S_0_V * hr_Γ + hNS0V +
      P.coeff 0 * u j0_fin * u j1_fin * hA2_a2 -
      P.coeff 0 * u j1_fin ^ 2 * hA1_a1 +
      (u j0_fin ^ 2 - P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) * hA0_a0
  have hag := cubic_codim_one_agamma_dual_cross_and_km_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm_x hdb hm_Γ hr_Γ hm hk
  have hSVA2 := hag.2.2.2.2.1
  have hSVA1 := hag.2.2.2.2.2.1
  have hSVA0 := hag.2.2.2.2.2.2.1
  have h12 : S_1_V * a i2_fin - S_2_V * a i1_fin = r * u j1_fin * v i2_fin := by
    apply mul_left_cancel₀ hrr_Γ_ne
    linear_combination hSVA2 - S_1_V * hA2_a2 + S_2_V * hA1_a1 + u j1_fin * v i2_fin * hNPv
  have h13 : S_2_V * a i0_fin - S_0_V * a i2_fin = r * u j1_fin * (v i1_fin - P.coeff 2 * v i2_fin) := by
    apply mul_left_cancel₀ hrr_Γ_ne
    linear_combination hSVA1 - S_2_V * hA0_a0 + S_0_V * hA2_a2 +
      u j1_fin * (v i1_fin - P.coeff 2 * v i2_fin) * hNPv
  have h14 : S_0_V * a i1_fin - S_1_V * a i0_fin =
      r * u j1_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) := by
    apply mul_left_cancel₀ hrr_Γ_ne
    linear_combination hSVA0 - S_0_V * hA1_a1 + S_1_V * hA0_a0 +
      u j1_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * hNPv
  have h15 : r * r_Γ * a i2_fin ^ 2 - (u j0_fin * a i2_fin + u j1_fin * (a i1_fin - P.coeff 2 * a i2_fin)) * S_2_V =
      r * u j1_fin ^ 2 * v i2_fin := by
    have hS1V_def : S_1_V = T_2_V + P.coeff 2 * S_2_V := rfl
    linear_combination - a i2_fin * hA2_a2 + u j1_fin * h12 - u j1_fin * a i2_fin * hS1V_def
  have h16 : S_1_V * T_2_V - S_2_V * T_1_V = r ^ 2 * r_Γ * v i2_fin := by
    have h16_alg : S_1_V * T_2_V - S_2_V * T_1_V =
        (v i0_fin ^ 3 - P.coeff 2 * v i0_fin ^ 2 * v i1_fin +
          (P.coeff 2 ^ 2 - 2 * P.coeff 1) * v i0_fin ^ 2 * v i2_fin +
          P.coeff 1 * v i0_fin * v i1_fin ^ 2 -
          (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * v i0_fin * v i1_fin * v i2_fin +
          (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * v i0_fin * v i2_fin ^ 2 -
          P.coeff 0 * v i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * v i1_fin ^ 2 * v i2_fin -
          P.coeff 0 * P.coeff 1 * v i1_fin * v i2_fin ^ 2 + P.coeff 0 ^ 2 * v i2_fin ^ 3) * v i2_fin := by
      dsimp [S_1_V, T_2_V, S_2_V, T_1_V]; ring
    rw [h16_alg, hNPv]
  have h17 : S_2_V * T_0_V - S_0_V * T_2_V = r ^ 2 * r_Γ * (v i1_fin - P.coeff 2 * v i2_fin) := by
    have h17_alg : S_2_V * T_0_V - S_0_V * T_2_V =
        (v i0_fin ^ 3 - P.coeff 2 * v i0_fin ^ 2 * v i1_fin +
          (P.coeff 2 ^ 2 - 2 * P.coeff 1) * v i0_fin ^ 2 * v i2_fin +
          P.coeff 1 * v i0_fin * v i1_fin ^ 2 -
          (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * v i0_fin * v i1_fin * v i2_fin +
          (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * v i0_fin * v i2_fin ^ 2 -
          P.coeff 0 * v i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * v i1_fin ^ 2 * v i2_fin -
          P.coeff 0 * P.coeff 1 * v i1_fin * v i2_fin ^ 2 + P.coeff 0 ^ 2 * v i2_fin ^ 3) *
        (v i1_fin - P.coeff 2 * v i2_fin) := by
      dsimp [S_2_V, T_0_V, S_0_V, T_1_V, T_2_V]; ring
    rw [h17_alg, hNPv]
  have h18 : S_0_V * T_1_V - S_1_V * T_0_V =
      r ^ 2 * r_Γ * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) := by
    have h18_alg : S_0_V * T_1_V - S_1_V * T_0_V =
        (v i0_fin ^ 3 - P.coeff 2 * v i0_fin ^ 2 * v i1_fin +
          (P.coeff 2 ^ 2 - 2 * P.coeff 1) * v i0_fin ^ 2 * v i2_fin +
          P.coeff 1 * v i0_fin * v i1_fin ^ 2 -
          (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * v i0_fin * v i1_fin * v i2_fin +
          (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * v i0_fin * v i2_fin ^ 2 -
          P.coeff 0 * v i1_fin ^ 3 + P.coeff 0 * P.coeff 2 * v i1_fin ^ 2 * v i2_fin -
          P.coeff 0 * P.coeff 1 * v i1_fin * v i2_fin ^ 2 + P.coeff 0 ^ 2 * v i2_fin ^ 3) *
        (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) := by
      dsimp [S_0_V, T_1_V, S_1_V, T_2_V, T_0_V, S_2_V]; ring
    rw [h18_alg, hNPv]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-- **Unconditional Uniqueness of `(u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` from `(r, a, v, m_Γ)` (`g = 3`)**:
For any monic cubic polynomial `P`, when `r ≠ 0` and `u₁ ⟨1, _⟩ ≠ 0` (which hold unconditionally for
all `2 ≤ d` by `cubic_codim_one_u1_and_eval_ne_zero`), the 4-tuple `(r, a, v, m_Γ)` uniquely
determines `(u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` without any discriminant or non-degeneracy assumptions! -/
theorem unique_of_cubic_codim_one_av_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N₁ + a ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N₂ + a ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧
    Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  let hdim : (AdjoinRoot.powerBasis' hmonic).dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
  let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hd_eq_z : (d₁ : ℤ) = (d₂ : ℤ) := mul_right_cancel₀ hr (hnorm₁.symm.trans hnorm₂)
  have hd_eq : d₁ = d₂ := Nat.cast_injective hd_eq_z
  subst hd_eq
  have hd_ne : (d₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₂ r hr a b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hu0_eq : u₁ j0_fin = u₂ j0_fin := by
    apply mul_left_cancel₀ hr
    linear_combination - hcr₁.1 + hcr₂.1
  have hu1_eq : u₁ j1_fin = u₂ j1_fin := by
    apply mul_left_cancel₀ hr
    linear_combination - hcr₁.2.1 + hcr₂.2.1
  have hu_eq : u₁ = u₂ := by
    ext ⟨k, hk⟩
    have hk2 : k < 2 := by omega
    interval_cases k
    · exact hu0_eq
    · exact hu1_eq
  subst hu_eq
  have hN_eq : N₁ = N₂ := by
    apply mul_left_cancel₀ hu₁_ne
    linear_combination hm_Γ₁ - hm_Γ₂
  subst hN_eq
  have hb_eq : b₁ = b₂ := by
    ext i
    apply mul_right_cancel₀ hd_ne
    have h1 := hdb₁ (i.cast hdim.symm)
    have h2 := hdb₂ (i.cast hdim.symm)
    have hcast : (i.cast hdim.symm).cast hdim = i := by ext; rfl
    rw [hcast] at h1 h2
    exact h1.trans h2.symm
  subst hb_eq
  have hr_Γ_eq : r_Γ₁ = r_Γ₂ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - hr_Γ₁ + hr_Γ₂
  have hm_eq : m₁ = m₂ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - hm₁ + hm₂
  have hk_eq : k₁ = k₂ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - hk₁ + hk₂
  have hQ_AB_eq : Q_AB₁ = Q_AB₂ := by
    apply mul_left_cancel₀ hmonic.ne_zero
    rw [← hQ_AB₁, ← hQ_AB₂]
  have hQ_AV_eq : Q_AV₁ = Q_AV₂ := by
    apply mul_left_cancel₀ hmonic.ne_zero
    rw [← hQ_AV₁, ← hQ_AV₂]
  exact ⟨rfl, rfl, rfl, rfl, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

/-- **Uniqueness of the Complete Cubic System from `(r, u₁, a₁, a₂, v₁, v₂, m_Γ)` (`g = 3`)**:
For any monic cubic polynomial `P`, when `r ≠ 0`, `u₁ ⟨1, _⟩ ≠ 0`, and `Δ_v = a₂ * v₁ - a₁ * v₂ ≠ 0`,
the 7-tuple `(r, u₁ ⟨1, _⟩, a₁ ⟨1, _⟩, a₁ ⟨2, _⟩, v₁ ⟨1, _⟩, v₁ ⟨2, _⟩, m_Γ)` uniquely determines
all coordinates `(a, b, v, u, d, N, r_Γ, m, k, Q_AB, Q_AV)`! -/
theorem unique_of_cubic_codim_one_leading_coords_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a₁ b₁ v₁ a₂ b₂ v₂ : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₁ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₂ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu1_eq : u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩)
    (ha1_eq : a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)
    (ha2_eq : a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩)
    (hv1_eq : v₁ ⟨1, by omega⟩ = v₂ ⟨1, by omega⟩)
    (hv2_eq : v₁ ⟨2, by omega⟩ = v₂ ⟨2, by omega⟩)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0)
    (hΔ_v : a₁ ⟨2, by omega⟩ * v₁ ⟨1, by omega⟩ - a₁ ⟨1, by omega⟩ * v₁ ⟨2, by omega⟩ ≠ 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ v₁ = v₂ ∧ u₁ = u₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  obtain ⟨ha_eq, hv_eq, _, _, _⟩ := unique_of_cubic_codim_one_leading_coords
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r hr a₁ b₁ v₁ a₂ b₂ v₂ u₁ u₂ Q_AV₁ Q_AV₂
    hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂ hu1_eq ha1_eq ha2_eq hv1_eq hv2_eq hΔ_v
  subst ha_eq; subst hv_eq
  obtain ⟨hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩ :=
    unique_of_cubic_codim_one_av_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ b₁ b₂ v₁ u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne
  exact ⟨rfl, hb_eq, rfl, hu_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

/-- **Unconditional Non-Vanishing `a₁ ≠ 0 ∨ a₂ ≠ 0` and Sublinear Bound `(B₁ : ℤ) ^ 2 * |k| ≤ 1 + |N|` when `a₂ = 0` (`g = 3`)**:
For any `d ≥ 2` and `B₁ ≥ 1` with `B₁ ^ 3 ≤ d`, if `a = (a₀, a₁, a₂)` is nonzero with `|a_i| ≤ B₁` and
`a₀ + a₁ * N + a₂ * N ^ 2 = (d : ℤ) * k`:
1. `a₁ ≠ 0 ∨ a₂ ≠ 0` (so `a₂ = 0 → a₁ ≠ 0`).
2. If `a₂ = 0`, then `(B₁ : ℤ) ^ 2 * |k| ≤ 1 + |N|`. -/
lemma cubic_codim_one_a2_or_a1_ne_zero
    {P : ℤ[X]} (hdeg3 : P.natDegree = 3)
    {d B₁ : ℕ} (hd : 2 ≤ d) (hB₁_pos : 1 ≤ B₁) (hB₁_le : B₁ ^ 3 ≤ d)
    {N k : ℤ} (a : Fin P.natDegree → ℤ)
    (ha_ne : ∃ i : Fin P.natDegree, a i ≠ 0)
    (ha_le : ∀ i : Fin P.natDegree, |a i| ≤ (B₁ : ℤ))
    (hk : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N + a ⟨2, by omega⟩ * N ^ 2 = (d : ℤ) * k) :
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    (a i1_fin ≠ 0 ∨ a i2_fin ≠ 0) ∧
    (a i2_fin = 0 → a i1_fin ≠ 0 ∧ (B₁ : ℤ) ^ 2 * |k| ≤ 1 + |N|) := by
  intro i1_fin i2_fin
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  have hB₁_lt_d : B₁ < d := by
    rcases le_or_gt B₁ 1 with hB | hB
    · omega
    · have h1 : B₁ < B₁ ^ 2 := by nlinarith
      have h2 : B₁ ^ 2 ≤ B₁ ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have ha12_ne : a i1_fin ≠ 0 ∨ a i2_fin ≠ 0 := by
    by_contra! h_zero
    rcases h_zero with ⟨ha1_0, ha2_0⟩
    have ha0_ne : a i0_fin ≠ 0 := by
      rcases ha_ne with ⟨⟨idx, hidx⟩, h_ne⟩
      have hidx3 : idx < 3 := by omega
      interval_cases idx
      · exact h_ne
      · exact False.elim (h_ne ha1_0)
      · exact False.elim (h_ne ha2_0)
    have hk0 : a i0_fin = (d : ℤ) * k := by
      linear_combination hk - N * ha1_0 - N ^ 2 * ha2_0
    have hdvd_abs : (d : ℤ) ∣ |a i0_fin| := by
      rcases abs_choice (a i0_fin) with h_abs | h_abs
      · rw [h_abs]; exact ⟨k, hk0⟩
      · rw [h_abs]; exact ⟨-k, by linear_combination -hk0⟩
    have hd_le_a0 : (d : ℤ) ≤ |a i0_fin| := Int.le_of_dvd (abs_pos.mpr ha0_ne) hdvd_abs
    have ha0_le_B1 : |a i0_fin| ≤ (B₁ : ℤ) := ha_le i0_fin
    have hB₁_lt_d_z : (B₁ : ℤ) < (d : ℤ) := by exact_mod_cast hB₁_lt_d
    linarith
  refine ⟨ha12_ne, fun ha2_0 ↦ ?_⟩
  have ha1_ne : a i1_fin ≠ 0 := by
    rcases ha12_ne with h1 | h2
    · exact h1
    · exact False.elim (h2 ha2_0)
  refine ⟨ha1_ne, ?_⟩
  have hk_eq : (d : ℤ) * k = a i0_fin + a i1_fin * N := by
    linear_combination - hk + N ^ 2 * ha2_0
  have hB₁_3_le : (B₁ : ℤ) ^ 3 ≤ (d : ℤ) := by exact_mod_cast hB₁_le
  have h_mul : (B₁ : ℤ) * ((B₁ : ℤ) ^ 2 * |k|) ≤ (B₁ : ℤ) * (1 + |N|) := by
    calc (B₁ : ℤ) * ((B₁ : ℤ) ^ 2 * |k|)
        = (B₁ : ℤ) ^ 3 * |k| := by ring
      _ ≤ (d : ℤ) * |k| := mul_le_mul_of_nonneg_right hB₁_3_le (abs_nonneg _)
      _ = |(d : ℤ) * k| := by symm; rw [abs_mul, abs_of_nonneg (by positivity)]
      _ = |a i0_fin + a i1_fin * N| := by rw [hk_eq]
      _ ≤ |a i0_fin| + |a i1_fin * N| := abs_add_le _ _
      _ = |a i0_fin| + |a i1_fin| * |N| := by rw [abs_mul]
      _ ≤ (B₁ : ℤ) + (B₁ : ℤ) * |N| :=
          add_le_add (ha_le i0_fin) (mul_le_mul_of_nonneg_right (ha_le i1_fin) (abs_nonneg _))
      _ = (B₁ : ℤ) * (1 + |N|) := by ring
  exact le_of_mul_le_mul_left h_mul (by positivity)

/-- **Uniqueness of the Complete Cubic System from `(r, a₀, a₁, a₂, v₁, v₂, m_Γ)` when `a₂ ≠ 0` (`g = 3`)**:
Without assuming `Δ_v ≠ 0`, whenever `r ≠ 0`, `u₁ ⟨1, _⟩ ≠ 0`, and `a ⟨2, _⟩ ≠ 0`, the 7-tuple
`(r, a ⟨0, _⟩, a ⟨1, _⟩, a ⟨2, _⟩, v ⟨1, _⟩, v ⟨2, _⟩, m_Γ)` uniquely determines `v ⟨0, _⟩` via
`a₀ * v₂ + a₁ * v₁ + a₂ * v₀ = P₂ * (a₂ * v₁ + a₁ * v₂ - P₂ * a₂ * v₂) + P₁ * a₂ * v₂`, and hence
uniquely determines `(v, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`! -/
theorem unique_of_cubic_codim_one_a_v1_v2_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a b₁ v₁ b₂ v₂ : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₁ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₂ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N₁ + a ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N₂ + a ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hv1_eq : v₁ ⟨1, by omega⟩ = v₂ ⟨1, by omega⟩)
    (hv2_eq : v₁ ⟨2, by omega⟩ = v₂ ⟨2, by omega⟩)
    (ha2_ne : a ⟨2, by omega⟩ ≠ 0)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    v₁ = v₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a b₁ v₁ u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a b₂ v₂ u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hc2_1 := hcr₁.2.2.1
  have hc2_2 := hcr₂.2.2.1
  change a i0_fin * v₁ i2_fin + a i1_fin * v₁ i1_fin + a i2_fin * v₁ i0_fin =
    P.coeff 2 * (a i2_fin * v₁ i1_fin + a i1_fin * v₁ i2_fin - P.coeff 2 * a i2_fin * v₁ i2_fin) +
      P.coeff 1 * a i2_fin * v₁ i2_fin at hc2_1
  change a i0_fin * v₂ i2_fin + a i1_fin * v₂ i1_fin + a i2_fin * v₂ i0_fin =
    P.coeff 2 * (a i2_fin * v₂ i1_fin + a i1_fin * v₂ i2_fin - P.coeff 2 * a i2_fin * v₂ i2_fin) +
      P.coeff 1 * a i2_fin * v₂ i2_fin at hc2_2
  have hv0_eq : v₁ i0_fin = v₂ i0_fin := by
    apply mul_left_cancel₀ ha2_ne
    linear_combination hc2_1 - hc2_2 -
      (a i0_fin - P.coeff 2 * a i1_fin + P.coeff 2 ^ 2 * a i2_fin - P.coeff 1 * a i2_fin) * hv2_eq -
      (a i1_fin - P.coeff 2 * a i2_fin) * hv1_eq
  have hv_eq : v₁ = v₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact hv0_eq
    · exact hv1_eq
    · exact hv2_eq
  subst hv_eq
  obtain ⟨hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩ :=
    unique_of_cubic_codim_one_av_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a b₁ b₂ v₁ u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne
  exact ⟨rfl, hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

/-- **Uniqueness of the Complete Cubic System from `(r, a₁, a₂, v₀, v₁, v₂, m_Γ)` when `v₂ ≠ 0` (`g = 3`)**:
Without assuming `Δ_v ≠ 0`, whenever `r ≠ 0`, `u₁ ⟨1, _⟩ ≠ 0`, and `v ⟨2, _⟩ ≠ 0`, the 7-tuple
`(r, a ⟨1, _⟩, a ⟨2, _⟩, v ⟨0, _⟩, v ⟨1, _⟩, v ⟨2, _⟩, m_Γ)` uniquely determines `a ⟨0, _⟩` and hence
uniquely determines `(a, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`! -/
theorem unique_of_cubic_codim_one_a1_a2_v_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a₁ b₁ a₂ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (ha1_eq : a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)
    (ha2_eq : a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩)
    (hv2_ne : v ⟨2, by omega⟩ ≠ 0)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    a₁ = a₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hc2_1 := hcr₁.2.2.1
  have hc2_2 := hcr₂.2.2.1
  change a₁ i0_fin * v i2_fin + a₁ i1_fin * v i1_fin + a₁ i2_fin * v i0_fin =
    P.coeff 2 * (a₁ i2_fin * v i1_fin + a₁ i1_fin * v i2_fin - P.coeff 2 * a₁ i2_fin * v i2_fin) +
      P.coeff 1 * a₁ i2_fin * v i2_fin at hc2_1
  change a₂ i0_fin * v i2_fin + a₂ i1_fin * v i1_fin + a₂ i2_fin * v i0_fin =
    P.coeff 2 * (a₂ i2_fin * v i1_fin + a₂ i1_fin * v i2_fin - P.coeff 2 * a₂ i2_fin * v i2_fin) +
      P.coeff 1 * a₂ i2_fin * v i2_fin at hc2_2
  have ha0_eq : a₁ i0_fin = a₂ i0_fin := by
    apply mul_left_cancel₀ hv2_ne
    linear_combination hc2_1 - hc2_2 -
      (v i1_fin - P.coeff 2 * v i2_fin) * ha1_eq -
      (v i0_fin - P.coeff 2 * v i1_fin + P.coeff 2 ^ 2 * v i2_fin - P.coeff 1 * v i2_fin) * ha2_eq
  have ha_eq : a₁ = a₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact ha0_eq
    · exact ha1_eq
    · exact ha2_eq
  subst ha_eq
  obtain ⟨hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩ :=
    unique_of_cubic_codim_one_av_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne
  exact ⟨rfl, hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

/-- **Uniqueness of `(a, b, d, N, m, Q_AB)` from `(r, a₀, a₁, k)` when `a₂ = 0` (`g = 3`)**:
Whenever `r ≠ 0`, `a₂ = 0`, and `a₁ ≠ 0` (which holds for all `2 ≤ d` when `a₂ = 0` by
`cubic_codim_one_a2_or_a1_ne_zero`), the 4-tuple `(r, a₀, a₁, k)` with `(B₁ : ℤ) ^ 2 * |k| ≤ 1 + |N|`
uniquely determines `(a, b, d, N, m, Q_AB)`! -/
theorem unique_of_cubic_codim_one_a2_zero_and_k
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (_hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m₁ m₂ k : ℤ) (hr : r ≠ 0)
    (a₁ b₁ a₂ b₂ : Fin P.natDegree → ℤ)
    (Q_AB₁ Q_AB₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k)
    (ha0_eq : a₁ ⟨0, by omega⟩ = a₂ ⟨0, by omega⟩)
    (ha1_eq : a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)
    (ha2_1 : a₁ ⟨2, by omega⟩ = 0)
    (ha2_2 : a₂ ⟨2, by omega⟩ = 0)
    (ha1_ne : a₁ ⟨1, by omega⟩ ≠ 0) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧ m₁ = m₂ ∧ Q_AB₁ = Q_AB₂ := by
  let hdim : (AdjoinRoot.powerBasis' hmonic).dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
  have ha_eq : a₁ = a₂ := by
    ext ⟨idx, hidx⟩
    have hidx3 : idx < 3 := by omega
    interval_cases idx
    · exact ha0_eq
    · exact ha1_eq
    · exact ha2_1.trans ha2_2.symm
  subst ha_eq
  have hd_eq_z : (d₁ : ℤ) = (d₂ : ℤ) := mul_right_cancel₀ hr (hnorm₁.symm.trans hnorm₂)
  have hd_eq : d₁ = d₂ := Nat.cast_injective hd_eq_z
  subst hd_eq
  have hd_ne : (d₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁
  have hN_eq : N₁ = N₂ := by
    apply mul_left_cancel₀ ha1_ne
    linear_combination hk₁ - hk₂ - (N₁ ^ 2 - N₂ ^ 2) * ha2_1
  subst hN_eq
  have hb_eq : b₁ = b₂ := by
    ext i
    apply mul_right_cancel₀ hd_ne
    have h1 := hdb₁ (i.cast hdim.symm)
    have h2 := hdb₂ (i.cast hdim.symm)
    have hcast : (i.cast hdim.symm).cast hdim = i := by ext; rfl
    rw [hcast] at h1 h2
    exact h1.trans h2.symm
  subst hb_eq
  have hm_eq : m₁ = m₂ := by
    apply mul_left_cancel₀ hd_ne
    linear_combination - hm₁ + hm₂
  have hQ_AB_eq : Q_AB₁ = Q_AB₂ := by
    apply mul_left_cancel₀ hmonic.ne_zero
    rw [← hQ_AB₁, ← hQ_AB₂]
  exact ⟨rfl, rfl, rfl, rfl, hm_eq, hQ_AB_eq⟩

/-- **Uniqueness of the Complete Cubic System on the Degenerate Stratum `Δ_v = 0` from `(r, u₁, a, m_Γ)` (`g = 3`)**:
For any monic cubic polynomial `P` and `2 ≤ d₁` (`1 ≤ B₁`, `B₁ ^ 3 ≤ d₁`, `∃ i, a i ≠ 0`, `|a_i| ≤ B₁`),
whenever `r ≠ 0`, `u₁ ⟨1, _⟩ ≠ 0`, and `Δ_v = a₂ * v₁ - a₁ * v₂ = 0`, the 6-tuple
`(r, u₁ ⟨1, _⟩, a ⟨0, _⟩, a ⟨1, _⟩, a ⟨2, _⟩, m_Γ)` uniquely determines `v = (v₀, v₁, v₂)` without any
dependence on `v`, and hence uniquely determines `(v, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`!
Combined with `unique_of_cubic_codim_one_leading_coords_and_m_gamma` (`Δ_v ≠ 0`), this gives a
complete, exhaustive dichotomy (`Δ_v ≠ 0` vs `Δ_v = 0`) for all middle divisors `2 ≤ d`! -/
theorem unique_of_cubic_codim_one_delta_v_zero_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ B₁ : ℕ) (hd₁_ge : 2 ≤ d₁) (hd₂ : d₂ ≠ 0)
    (hB₁_pos : 1 ≤ B₁) (hB₁_le : B₁ ^ 3 ≤ d₁)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a b₁ v₁ b₂ v₂ : Fin P.natDegree → ℤ)
    (ha_ne : ∃ i : Fin P.natDegree, a i ≠ 0)
    (ha_le : ∀ i : Fin P.natDegree, |a i| ≤ (B₁ : ℤ))
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₁ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v₂ i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N₁ + a ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N₂ + a ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu1_eq : u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0)
    (hΔ_v₁ : a ⟨2, by omega⟩ * v₁ ⟨1, by omega⟩ - a ⟨1, by omega⟩ * v₁ ⟨2, by omega⟩ = 0)
    (hΔ_v₂ : a ⟨2, by omega⟩ * v₂ ⟨1, by omega⟩ - a ⟨1, by omega⟩ * v₂ ⟨2, by omega⟩ = 0) :
    v₁ = v₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  have hd₁ : d₁ ≠ 0 := by omega
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a b₁ v₁ u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a b₂ v₂ u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hc1_1 := hcr₁.2.1
  have hc1_2 := hcr₂.2.1
  have hc2_1 := hcr₁.2.2.1
  have hc2_2 := hcr₂.2.2.1
  have hS2_1 := hcr₁.2.2.2.2.2.2.2.1
  have hS2_2 := hcr₂.2.2.2.2.2.2.2.1
  change a i0_fin * v₁ i1_fin + a i1_fin * v₁ i0_fin - r * u₁ j1_fin =
    P.coeff 1 * (a i2_fin * v₁ i1_fin + a i1_fin * v₁ i2_fin - P.coeff 2 * a i2_fin * v₁ i2_fin) +
      P.coeff 0 * a i2_fin * v₁ i2_fin at hc1_1
  change a i0_fin * v₂ i1_fin + a i1_fin * v₂ i0_fin - r * u₂ j1_fin =
    P.coeff 1 * (a i2_fin * v₂ i1_fin + a i1_fin * v₂ i2_fin - P.coeff 2 * a i2_fin * v₂ i2_fin) +
      P.coeff 0 * a i2_fin * v₂ i2_fin at hc1_2
  change a i0_fin * v₁ i2_fin + a i1_fin * v₁ i1_fin + a i2_fin * v₁ i0_fin =
    P.coeff 2 * (a i2_fin * v₁ i1_fin + a i1_fin * v₁ i2_fin - P.coeff 2 * a i2_fin * v₁ i2_fin) +
      P.coeff 1 * a i2_fin * v₁ i2_fin at hc2_1
  change a i0_fin * v₂ i2_fin + a i1_fin * v₂ i1_fin + a i2_fin * v₂ i0_fin =
    P.coeff 2 * (a i2_fin * v₂ i1_fin + a i1_fin * v₂ i2_fin - P.coeff 2 * a i2_fin * v₂ i2_fin) +
      P.coeff 1 * a i2_fin * v₂ i2_fin at hc2_2
  by_cases ha2 : a i2_fin = 0
  · have ha1_ne : a i1_fin ≠ 0 :=
      ((cubic_codim_one_a2_or_a1_ne_zero hdeg3 hd₁_ge hB₁_pos hB₁_le a ha_ne ha_le hk₁).2 ha2).1
    have hv2_1 : v₁ i2_fin = 0 := by
      apply mul_left_cancel₀ ha1_ne
      linear_combination - hΔ_v₁ + v₁ i1_fin * ha2
    have hv2_2 : v₂ i2_fin = 0 := by
      apply mul_left_cancel₀ ha1_ne
      linear_combination - hΔ_v₂ + v₂ i1_fin * ha2
    have hv1_1 : v₁ i1_fin = 0 := by
      apply mul_left_cancel₀ ha1_ne
      linear_combination hc2_1 -
        (a i0_fin - P.coeff 2 * a i1_fin + P.coeff 2 ^ 2 * a i2_fin - P.coeff 1 * a i2_fin) * hv2_1 -
        (v₁ i0_fin - P.coeff 2 * v₁ i1_fin) * ha2
    have hv1_2 : v₂ i1_fin = 0 := by
      apply mul_left_cancel₀ ha1_ne
      linear_combination hc2_2 -
        (a i0_fin - P.coeff 2 * a i1_fin + P.coeff 2 ^ 2 * a i2_fin - P.coeff 1 * a i2_fin) * hv2_2 -
        (v₂ i0_fin - P.coeff 2 * v₂ i1_fin) * ha2
    have hv0_eq : v₁ i0_fin = v₂ i0_fin := by
      apply mul_left_cancel₀ ha1_ne
      linear_combination hc1_1 - hc1_2 + r * hu1_eq -
        (a i0_fin - P.coeff 1 * a i2_fin) * (hv1_1 - hv1_2) +
        (P.coeff 1 * a i1_fin - P.coeff 1 * P.coeff 2 * a i2_fin + P.coeff 0 * a i2_fin) * (hv2_1 - hv2_2)
    have hv_eq : v₁ = v₂ := by
      ext ⟨idx, hidx⟩
      have hidx3 : idx < 3 := by omega
      interval_cases idx
      · exact hv0_eq
      · exact hv1_1.trans hv1_2.symm
      · exact hv2_1.trans hv2_2.symm
    subst hv_eq
    obtain ⟨hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩ :=
      unique_of_cubic_codim_one_av_and_m_gamma
        hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
        a b₁ b₂ v₁ u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
        hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
        hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne
    exact ⟨rfl, hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩
  · let F_P_a : ℤ := a i1_fin ^ 3 - 2 * P.coeff 2 * a i1_fin ^ 2 * a i2_fin +
      (P.coeff 2 ^ 2 + P.coeff 1) * a i1_fin * a i2_fin ^ 2 -
      (P.coeff 1 * P.coeff 2 - P.coeff 0) * a i2_fin ^ 3
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    change (a i2_fin * v₁ i1_fin - a i1_fin * v₁ i2_fin) * S_2 =
      - F_P_a * v₁ i2_fin - r * u₁ j1_fin * a i2_fin ^ 2 at hS2_1
    change (a i2_fin * v₂ i1_fin - a i1_fin * v₂ i2_fin) * S_2 =
      - F_P_a * v₂ i2_fin - r * u₂ j1_fin * a i2_fin ^ 2 at hS2_2
    have hFP_v2_1 : F_P_a * v₁ i2_fin = - r * u₁ j1_fin * a i2_fin ^ 2 := by
      linear_combination hS2_1 - S_2 * hΔ_v₁
    have hFP_ne : F_P_a ≠ 0 := by
      intro hFP_0
      have h_rhs_0 : r * u₁ j1_fin * a i2_fin ^ 2 = 0 := by
        linear_combination hFP_v2_1 - v₁ i2_fin * hFP_0
      exact mul_ne_zero (mul_ne_zero hr hu₁_ne) (pow_ne_zero 2 ha2) h_rhs_0
    have hv2_eq : v₁ i2_fin = v₂ i2_fin := by
      apply mul_left_cancel₀ hFP_ne
      linear_combination hS2_1 - hS2_2 - S_2 * (hΔ_v₁ - hΔ_v₂) - r * a i2_fin ^ 2 * hu1_eq
    have hv1_eq : v₁ i1_fin = v₂ i1_fin := by
      apply mul_left_cancel₀ ha2
      linear_combination hΔ_v₁ - hΔ_v₂ + a i1_fin * hv2_eq
    exact unique_of_cubic_codim_one_a_v1_v2_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a b₁ v₁ b₂ v₂ u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hv1_eq hv2_eq ha2 hu₁_ne

end Erdos975
