import FormalConjecturesUtil

/-!
# A logarithmic density kernel

The normalized central binomial coefficients have self-convolution identically one.
Weighting them by the square root of the logarithm makes the self-convolution
asymptotic to the logarithm, with a quantitative estimate at the endpoints.
-/

noncomputable section

namespace Erdos66.Kernel

open Filter Finset Asymptotics
open scoped Topology

/-- Normalized central binomial coefficient. -/
def b (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

/-- Central binomial kernel with a logarithmic weight. -/
def ρ (n : ℕ) : ℝ := b n * Real.sqrt (Real.log ((n : ℝ) + 1))

@[simp] theorem b_zero : b 0 = 1 := by simp [b]

@[simp] theorem rho_zero : ρ 0 = 0 := by simp [ρ]

theorem b_pos (n : ℕ) : 0 < b n :=
  div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos n)) (by positivity)

theorem rho_nonneg (n : ℕ) : 0 ≤ ρ n := mul_nonneg (b_pos n).le (Real.sqrt_nonneg _)

theorem rho_pos {n : ℕ} (hn : 0 < n) : 0 < ρ n :=
  mul_pos (b_pos n) (Real.sqrt_pos.mpr (Real.log_pos (by linarith [show 0 < (n : ℝ) from Nat.cast_pos.mpr hn])))

theorem b_recurrence (n : ℕ) :
    (2 * (n : ℝ) + 2) * b (n + 1) = (2 * n + 1) * b n := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [b, b, pow_succ]
  field_simp
  linarith

private theorem b_succ (n : ℕ) : b (n + 1) = (2 * (n : ℝ) + 1) * b n / (2 * n + 2) := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm, b_recurrence]

private theorem b_wallis (n : ℕ) : b n ^ 2 * ((2 * (n : ℝ) + 1) * Real.Wallis.W n) = 1 := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    calc
      _ = b n ^ 2 * ((2 * (n : ℝ) + 1) * Real.Wallis.W n) := by
        rw [b_succ, Real.Wallis.W_succ]
        push_cast
        field_simp
        ring
      _ = 1 := ih

private theorem b_eq_wallis (n : ℕ) :
    b n = 1 / Real.sqrt ((2 * (n : ℝ) + 1) * Real.Wallis.W n) := by
  have hn := Real.Wallis.W_pos n
  apply (eq_div_iff (by positivity)).2
  rw [← Real.sqrt_sq (b_pos n).le, ← Real.sqrt_mul (sq_nonneg _), b_wallis, Real.sqrt_one]

private theorem one_le_wallis (n : ℕ) : 1 ≤ Real.Wallis.W n := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    rw [Real.Wallis.W_succ]
    apply one_le_mul_of_one_le_of_one_le ih
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith only [show (2 * (n : ℝ) + 2) * (2 * n + 2) =
      (2 * n + 1) * (2 * n + 3) + 1 by ring]

theorem b_le (n : ℕ) : b n ≤ 1 / Real.sqrt (2 * (n : ℝ) + 1) := by
  rw [b_eq_wallis]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  exact le_mul_of_one_le_right (by positivity) (one_le_wallis n)

/-- Pointwise kernel envelope, with constant one. -/
theorem rho_le (n : ℕ) : ρ n ≤ Real.sqrt (Real.log ((n : ℝ) + 1) / (n + 1)) := by
  rw [ρ, Real.sqrt_div' _ (by positivity)]
  have hb : b n ≤ 1 / Real.sqrt ((n : ℝ) + 1) :=
    (b_le n).trans (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith)))
  calc
    _ ≤ (1 / Real.sqrt ((n : ℝ) + 1)) * Real.sqrt (Real.log ((n : ℝ) + 1)) := by
      gcongr
    _ = _ := by ring

theorem rho_le_one (n : ℕ) : ρ n ≤ 1 := by
  apply (rho_le n).trans (Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩)
  rw [one_pow, div_le_one (by positivity)]
  linarith only [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 1 by positivity)]

theorem exists_rho_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ρ n ≤ C * Real.sqrt (Real.log ((n : ℝ) + 1) / (n + 1)) :=
  ⟨1, one_pos, fun n ↦ by simpa using rho_le n⟩

/-- The exact Wallis asymptotic for the unweighted coefficients. -/
theorem tendsto_b_mul_sqrt : Tendsto (fun n : ℕ ↦ b n * Real.sqrt n) atTop
    (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h := (Stirling.tendsto_self_div_two_mul_self_add_one.div
    Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)).sqrt
  convert h using 1
  · funext n
    simp only [Pi.div_apply]
    rw [b_eq_wallis, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity)]
    ring
  · congr 1
    rw [div_div_div_comm, div_self (by norm_num : (2 : ℝ) ≠ 0), div_one,
      Real.sqrt_div (by norm_num), Real.sqrt_one]

private theorem log_nonneg (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) :=
  Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The logarithmic weight varies by a factor tending to one when its index does. -/
private theorem tendsto_log_weight_ratio {α : Type*} {l : Filter α} {a c : α → ℕ}
    (hc : Tendsto c l atTop)
    (hac : Tendsto (fun i ↦ (a i : ℝ) / c i) l (𝓝 1)) :
    Tendsto (fun i ↦ Real.sqrt (Real.log ((a i : ℝ) + 1)) /
      Real.sqrt (Real.log ((c i : ℝ) + 1))) l (𝓝 1) := by
  have hcr : Tendsto (fun i ↦ (c i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hc
  have hcn := tendsto_norm_atTop_atTop.comp hcr
  have he : (fun i ↦ (a i : ℝ)) ~[l] (fun i ↦ (c i : ℝ)) := isEquivalent_of_tendsto_one hac
  have he' : (fun i ↦ (a i : ℝ) + 1) ~[l] (fun i ↦ (c i : ℝ) + 1) :=
    (he.add_const_of_norm_tendsto_atTop hcn).trans
      ((IsEquivalent.refl (u := fun i ↦ (c i : ℝ))).add_const_of_norm_tendsto_atTop hcn).symm
  have hc' : Tendsto (fun i ↦ (c i : ℝ) + 1) l atTop := hcr.atTop_add tendsto_const_nhds
  have hl := (isEquivalent_iff_tendsto_one
    ((Real.tendsto_log_atTop.comp hc').eventually_ne_atTop 0)).mp (he'.log hc')
  simpa only [Function.comp_apply, Pi.div_apply, Real.sqrt_div (log_nonneg _), Real.sqrt_one] using hl.sqrt

/-- Slow variation on relative neighborhoods, including along arbitrary nat-valued sequences. -/
theorem rho_slow_variation {α : Type*} {l : Filter α} {a c : α → ℕ}
    (ha : Tendsto a l atTop) (hc : Tendsto c l atTop)
    (hac : Tendsto (fun i ↦ (a i : ℝ) / c i) l (𝓝 1)) :
    Tendsto (fun i ↦ ρ (a i) / ρ (c i)) l (𝓝 1) := by
  have hπ : (1 : ℝ) / Real.sqrt Real.pi ≠ 0 := by positivity
  have h := ((tendsto_b_mul_sqrt.comp ha).div (tendsto_b_mul_sqrt.comp hc) hπ).div
    hac.sqrt (by simp)
  have hb : Tendsto (fun i ↦ b (a i) / b (c i)) l (𝓝 1) := by
    simp only [div_self hπ, Real.sqrt_one, div_one] at h
    apply h.congr'
    filter_upwards [ha.eventually_gt_atTop 0, hc.eventually_gt_atTop 0] with i hai hci
    dsimp
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    have h₁ : 0 < Real.sqrt (a i) := by positivity
    have h₂ : 0 < Real.sqrt (c i) := by positivity
    field_simp
  simpa only [one_mul, Pi.mul_apply, ρ, mul_div_mul_comm] using hb.mul (tendsto_log_weight_ratio hc hac)

/- ## The underlying discrete probability measure -/

private def mass (n k : ℕ) : ℝ := b k * b (n - k)

private theorem mass_nonneg (n k : ℕ) : 0 ≤ mass n k :=
  mul_nonneg (b_pos k).le (b_pos _).le

/-- Reflection exchanges the two factors of the convolution. -/
private theorem mass_reflect (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), f (n - k) * mass n k = ∑ k ∈ range (n + 1), f k * mass n k := by
  calc
    _ = ∑ k ∈ range (n + 1), f (n - k) * mass n (n - k) := by
      apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      simp only [mass, Nat.sub_sub_self hkn, mul_comm (b k) (b (n - k))]
    _ = _ := by simpa using sum_range_reflect (fun k ↦ f k * mass n k) (n + 1)

private theorem weighted_mass (n : ℕ) :
    ∑ k ∈ range (n + 1), (2 * (k : ℝ)) * mass n k = (n : ℝ) * ∑ k ∈ range (n + 1), mass n k := by
  calc
    _ = (∑ k ∈ range (n + 1), (k : ℝ) * mass n k) + ∑ k ∈ range (n + 1), (k : ℝ) * mass n k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ k ∈ range (n + 1), (k : ℝ) * mass n k) +
          ∑ k ∈ range (n + 1), ((n - k : ℕ) : ℝ) * mass n k := by
      rw [mass_reflect n (fun k ↦ (k : ℝ))]
    _ = _ := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hk))]
      ring

/-- The central binomial convolution identity, after normalization by `4 ^ n`. -/
theorem sum_b_mul_b (n : ℕ) : ∑ k ∈ range (n + 1), b k * b (n - k) = 1 := by
  change ∑ k ∈ range (n + 1), mass n k = 1
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have he : ((n : ℝ) + 1) * (∑ k ∈ range (n + 1 + 1), mass (n + 1) k) = (n : ℝ) + 1 := by
      calc
        _ = ∑ k ∈ range (n + 1 + 1), (2 * (k : ℝ)) * mass (n + 1) k := by
          simpa only [Nat.cast_add_one] using (weighted_mass (n + 1)).symm
        _ = ∑ k ∈ range (n + 1), (2 * (k : ℝ) + 1) * mass n k := by
          rw [sum_range_succ']
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
          apply sum_congr rfl
          intro k _
          simp only [mass, Nat.add_sub_add_right, Nat.cast_add_one, mul_add, mul_one]
          rw [← mul_assoc, b_recurrence, mul_assoc]
        _ = _ := by simp_rw [add_mul, one_mul, sum_add_distrib, weighted_mass, ih, mul_one]
    exact (mul_right_inj' (show (n : ℝ) + 1 ≠ 0 by positivity)).mp (he.trans (mul_one _).symm)

/-- An exact partial sum, useful for estimating the mass near each endpoint. -/
theorem sum_b (X : ℕ) : ∑ k ∈ range (X + 1), b k = (2 * (X : ℝ) + 1) * b X := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_range_succ, ih, ← b_recurrence]
    push_cast
    ring

private theorem sum_b_le (X : ℕ) : ∑ k ∈ range (X + 1), b k ≤ 2 * Real.sqrt ((X : ℝ) + 1) := by
  rw [sum_b]
  have hpos : 0 < Real.sqrt (2 * (X : ℝ) + 1) := by positivity
  calc
    _ ≤ (2 * (X : ℝ) + 1) * (1 / Real.sqrt (2 * X + 1)) := by gcongr; exact b_le _
    _ = Real.sqrt (2 * (X : ℝ) + 1) := by
      rw [mul_one_div, div_eq_iff hpos.ne', Real.mul_self_sqrt (by positivity)]
    _ ≤ _ := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ (X : ℝ) + 1 by positivity), Nat.cast_nonneg (α := ℝ) X]

/-- The normalized binomial measure of the first `X+1` indices is at most
`2 sqrt((X+1)/n)`. By reflection the same holds at the other endpoint. -/
theorem b_tail_le {n X : ℕ} (hn : 0 < n) (hX : X ≤ n / 2) :
    ∑ k ∈ range (X + 1), b k * b (n - k) ≤ 2 * Real.sqrt (((X : ℝ) + 1) / n) := by
  calc
    _ ≤ ∑ k ∈ range (X + 1), b k * (1 / Real.sqrt n) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (b_pos k).le
      apply (b_le _).trans (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_))
      have hkn := mem_range.mp hk
      exact_mod_cast (show n ≤ 2 * (n - k) + 1 by omega)
    _ = (∑ k ∈ range (X + 1), b k) * (1 / Real.sqrt n) := (sum_mul ..).symm
    _ ≤ (2 * Real.sqrt ((X : ℝ) + 1)) * (1 / Real.sqrt n) := by gcongr; exact sum_b_le X
    _ = _ := by rw [Real.sqrt_div (by positivity)]; ring

/- ## The weighted measure -/

private theorem rho_pair (n k : ℕ) : ρ k * ρ (n - k) = mass n k *
    (Real.sqrt (Real.log ((k : ℝ) + 1)) * Real.sqrt (Real.log (((n - k : ℕ) : ℝ) + 1))) := by
  unfold ρ mass
  ring

private theorem rho_pair_le {n k : ℕ} (hk : k ≤ n) :
    ρ k * ρ (n - k) ≤ mass n k * Real.log n := by
  by_cases h₁ : k = 0
  · rw [h₁, rho_zero, zero_mul]
    exact mul_nonneg (mass_nonneg ..) (Real.log_natCast_nonneg _)
  by_cases h₂ : k = n
  · rw [h₂, Nat.sub_self, rho_zero, mul_zero]
    exact mul_nonneg (mass_nonneg ..) (Real.log_natCast_nonneg _)
  have hl (j : ℕ) (hj : j + 1 ≤ n) : Real.sqrt (Real.log ((j : ℝ) + 1)) ≤ Real.sqrt (Real.log n) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast hj))
  rw [rho_pair]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg ..)
  calc
    _ ≤ Real.sqrt (Real.log n) * Real.sqrt (Real.log n) :=
      mul_le_mul (hl k (by omega)) (hl (n-k) (by omega)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Real.log_natCast_nonneg _)

/-- The requested left-end tail for the logarithmically weighted convolution.
It includes `n = 0,1` under Lean's total division. -/
theorem rho_tail_le {n X : ℕ} (hX : X ≤ n / 2) :
    (∑ k ∈ range (X + 1), ρ k * ρ (n - k)) / Real.log n ≤
      2 * Real.sqrt (((X : ℝ) + 1) / n) := by
  by_cases hn : 1 < n
  · have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    apply (div_le_iff₀ hlog).mpr
    calc
      _ ≤ ∑ k ∈ range (X + 1), mass n k * Real.log n := by
        exact sum_le_sum fun k hk ↦ rho_pair_le (by have := mem_range.mp hk; omega)
      _ = (∑ k ∈ range (X + 1), mass n k) * Real.log n := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (b_tail_le (by omega) hX) hlog.le
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp

/-- Global upper bound without an asymptotic error. -/
theorem rho_convolution_le (n : ℕ) : ∑ k ∈ range (n + 1), ρ k * ρ (n - k) ≤ Real.log n := by
  calc
    _ ≤ ∑ k ∈ range (n + 1), mass n k * Real.log n :=
      sum_le_sum fun _ hk ↦ rho_pair_le (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = (∑ k ∈ range (n + 1), mass n k) * Real.log n := (sum_mul ..).symm
    _ = _ := by rw [show ∑ k ∈ range (n + 1), mass n k = 1 from sum_b_mul_b n, one_mul]

private def mark (X k : ℕ) : ℝ := if k ≤ X then 1 else 0

private theorem sum_mark {n X : ℕ} (hX : X ≤ n) :
    ∑ k ∈ range (n + 1), mark X k * mass n k = ∑ k ∈ range (X + 1), mass n k := by
  simp only [mark, ite_mul, one_mul, zero_mul, ← sum_filter]
  apply sum_congr _ fun _ _ ↦ rfl
  ext k
  simp only [mem_filter, mem_range]
  omega

/-- Discard both end intervals. On the remainder both logarithmic factors are at least `L`. -/
private theorem convolution_lower {n X : ℕ} (hX : X ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (hmid : ∀ j : ℕ, X < j → L ≤ Real.log ((j : ℝ) + 1)) :
    L * (1 - 2 * ∑ k ∈ range (X + 1), mass n k) ≤ ∑ k ∈ range (n + 1), ρ k * ρ (n - k) := by
  have hp (k : ℕ) : L * mass n k ≤ ρ k * ρ (n - k) +
      L * (mark X k * mass n k + mark X (n - k) * mass n k) := by
    have hr := mul_nonneg (rho_nonneg k) (rho_nonneg (n-k))
    have hm := mul_nonneg hL (mass_nonneg n k)
    by_cases h₁ : k ≤ X
    · by_cases h₂ : n - k ≤ X <;> simp [mark, h₁, h₂, mul_add] <;> linarith only [hr, hm]
    by_cases h₂ : n - k ≤ X
    · simp only [mark, if_neg h₁, if_pos h₂, zero_mul, one_mul, zero_add]
      linarith only [hr]
    simp only [mark, if_neg h₁, if_neg h₂, zero_mul, add_zero, mul_zero, rho_pair]
    rw [mul_comm L]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg n k)
    calc
      L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (hmid k (by omega)))
        (Real.sqrt_le_sqrt (hmid (n - k) (by omega))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs := sum_le_sum (s := range (n + 1)) (fun k _ ↦ hp k)
  rw [← mul_sum, show ∑ k ∈ range (n + 1), mass n k = 1 from sum_b_mul_b n, mul_one,
    sum_add_distrib, ← mul_sum, sum_add_distrib, mass_reflect n (mark X), sum_mark hX] at hs
  linarith

/-- A two-parameter finite lower bound: first take `n` large for fixed `t`, then take `t` large. -/
theorem rho_convolution_lower {n t : ℕ} (ht : 2 ≤ t) (hn : t ≤ n) :
    (1 - Real.log t / Real.log n) * (1 - 4 * Real.sqrt (2 / (t : ℝ))) ≤
      (∑ k ∈ range (n + 1), ρ k * ρ (n - k)) / Real.log n := by
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL : 0 ≤ Real.log n - Real.log t := sub_nonneg.mpr (Real.log_le_log ht₀ (by exact_mod_cast hn))
  have hm (j : ℕ) (hj : n / t < j) : Real.log n - Real.log t ≤ Real.log ((j : ℝ) + 1) := by
    rw [← Real.log_div hn₀.ne' ht₀.ne']
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ ht₀).mpr
    have h : n < j * t := (Nat.div_lt_iff_lt_mul (by omega)).mp hj
    have h' : (n : ℝ) < j * t := by exact_mod_cast h
    linarith only [h', ht₀]
  have hsize : (((n / t : ℕ) : ℝ) + 1) / n ≤ 2 / (t : ℝ) := by
    apply (div_le_div_iff₀ hn₀ ht₀).mpr
    have h : (t : ℝ) * ((n / t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n t
    linarith only [h, show (t : ℝ) ≤ n by exact_mod_cast hn]
  have htail : (∑ k ∈ range (n / t + 1), mass n k) ≤ 2 * Real.sqrt (2 / (t : ℝ)) :=
    (b_tail_le (show 0 < n by omega) (Nat.div_le_div_left ht (by decide))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsize) (by norm_num))
  apply (le_div_iff₀ hl).mpr
  calc
    _ = (Real.log n - Real.log t) * (1 - 4 * Real.sqrt (2 / (t : ℝ))) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith only [htail]) hL).trans
      (convolution_lower (Nat.div_le_self n t) hL hm)

/-- The logarithmically weighted self-convolution has leading coefficient exactly one. -/
theorem tendsto_rho_convolution : Tendsto
    (fun n : ℕ ↦ (∑ k ∈ range (n + 1), ρ k * ρ (n - k)) / Real.log n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    have htlim : Tendsto (fun t : ℕ ↦ 1 - 4 * Real.sqrt (2 / (t : ℝ))) atTop (𝓝 1) := by
      simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).sqrt.const_mul 4).const_sub 1)
    obtain ⟨t, hut, ht⟩ := ((htlim.eventually_const_lt hu).and (eventually_ge_atTop 2)).exists
    have hnlim : Tendsto (fun n : ℕ ↦ (1 - Real.log t / Real.log n) * (1 - 4 * Real.sqrt (2 / (t : ℝ))))
        atTop (𝓝 (1 - 4 * Real.sqrt (2 / (t : ℝ)))) := by
      have hz : Tendsto (fun n : ℕ ↦ Real.log t / Real.log n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using (hz.const_sub 1).mul_const (1 - 4 * Real.sqrt (2 / (t : ℝ)))
    filter_upwards [hnlim.eventually_const_lt hut, eventually_ge_atTop t] with n hn hnt
    exact hn.trans_le (rho_convolution_lower ht hnt)
  · intro u hu
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact ((div_le_one hl).mpr (rho_convolution_le n)).trans_lt hu

end Erdos66.Kernel
