import FormalConjecturesUtil
import Submission.Linear
import Submission.General

/-!
# Erdős Problem 975 — Degree 2 (Irreducible Quadratics) and Hyperbola Engine

This module establishes the discrete Abel partial-summation bridge from average root counts
`N⁻¹ ∑_{d ≤ N} ρ_f(d) → α` to harmonic root sums `(log N)⁻¹ ∑_{d ≤ N} ρ_f(d)/d → α`,
general polynomial hyperbola divisor-counting bounds on intervals, and the sieve-free,
Kloosterman-free asymptotic proof of `Erdos975.erdos_975` for irreducible quadratic polynomials
(`f.natDegree = 2`, Scourfield 1961 / Hooley 1963 / McKee 1999) from `(∑_{d ≤ N} ρ_f(d))/N → α > 0`.
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Finset Topology

namespace Erdos975

/- Section 1: Discrete Abel partial summation for harmonic sums -/

/-- Exact discrete Abel summation identity on `1, ..., N` (`N ≥ 1`). -/
theorem sum_Icc_div_eq_abel (w : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, w d / (d : ℝ) =
      (∑ d ∈ Finset.Icc 1 N, w d) / (N : ℝ) +
        ∑ d ∈ Finset.Icc 1 (N - 1),
          (∑ k ∈ Finset.Icc 1 d, w k) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
  have hsplit_any : ∀ (k : ℕ) (g : ℕ → ℝ),
      ∑ d ∈ Finset.Icc 1 (k + 1), g d =
        (∑ d ∈ Finset.Icc 1 k, g d) + g (k + 1) := by
    intro k g
    have heq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [heq, Finset.sum_insert hnot, add_comm]
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [hsplit_any (k + 1) (fun d ↦ w d / (d : ℝ)), ih, hsplit_any (k + 1) w,
      hsplit_any k (fun d ↦ (∑ j ∈ Finset.Icc 1 d, w j) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)))]
    set S : ℝ := ∑ d ∈ Finset.Icc 1 (k + 1), w d
    set T : ℝ := ∑ d ∈ Finset.Icc 1 k,
      (∑ j ∈ Finset.Icc 1 d, w j) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    push_cast
    ring

/-- Harmonic numbers are nonnegative when cast to `ℝ`. -/
theorem harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ]
    push_cast
    positivity

/-- Shifted harmonic tail sum `∑_{d = M}^{N - 1} 1/(d + 1) = harmonic N - harmonic M` (`M ≥ 1`). -/
theorem sum_Icc_inv_succ_eq_harmonic_sub {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ d ∈ Finset.Icc M (N - 1), (((d + 1 : ℕ) : ℝ))⁻¹ =
      (harmonic N : ℝ) - (harmonic M : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc M (M - 1) = ∅ := by
      ext d
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    simp [hempty]
  | succ n hn ih =>
    have heq : Finset.Icc M (n + 1 - 1) = insert n (Finset.Icc M (n - 1)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n ∉ Finset.Icc M (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [heq, Finset.sum_insert hnot, ih, harmonic_succ]
    push_cast
    ring

/-- Discrete Abel Tauberian transfer: if `(∑_{d=1}^N w(d)) / N → α`, then
`(∑_{d=1}^N w(d)/d) / log N → α`. -/
theorem tendsto_harmonic_of_tendsto_cesaro {w : ℕ → ℝ} {α : ℝ}
    (hces : Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, w d) / (N : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, w d / (d : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hces) δ hδ
  let M : ℕ := max M₀ 2
  let A : ℕ → ℝ := fun n ↦ ∑ d ∈ Finset.Icc 1 n, w d
  have hA_bounds : ∀ d ≥ M, (α - δ) * (d : ℝ) ≤ A d ∧ A d ≤ (α + δ) * (d : ℝ) := by
    intro d hd
    have hd0 : M₀ ≤ d := le_trans (le_max_left _ _) hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 2 ≤ d := le_trans (le_max_right _ _) hd
      positivity
    have hdist : |A d / (d : ℝ) - α| < δ := by
      simpa [Real.dist_eq, A] using hM₀ d hd0
    rw [abs_lt] at hdist
    constructor
    · have h1 : α - δ < A d / (d : ℝ) := by linarith [hdist.1]
      exact ((lt_div_iff₀ hd_pos).mp h1).le
    · have h2 : A d / (d : ℝ) < α + δ := by linarith [hdist.2]
      exact ((div_lt_iff₀ hd_pos).mp h2).le
  let C_init : ℝ := ∑ d ∈ Finset.Icc 1 (M - 1), |A d| / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
  let B_const : ℝ := C_init + (|α| + δ + 1) * ((harmonic M : ℝ) + 3) + 1
  have hB_pos : 0 < B_const := by
    have hC_nonneg : 0 ≤ C_init :=
      Finset.sum_nonneg fun d _ ↦ div_nonneg (abs_nonneg _) (by positivity)
    have hharm_nonneg : 0 ≤ (harmonic M : ℝ) := harmonic_cast_nonneg M
    positivity
  -- Choose `N₁` large enough so `M + 1 ≤ N₁` and `B_const / log N < δ` for `N ≥ N₁`
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_atTop.mp hlog_atTop) (B_const / δ + 1))
  refine ⟨max N₁ (M + 1), fun N hN ↦ ?_⟩
  have hNM : M + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hMN_le : M ≤ N := by omega
  have hN_ge3 : 3 ≤ N := by
    have : 2 ≤ M := le_max_right _ _
    omega
  have hlog_gt : B_const / δ < Real.log (N : ℝ) := by
    have := hN₁ N (le_trans (le_max_left _ _) hN)
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans (div_pos hB_pos hδ) hlog_gt
  rw [Real.dist_eq]
  -- Decompose `∑_{d=1}^N w(d)/d` via `sum_Icc_div_eq_abel`
  have habel := sum_Icc_div_eq_abel w (by omega : 1 ≤ N)
  change ∑ d ∈ Finset.Icc 1 N, w d / (d : ℝ) =
    A N / (N : ℝ) + ∑ d ∈ Finset.Icc 1 (N - 1), A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) at habel
  have hsplit_sum :
      ∑ d ∈ Finset.Icc 1 (N - 1), A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) =
        (∑ d ∈ Finset.Icc 1 (M - 1), A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))) +
          ∑ d ∈ Finset.Icc M (N - 1), A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
    have hunion : Finset.Icc 1 (N - 1) = Finset.Icc 1 (M - 1) ∪ Finset.Icc M (N - 1) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M (N - 1)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_Icc] at hd1 hd2
      omega
    rw [hunion, Finset.sum_union hdisj]
  set S_init := ∑ d ∈ Finset.Icc 1 (M - 1), A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
  set S_tail := ∑ d ∈ Finset.Icc M (N - 1), A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
  have hS_init_abs : |S_init| ≤ C_init := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) * ((d + 1 : ℕ) : ℝ) := by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      positivity
    rw [abs_div, abs_of_pos hd_pos]
  -- Sandwich `S_tail` using `hA_bounds`
  have hM_ge1 : 1 ≤ M := le_trans (by omega : 1 ≤ 2) (le_max_right _ _)
  have htail_lo : (α - δ) * ((harmonic N : ℝ) - (harmonic M : ℝ)) ≤ S_tail := by
    rw [← sum_Icc_inv_succ_eq_harmonic_sub hM_ge1 hMN_le, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdM : M ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 2 ≤ d := le_trans (le_max_right _ _) hdM
      positivity
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hlo := (hA_bounds d hdM).1
    calc
      (α - δ) * (((d + 1 : ℕ) : ℝ))⁻¹
          = ((α - δ) * (d : ℝ)) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) := by
            field_simp [hd_pos.ne', hd1_pos.ne']
      _ ≤ A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hlo (by positivity)
  have htail_hi : S_tail ≤ (α + δ) * ((harmonic N : ℝ) - (harmonic M : ℝ)) := by
    rw [← sum_Icc_inv_succ_eq_harmonic_sub hM_ge1 hMN_le, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdM : M ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 2 ≤ d := le_trans (le_max_right _ _) hdM
      positivity
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hhi := (hA_bounds d hdM).2
    calc
      A d / ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
          ≤ ((α + δ) * (d : ℝ)) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hhi (by positivity)
      _ = (α + δ) * (((d + 1 : ℕ) : ℝ))⁻¹ := by
            field_simp [hd_pos.ne', hd1_pos.ne']
  -- Harmonic vs `log N` bounds
  have hharm_lo : Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N)
    exact le_trans h1 (log_add_one_le_harmonic N)
  have hharm_hi : (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
  have hAN_abs : |A N / (N : ℝ)| ≤ |α| + δ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hb := hA_bounds N hMN_le
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hN_pos]
      nlinarith [neg_abs_le α]
    · rw [div_le_iff₀ hN_pos]
      nlinarith [le_abs_self α]
  have hharmM_nonneg : 0 ≤ (harmonic M : ℝ) := harmonic_cast_nonneg M
  -- Combine into `|(∑ w d / d) - α * log N| ≤ δ * log N + B_const`
  have hdiff_abs :
      |(∑ d ∈ Finset.Icc 1 N, w d / (d : ℝ)) - α * Real.log (N : ℝ)| ≤
        δ * Real.log (N : ℝ) + B_const := by
    rw [habel, hsplit_sum, abs_le]
    have h_abs_init := abs_le.mp hS_init_abs
    have h_abs_AN := abs_le.mp hAN_abs
    -- Bound `(harmonic N - harmonic M) - log N` in `[-harmonic M, 1]`:
    have hH_sub_lo : -(harmonic M : ℝ) ≤ (harmonic N : ℝ) - (harmonic M : ℝ) - Real.log (N : ℝ) := by
      linarith
    have hH_sub_hi : (harmonic N : ℝ) - (harmonic M : ℝ) - Real.log (N : ℝ) ≤ 1 := by
      linarith
    have hH_nonneg : 0 ≤ (harmonic N : ℝ) - (harmonic M : ℝ) := by
      rw [← sum_Icc_inv_succ_eq_harmonic_sub hM_ge1 hMN_le]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    constructor
    · -- Lower bound on `A N / N + S_init + S_tail - α * log N`:
      have hα_rem :
          -((|α| + δ) * ((harmonic M : ℝ) + 1)) ≤
            (α - δ) * ((harmonic N : ℝ) - (harmonic M : ℝ)) - (α - δ) * Real.log (N : ℝ) := by
        have hrew :
            (α - δ) * ((harmonic N : ℝ) - (harmonic M : ℝ)) - (α - δ) * Real.log (N : ℝ) =
              (α - δ) * ((harmonic N : ℝ) - (harmonic M : ℝ) - Real.log (N : ℝ)) := by ring
        rw [hrew]
        have habs1 : |α - δ| ≤ |α| + δ := by
          calc |α - δ| ≤ |α| + |δ| := abs_sub _ _
            _ = |α| + δ := by rw [abs_of_pos hδ]
        have habs2 : |(harmonic N : ℝ) - (harmonic M : ℝ) - Real.log (N : ℝ)| ≤
            (harmonic M : ℝ) + 1 := by
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have hprod := mul_le_mul habs1 habs2 (abs_nonneg _) (by positivity)
        rw [← abs_mul] at hprod
        exact le_trans (neg_le_neg hprod) (neg_abs_le _)
      dsimp [B_const]
      linarith
    · -- Upper bound on `A N / N + S_init + S_tail - α * log N`:
      have hα_rem :
          (α + δ) * ((harmonic N : ℝ) - (harmonic M : ℝ)) - (α + δ) * Real.log (N : ℝ) ≤
            (|α| + δ) * ((harmonic M : ℝ) + 1) := by
        have hrew :
            (α + δ) * ((harmonic N : ℝ) - (harmonic M : ℝ)) - (α + δ) * Real.log (N : ℝ) =
              (α + δ) * ((harmonic N : ℝ) - (harmonic M : ℝ) - Real.log (N : ℝ)) := by ring
        rw [hrew]
        have habs1 : |α + δ| ≤ |α| + δ := by
          calc |α + δ| ≤ |α| + |δ| := abs_add_le _ _
            _ = |α| + δ := by rw [abs_of_pos hδ]
        have habs2 : |(harmonic N : ℝ) - (harmonic M : ℝ) - Real.log (N : ℝ)| ≤
            (harmonic M : ℝ) + 1 := by
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        have hprod := mul_le_mul habs1 habs2 (abs_nonneg _) (by positivity)
        rw [← abs_mul] at hprod
        exact le_trans (le_abs_self _) hprod
      dsimp [B_const]
      linarith
  have hdiv_eq :
      (∑ d ∈ Finset.Icc 1 N, w d / (d : ℝ)) / Real.log (N : ℝ) - α =
        ((∑ d ∈ Finset.Icc 1 N, w d / (d : ℝ)) - α * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
    field_simp [hlog_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hlog_pos]
  have hB_lt : B_const / Real.log (N : ℝ) < δ := by
    rw [div_lt_iff₀ hlog_pos]
    have := (div_lt_iff₀ hδ).mp hlog_gt
    linarith
  calc
    |(∑ d ∈ Finset.Icc 1 N, w d / (d : ℝ)) - α * Real.log (N : ℝ)| / Real.log (N : ℝ)
        ≤ (δ * Real.log (N : ℝ) + B_const) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hdiff_abs hlog_pos.le
    _ = δ + B_const / Real.log (N : ℝ) := by field_simp [hlog_pos.ne']
    _ < δ + δ := by linarith
    _ < ε := by dsimp [δ]; linarith

/- Section 2: General polynomial hyperbola double-sum bounds -/

/-- General upper bound on `∑_{n ∈ [L, N]} #(smallDivs ⌊f(n)⌋₊)` when `Nat.sqrt ⌊f(n)⌋₊ ≤ D`
for all `n ∈ [L, N]`. -/
theorem sum_smallDivs_eval_upper (f : ℤ[X]) {L N D : ℕ} (hLN : L ≤ N)
    (hpos : ∀ n ∈ Finset.Icc L N, 1 ≤ f.eval (n : ℤ))
    (hsqrt : ∀ n ∈ Finset.Icc L N, Nat.sqrt ⌊f.eval (n : ℤ)⌋₊ ≤ D) :
    (∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ)) ≤
      ((N + 1 - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)) +
        ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) := by
  have hmem : ∀ n ∈ Finset.Icc L N, ∀ d ∈ smallDivs ⌊f.eval (n : ℤ)⌋₊,
      d ∈ Finset.Icc 1 D ∧ (d : ℤ) ∣ f.eval (n : ℤ) := by
    intro n hn d hd
    have hfn_pos : 1 ≤ f.eval (n : ℤ) := hpos n hn
    have hm_cast : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) = f.eval (n : ℤ) :=
      cast_natFloor_int_of_nonneg (by omega)
    simp only [smallDivs, Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
    have hd_le : d ≤ D := le_trans (Nat.le_sqrt.mpr hd.2) (hsqrt n hn)
    have hdvd_z : (d : ℤ) ∣ f.eval (n : ℤ) := by
      rw [← hm_cast]
      exact Int.natCast_dvd_natCast.mpr hd.1.1
    exact ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hdvd_z⟩
  have hsub_n : ∀ n ∈ Finset.Icc L N,
      smallDivs ⌊f.eval (n : ℤ)⌋₊ ⊆
        (Finset.Icc 1 D).filter (fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) := by
    intro n hn d hd
    exact Finset.mem_filter.mpr (hmem n hn d hd)
  have hswap :
      (∑ n ∈ Finset.Icc L N,
          (#((Finset.Icc 1 D).filter fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ)) =
        ∑ d ∈ Finset.Icc 1 D,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
    norm_cast
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc
    (∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ))
        ≤ ∑ n ∈ Finset.Icc L N,
            (#((Finset.Icc 1 D).filter fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact_mod_cast Finset.card_le_card (hsub_n n hn)
    _ = ∑ d ∈ Finset.Icc 1 D,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := hswap
    _ ≤ ∑ d ∈ Finset.Icc 1 D,
          ((((N + 1 - L : ℕ) : ℝ) / (d : ℝ) + 1) * (modRootCount f d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          exact (card_Icc_dvd_eval_bounds f (Finset.mem_Icc.mp hd).1 hLN).2
    _ = ((N + 1 - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)) +
          ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring

/-- General lower bound on `∑_{n ∈ [L, N]} #(smallDivs ⌊f(n)⌋₊)` when `D ≤ Nat.sqrt ⌊f(n)⌋₊`
for all `n ∈ [L, N]`. -/
theorem sum_smallDivs_eval_lower (f : ℤ[X]) {L N D : ℕ} (hLN : L ≤ N)
    (hpos : ∀ n ∈ Finset.Icc L N, 1 ≤ f.eval (n : ℤ))
    (hsqrt : ∀ n ∈ Finset.Icc L N, D ≤ Nat.sqrt ⌊f.eval (n : ℤ)⌋₊) :
    ((N + 1 - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) ≤
      ∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
  have hsub_n : ∀ n ∈ Finset.Icc L N,
      (Finset.Icc 1 D).filter (fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) ⊆
        smallDivs ⌊f.eval (n : ℤ)⌋₊ := by
    intro n hn d hd
    have hfn_pos : 1 ≤ f.eval (n : ℤ) := hpos n hn
    have hm_cast : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) = f.eval (n : ℤ) :=
      cast_natFloor_int_of_nonneg (by omega)
    have hm_ne : ⌊f.eval (n : ℤ)⌋₊ ≠ 0 := by
      rw [natFloor_int_eq_toNat]
      omega
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hdvd_nat : d ∣ ⌊f.eval (n : ℤ)⌋₊ := by
      refine Int.natCast_dvd_natCast.mp ?_
      rw [hm_cast]
      exact hd.2
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdvd_nat, hm_ne⟩,
        Nat.le_sqrt.mp (le_trans hd.1.2 (hsqrt n hn))⟩
  have hswap :
      (∑ d ∈ Finset.Icc 1 D,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ)) =
        ∑ n ∈ Finset.Icc L N,
          (#((Finset.Icc 1 D).filter fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
    norm_cast
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc
    ((N + 1 - L : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ)
        = ∑ d ∈ Finset.Icc 1 D,
            ((((N + 1 - L : ℕ) : ℝ) / (d : ℝ) - 1) * (modRootCount f d : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          ring
    _ ≤ ∑ d ∈ Finset.Icc 1 D,
          (#((Finset.Icc L N).filter fun n : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          exact (card_Icc_dvd_eval_bounds f (Finset.mem_Icc.mp hd).1 hLN).1
    _ = ∑ n ∈ Finset.Icc L N,
          (#((Finset.Icc 1 D).filter fun d : ℕ ↦ (d : ℤ) ∣ f.eval (n : ℤ)) : ℝ) := hswap
    _ ≤ ∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact_mod_cast Finset.card_le_card (hsub_n n hn)

/- Section 3: Degree-2 asymptotic proof from `(∑_{d ≤ N} ρ_f(d)) / N → α > 0` -/

/-- Logarithmic scale limits `log (2 * A * ⌊x⌋₊) / log x → 1` and
`log (⌊x / log x⌋₊ / 2) / log x → 1` as `x → ∞`. -/
theorem tendsto_log_mul_floor_div_log {C : ℕ} (hC : 1 ≤ C) :
    Tendsto (fun x : ℝ ↦ Real.log (((C * ⌊x⌋₊ : ℕ) : ℝ)) / Real.log x) atTop (𝓝 1) := by
  have h_eq : ∀ᶠ x : ℝ in atTop,
      Real.log (((C * ⌊x⌋₊ : ℕ) : ℝ)) / Real.log x =
        Real.log (C : ℝ) / Real.log x + Real.log (⌊x⌋₊ : ℝ) / Real.log x := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hC_ne : (C : ℝ) ≠ 0 := by positivity
    have hfl_ne : (⌊x⌋₊ : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Real.log_mul hC_ne hfl_ne, add_div]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  -- `Real.log C / Real.log x → 0` and `Real.log ⌊x⌋₊ / Real.log x → 1`
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (C : ℝ) / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul tendsto_inv_log_atTop
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
    have hlo : Tendsto (fun x : ℝ ↦ (Real.log x - Real.log 2) / Real.log x) atTop (𝓝 1) := by
      have heq2 : ∀ᶠ x : ℝ in atTop,
          (Real.log x - Real.log 2) / Real.log x = 1 - Real.log 2 * (Real.log x)⁻¹ := by
        filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
        have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
        field_simp [hlog_ne]
      refine Tendsto.congr' (EventuallyEq.symm heq2) ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hx2 : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
        have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
        linarith
      have hlog_le : Real.log x - Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := by
        have heq_div : Real.log (x / 2) = Real.log x - Real.log 2 :=
          Real.log_div (by linarith) (by positivity)
        rw [← heq_div]
        exact Real.log_le_log (by linarith) hx2
      exact div_le_div_of_nonneg_right hlog_le hlog_pos.le
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
        have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
        positivity
      have hle : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log hfl_pos (Nat.floor_le (by linarith))
      exact (div_le_one hlog_pos).mpr hle
  simpa using h1.add h2

theorem tendsto_log_half_floor_div_log_div_log :
    Tendsto (fun x : ℝ ↦ Real.log (((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  have hlo_lim :
      Tendsto (fun x : ℝ ↦
        1 - Real.log (Real.log x) / Real.log x - Real.log 8 * (Real.log x)⁻¹)
        atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - Real.log (Real.log x) / Real.log x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub tendsto_log_log_div_log_atTop
    have h2 : Tendsto (fun x : ℝ ↦ Real.log 8 * (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_inv_log_atTop
    simpa using h1.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · -- Eventually `x / (8 * log x) ≤ ⌊x / log x⌋₊ / 2`
    filter_upwards [(tendsto_atTop.mp tendsto_div_log_atTop) 8,
      eventually_ge_atTop (3 : ℝ)] with x hx_div hx3
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    let L : ℕ := ⌊x / Real.log x⌋₊
    have hL_ge8 : 8 ≤ L := Nat.le_floor hx_div
    have hL_gt : x / Real.log x - 1 < (L : ℝ) := Nat.sub_one_lt_floor (x / Real.log x)
    have hdiv2 : 2 * (L / 2) + 1 ≥ L := by omega
    have hcast_lo : x / (8 * Real.log x) ≤ ((L / 2 : ℕ) : ℝ) := by
      have h1 : (L : ℝ) - 1 ≤ 2 * ((L / 2 : ℕ) : ℝ) := by
        have hnat : L ≤ 2 * (L / 2) + 1 := by omega
        have hc : (L : ℝ) ≤ (((2 * (L / 2) + 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
        push_cast at hc
        linarith
      have hdiv8 : x / (8 * Real.log x) = (x / Real.log x) / 8 := by ring
      linarith
    have hlog_le :
        Real.log x - Real.log (Real.log x) - Real.log 8 ≤
          Real.log (((L / 2 : ℕ) : ℝ)) := by
      have hpos_lhs : 0 < x / (8 * Real.log x) := by positivity
      have hlog_eq : Real.log (x / (8 * Real.log x)) =
          Real.log x - Real.log (Real.log x) - Real.log 8 := by
        rw [Real.log_div (by linarith) (by positivity),
          Real.log_mul (by positivity) hlog_pos.ne']
        ring
      rw [← hlog_eq]
      exact Real.log_le_log hpos_lhs hcast_lo
    calc
      1 - Real.log (Real.log x) / Real.log x - Real.log 8 * (Real.log x)⁻¹
          = (Real.log x - Real.log (Real.log x) - Real.log 8) / Real.log x := by
            field_simp [hlog_pos.ne']
      _ ≤ Real.log (((L / 2 : ℕ) : ℝ)) / Real.log x :=
            div_le_div_of_nonneg_right hlog_le hlog_pos.le
  · filter_upwards [(tendsto_atTop.mp tendsto_div_log_atTop) 4,
      eventually_ge_atTop (3 : ℝ)] with x hx_div hx3
    have hlog_ge1 : 1 ≤ Real.log x := by
      have hexp : Real.exp 1 < 3 := by
        have := Real.exp_one_lt_d9
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlog_pos : 0 < Real.log x := by linarith
    let L : ℕ := ⌊x / Real.log x⌋₊
    have hL_ge4 : 4 ≤ L := Nat.le_floor hx_div
    have hpos_half : (0 : ℝ) < ((L / 2 : ℕ) : ℝ) := by
      have : 2 ≤ L / 2 := by omega
      positivity
    have hle_x : ((L / 2 : ℕ) : ℝ) ≤ x := by
      have h1 : ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L 2
      have h2 : (L : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
      have h3 : x / Real.log x ≤ x := div_le_self (by linarith) hlog_ge1
      linarith
    exact (div_le_one hlog_pos).mpr (Real.log_le_log hpos_half hle_x)

/-- Uniform linear and logarithmic-harmonic upper bounds deduced from Cesàro convergence
`(∑_{d=1}^N ρ_f(d)) / N → α`. -/
theorem modRoot_sum_and_harmonic_le (f : ℤ[X]) {α : ℝ}
    (hsum : Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (modRootCount f d : ℝ)) / (N : ℝ))
      atTop (𝓝 α)) :
    ∃ B₀ : ℝ, 0 < B₀ ∧
      (∀ D : ℕ, 1 ≤ D → ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) ≤ B₀ * (D : ℝ)) ∧
      (∀ D : ℕ, 1 ≤ D →
        ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ) ≤ B₀ * (2 + Real.log (D : ℝ))) := by
  obtain ⟨D₀, hD₀⟩ := (Metric.tendsto_atTop.mp hsum) 1 zero_lt_one
  let B₀ : ℝ := (|α| + 1) + ∑ d ∈ Finset.Icc 1 D₀, (modRootCount f d : ℝ)
  have hB₀_pos : 0 < B₀ := by
    have : 0 ≤ ∑ d ∈ Finset.Icc 1 D₀, (modRootCount f d : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have hR_le : ∀ D : ℕ, 1 ≤ D → ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) ≤ B₀ * (D : ℝ) := by
    intro D hD1
    by_cases hD : D₀ ≤ D
    · have hdist := hD₀ D hD
      rw [Real.dist_eq, abs_lt] at hdist
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have hlt2 : (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ)) / (D : ℝ) < α + 1 := by
        linarith [hdist.2]
      have hlt := (div_lt_iff₀ hD_pos).mp hlt2
      have hsum_nonneg : 0 ≤ ∑ d ∈ Finset.Icc 1 D₀, (modRootCount f d : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hB_ge : |α| + 1 ≤ B₀ := by dsimp [B₀]; linarith
      have hmul : (|α| + 1) * (D : ℝ) ≤ B₀ * (D : ℝ) :=
        mul_le_mul_of_nonneg_right hB_ge hD_pos.le
      nlinarith [le_abs_self α]
    · have hsub : Finset.Icc 1 D ⊆ Finset.Icc 1 D₀ := Finset.Icc_subset_Icc_right (by omega)
      have hle : ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) ≤
          ∑ d ∈ Finset.Icc 1 D₀, (modRootCount f d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have h1 : B₀ ≤ B₀ * (D : ℝ) := le_mul_of_one_le_right hB₀_pos.le (by exact_mod_cast hD1)
      dsimp [B₀] at h1 ⊢
      linarith [abs_nonneg α]
  have hH_le : ∀ D : ℕ, 1 ≤ D →
      ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ) ≤
        B₀ * (2 + Real.log (D : ℝ)) := by
    intro D hD1
    rw [sum_Icc_div_eq_abel (fun d ↦ (modRootCount f d : ℝ)) hD1]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have h1 : (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ)) / (D : ℝ) ≤ B₀ := by
      rw [div_le_iff₀ hD_pos]
      exact hR_le D hD1
    have h2 :
        ∑ d ∈ Finset.Icc 1 (D - 1),
            (∑ k ∈ Finset.Icc 1 d, (modRootCount f k : ℝ)) /
              ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
          B₀ * (1 + Real.log (D : ℝ)) := by
      calc
        ∑ d ∈ Finset.Icc 1 (D - 1),
            (∑ k ∈ Finset.Icc 1 d, (modRootCount f k : ℝ)) /
              ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
            ≤ ∑ d ∈ Finset.Icc 1 (D - 1), B₀ * (((d + 1 : ℕ) : ℝ))⁻¹ := by
              refine Finset.sum_le_sum fun d hd ↦ ?_
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
              have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
              calc
                (∑ k ∈ Finset.Icc 1 d, (modRootCount f k : ℝ)) /
                    ((d : ℝ) * ((d + 1 : ℕ) : ℝ))
                    ≤ (B₀ * (d : ℝ)) / ((d : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
                      div_le_div_of_nonneg_right (hR_le d hd1) (by positivity)
                _ = B₀ * (((d + 1 : ℕ) : ℝ))⁻¹ := by field_simp [hd_pos.ne', hd1_pos.ne']
        _ = B₀ * ((harmonic D : ℝ) - (harmonic 1 : ℝ)) := by
              rw [← Finset.mul_sum, sum_Icc_inv_succ_eq_harmonic_sub (le_refl 1) hD1]
        _ ≤ B₀ * (harmonic D : ℝ) := by
              have h1_pos : 0 ≤ (harmonic 1 : ℝ) := harmonic_cast_nonneg 1
              nlinarith
        _ ≤ B₀ * (1 + Real.log (D : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) hB₀_pos.le
    linarith
  exact ⟨B₀, hB₀_pos, hR_le, hH_le⟩

/-- Lower squeeze limit for the quadratic divisor sum at `D_lo = ⌊x / log x⌋₊ / 2`. -/
theorem quadratic_lower_squeeze_tendsto (f : ℤ[X]) {α B₀ : ℝ} (hB₀_pos : 0 < B₀)
    (hharm : Tendsto (fun D : ℕ ↦
      (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)) / Real.log (D : ℝ))
      atTop (𝓝 α))
    (hR_le : ∀ D : ℕ, 1 ≤ D → ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) ≤ B₀ * (D : ℝ)) :
    Tendsto (fun x : ℝ ↦
      (2 * (x - x / Real.log x - 2) *
          (∑ d ∈ Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2), (modRootCount f d : ℝ) / (d : ℝ)) -
        2 * (∑ d ∈ Finset.Icc 1 (⌊x / Real.log x⌋₊ / 2), (modRootCount f d : ℝ)) - x) /
        (x * Real.log x)) atTop (𝓝 (2 * α)) := by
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
  have hfac_lo :
      Tendsto (fun x : ℝ ↦ 2 * (x - x / Real.log x - 2) / x) atTop (𝓝 2) := by
    have heq : ∀ᶠ x : ℝ in atTop,
        2 * (x - x / Real.log x - 2) / x =
          2 * (1 - (Real.log x)⁻¹ - 2 * x⁻¹) := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hx_ne : x ≠ 0 := by linarith
      field_simp [hx_ne]
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - (Real.log x)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub tendsto_inv_log_atTop
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun x : ℝ ↦ 2 * x⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa using tendsto_const_nhds.mul hinv
    simpa using tendsto_const_nhds.mul (h1.sub h2)
  have hrem_lo :
      Tendsto (fun x : ℝ ↦
        (2 * R_fn (⌊x / Real.log x⌋₊ / 2) + x) / (x * Real.log x)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (by simpa using (tendsto_const_nhds (x := 2 * B₀ + 1)).mul tendsto_inv_log_atTop)
    · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hR_nonneg : 0 ≤ R_fn (⌊x / Real.log x⌋₊ / 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      positivity
    · filter_upwards [(tendsto_atTop.mp hD_lo_atTop) 1,
        eventually_ge_atTop (3 : ℝ)] with x hxD hx3
      have hlog_ge1 : 1 ≤ Real.log x := by
        have := Real.exp_one_lt_d9
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith)
      have hlog_pos : 0 < Real.log x := by linarith
      have hR_bound : R_fn (⌊x / Real.log x⌋₊ / 2) ≤ B₀ * x := by
        have h1 := hR_le _ hxD
        have h2 : ((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ) ≤ x := by
          have ha : ((⌊x / Real.log x⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊x / Real.log x⌋₊ : ℝ) := by
            exact_mod_cast Nat.div_le_self _ 2
          have hb : (⌊x / Real.log x⌋₊ : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
          have hc : x / Real.log x ≤ x := div_le_self (by linarith) hlog_ge1
          linarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hB₀_pos.le)
      calc
        (2 * R_fn (⌊x / Real.log x⌋₊ / 2) + x) / (x * Real.log x)
            ≤ (2 * (B₀ * x) + x) / (x * Real.log x) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              linarith
        _ = (2 * B₀ + 1) * (Real.log x)⁻¹ := by
              have hx_ne : x ≠ 0 := by linarith
              field_simp [hx_ne, hlog_pos.ne']
  have hW_eq : ∀ᶠ x : ℝ in atTop,
      (2 * (x - x / Real.log x - 2) * H_fn (⌊x / Real.log x⌋₊ / 2) -
        2 * R_fn (⌊x / Real.log x⌋₊ / 2) - x) / (x * Real.log x) =
        (2 * (x - x / Real.log x - 2) / x) *
          (H_fn (⌊x / Real.log x⌋₊ / 2) / Real.log x) -
        (2 * R_fn (⌊x / Real.log x⌋₊ / 2) + x) / (x * Real.log x) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := by linarith
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx_ne, hlog_ne]
    ring
  simpa using Tendsto.congr' (EventuallyEq.symm hW_eq) ((hfac_lo.mul hH_lo).sub hrem_lo)

/-- Upper squeeze limit for the quadratic divisor sum at `D_hi = 2 * A * ⌊x⌋₊`. -/
theorem quadratic_upper_squeeze_tendsto (f : ℤ[X]) {A : ℕ} (hA_pos : 1 ≤ A)
    {C_init0 : ℝ} (hC0_nonneg : 0 ≤ C_init0) {α B₀ : ℝ} (hB₀_pos : 0 < B₀)
    (hharm : Tendsto (fun D : ℕ ↦
      (∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)) / Real.log (D : ℝ))
      atTop (𝓝 α))
    (hR_le : ∀ D : ℕ, 1 ≤ D → ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) ≤ B₀ * (D : ℝ)) :
    Tendsto (fun x : ℝ ↦
      (C_init0 +
        2 * ((⌊x / Real.log x⌋₊ + 1 : ℕ) : ℝ) *
          B₀ * (2 + Real.log (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ))) +
        2 * B₀ * (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ)) +
        2 * x * (∑ d ∈ Finset.Icc 1 (2 * A * ⌊x⌋₊), (modRootCount f d : ℝ) / (d : ℝ)) +
        2 * (∑ d ∈ Finset.Icc 1 (2 * A * ⌊x⌋₊), (modRootCount f d : ℝ))) /
        (x * Real.log x)) atTop (𝓝 (2 * α)) := by
  let H_fn : ℕ → ℝ := fun D ↦ ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)
  let R_fn : ℕ → ℝ := fun D ↦ ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ)
  have hD_hi_atTop : Tendsto (fun x : ℝ ↦ 2 * A * ⌊x⌋₊) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop ((b + 1 : ℕ) : ℝ)] with x hx
    have hfl : b + 1 ≤ ⌊x⌋₊ := Nat.le_floor hx
    nlinarith
  have hH_hi :
      Tendsto (fun x : ℝ ↦ H_fn (2 * A * ⌊x⌋₊) / Real.log x) atTop (𝓝 α) := by
    have h2A : 1 ≤ 2 * A := by omega
    have hprod := (hharm.comp hD_hi_atTop).mul (tendsto_log_mul_floor_div_log h2A)
    have heq : ∀ᶠ x : ℝ in atTop,
        (H_fn (2 * A * ⌊x⌋₊) / Real.log (((2 * A * ⌊x⌋₊ : ℕ) : ℝ))) *
          (Real.log (((2 * A * ⌊x⌋₊ : ℕ) : ℝ)) / Real.log x) =
        H_fn (2 * A * ⌊x⌋₊) / Real.log x := by
      filter_upwards [(tendsto_atTop.mp hD_hi_atTop) 3] with x hx
      have hlog_ne : Real.log (((2 * A * ⌊x⌋₊ : ℕ) : ℝ)) ≠ 0 := by
        refine (Real.log_pos ?_).ne'
        have : (3 : ℝ) ≤ ((2 * A * ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hx
        linarith
      field_simp [hlog_ne]
    simpa [mul_one] using Tendsto.congr' heq hprod
  have herr_hi :
      Tendsto (fun x : ℝ ↦
        (C_init0 +
          2 * ((⌊x / Real.log x⌋₊ + 1 : ℕ) : ℝ) *
            B₀ * (2 + Real.log (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ))) +
          2 * B₀ * (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ)) +
          2 * R_fn (2 * A * ⌊x⌋₊)) / (x * Real.log x)) atTop (𝓝 0) := by
    let C_big : ℝ := C_init0 + 16 * B₀ + 8 * B₀ * (A : ℝ)
    refine squeeze_zero' ?_ ?_
      (by simpa using (tendsto_const_nhds (x := C_big)).mul tendsto_inv_log_atTop)
    · filter_upwards [(tendsto_atTop.mp tendsto_div_log_atTop) 2,
        eventually_ge_atTop (3 : ℝ)] with x hx_div hx3
      have hR_nonneg : 0 ≤ R_fn (2 * A * ⌊x⌋₊) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hL_ge2 : 2 ≤ ⌊x / Real.log x⌋₊ := Nat.le_floor hx_div
      have h2AL_ge1 : (1 : ℝ) ≤ ((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ) := by
        have : 1 ≤ 2 * A * ⌊x / Real.log x⌋₊ := by nlinarith
        exact_mod_cast this
      have hlog_nonneg : 0 ≤ Real.log (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ)) :=
        Real.log_nonneg h2AL_ge1
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
    · filter_upwards [(tendsto_atTop.mp tendsto_div_log_atTop) ((2 * A + 2 : ℕ) : ℝ),
        eventually_ge_atTop (max (3 : ℝ) ((2 * A : ℕ) : ℝ))] with x hx_div hx_ge
      have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx_ge
      have hx2A : ((2 * A : ℕ) : ℝ) ≤ x := le_trans (le_max_right _ _) hx_ge
      have hlog_ge1 : 1 ≤ Real.log x := by
        have := Real.exp_one_lt_d9
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith)
      have hlog_pos : 0 < Real.log x := by linarith
      let L : ℕ := ⌊x / Real.log x⌋₊
      have hL_ge : 2 * A + 2 ≤ L := Nat.le_floor hx_div
      have hL_le : (L : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
      have hLp1_le : ((L + 1 : ℕ) : ℝ) ≤ 2 * (x / Real.log x) := by
        have h1 : (1 : ℝ) ≤ x / Real.log x := by
          have hc : (2 : ℝ) ≤ ((2 * A + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * A + 2)
          linarith
        push_cast
        linarith
      have hL_le_x : (L : ℝ) ≤ x := le_trans hL_le (div_le_self (by linarith) hlog_ge1)
      have h2AL_le_sq : (((2 * A * L : ℕ) : ℝ)) ≤ x ^ 2 := by
        have hcast : (((2 * A * L : ℕ) : ℝ)) = (((2 * A : ℕ) : ℝ)) * (L : ℝ) := by
          push_cast; ring
        rw [hcast]
        nlinarith
      have hlog_2AL : Real.log (((2 * A * L : ℕ) : ℝ)) ≤ 2 * Real.log x := by
        have hpos : (0 : ℝ) < (((2 * A * L : ℕ) : ℝ)) := by
          have : 1 ≤ 2 * A * L := by nlinarith
          positivity
        calc
          Real.log (((2 * A * L : ℕ) : ℝ))
              ≤ Real.log (x ^ 2) := Real.log_le_log hpos h2AL_le_sq
          _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
      have hterm1 :
          2 * ((L + 1 : ℕ) : ℝ) * B₀ * (2 + Real.log (((2 * A * L : ℕ) : ℝ))) ≤
            16 * B₀ * x := by
        have h2_plus : 2 + Real.log (((2 * A * L : ℕ) : ℝ)) ≤ 4 * Real.log x := by linarith
        calc
          2 * ((L + 1 : ℕ) : ℝ) * B₀ * (2 + Real.log (((2 * A * L : ℕ) : ℝ)))
              ≤ 2 * (2 * (x / Real.log x)) * B₀ * (4 * Real.log x) := by
                have hlog_nn : 0 ≤ 2 + Real.log (((2 * A * L : ℕ) : ℝ)) := by
                  have h1 : (1 : ℝ) ≤ (((2 * A * L : ℕ) : ℝ)) := by
                    have : 1 ≤ 2 * A * L := by nlinarith
                    exact_mod_cast this
                  linarith [Real.log_nonneg h1]
                have ha : 2 * ((L + 1 : ℕ) : ℝ) * B₀ ≤ 2 * (2 * (x / Real.log x)) * B₀ := by
                  nlinarith
                exact mul_le_mul ha h2_plus hlog_nn (by positivity)
          _ = 16 * B₀ * x := by field_simp [hlog_pos.ne']; ring
      have hterm2 : 2 * B₀ * (((2 * A * L : ℕ) : ℝ)) ≤ 4 * B₀ * (A : ℝ) * x := by
        calc
          2 * B₀ * (((2 * A * L : ℕ) : ℝ))
              = (4 * B₀ * (A : ℝ)) * (L : ℝ) := by push_cast; ring
          _ ≤ (4 * B₀ * (A : ℝ)) * x :=
              mul_le_mul_of_nonneg_left hL_le_x (by positivity)
      have hterm3 : 2 * R_fn (2 * A * ⌊x⌋₊) ≤ 4 * B₀ * (A : ℝ) * x := by
        have hfl_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hD_ge1 : 1 ≤ 2 * A * ⌊x⌋₊ := by nlinarith
        have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
        calc
          2 * R_fn (2 * A * ⌊x⌋₊)
              ≤ 2 * (B₀ * (((2 * A * ⌊x⌋₊ : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (hR_le _ hD_ge1) (by positivity)
          _ = (4 * B₀ * (A : ℝ)) * (⌊x⌋₊ : ℝ) := by push_cast; ring
          _ ≤ (4 * B₀ * (A : ℝ)) * x :=
                mul_le_mul_of_nonneg_left hfl_le (by positivity)
      have hC0_le : C_init0 ≤ C_init0 * x := by nlinarith
      have hnum_le :
          C_init0 +
            2 * ((L + 1 : ℕ) : ℝ) * B₀ * (2 + Real.log (((2 * A * L : ℕ) : ℝ))) +
            2 * B₀ * (((2 * A * L : ℕ) : ℝ)) +
            2 * R_fn (2 * A * ⌊x⌋₊) ≤ C_big * x := by
        have hC_expand : C_big * x =
            C_init0 * x + 16 * B₀ * x + 4 * B₀ * (A : ℝ) * x + 4 * B₀ * (A : ℝ) * x := by
          dsimp [C_big]
          ring
        linarith
      calc
        (C_init0 +
            2 * ((L + 1 : ℕ) : ℝ) * B₀ * (2 + Real.log (((2 * A * L : ℕ) : ℝ))) +
            2 * B₀ * (((2 * A * L : ℕ) : ℝ)) +
            2 * R_fn (2 * A * ⌊x⌋₊)) / (x * Real.log x)
            ≤ (C_big * x) / (x * Real.log x) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = C_big * (Real.log x)⁻¹ := by
              have hx_ne : x ≠ 0 := by linarith
              field_simp [hx_ne, hlog_pos.ne']
  have hU_eq : ∀ᶠ x : ℝ in atTop,
      (C_init0 +
          2 * ((⌊x / Real.log x⌋₊ + 1 : ℕ) : ℝ) *
            B₀ * (2 + Real.log (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ))) +
          2 * B₀ * (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ)) +
          2 * x * H_fn (2 * A * ⌊x⌋₊) +
          2 * R_fn (2 * A * ⌊x⌋₊)) / (x * Real.log x) =
        (C_init0 +
            2 * ((⌊x / Real.log x⌋₊ + 1 : ℕ) : ℝ) *
              B₀ * (2 + Real.log (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ))) +
            2 * B₀ * (((2 * A * ⌊x / Real.log x⌋₊ : ℕ) : ℝ)) +
            2 * R_fn (2 * A * ⌊x⌋₊)) / (x * Real.log x) +
          2 * (H_fn (2 * A * ⌊x⌋₊) / Real.log x) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := by linarith
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx_ne, hlog_ne]
    ring
  simpa using Tendsto.congr' (EventuallyEq.symm hU_eq)
    (herr_hi.add (tendsto_const_nhds.mul hH_hi))

/-- Sieve-free, Kloosterman-free asymptotic proof of `Erdos975.erdos_975` for any quadratic
polynomial `f : ℤ[X]` (`f.natDegree = 2`) eventually `≥ 1` whose modular root counts satisfy
`(∑_{d ≤ N} ρ_f(d)) / N → α > 0`. -/
theorem erdos_975_of_natDegree_eq_two_of_modRoot_asymptotic
    (f : ℤ[X]) (hf2 : f.natDegree = 2)
    (hf_pos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    {α : ℝ} (hα : 0 < α)
    (hsum : Tendsto (fun N : ℕ ↦ (∑ d ∈ Finset.Icc 1 N, (modRootCount f d : ℝ)) / (N : ℝ))
      atTop (𝓝 α)) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ ↦ (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * Real.log x))
        atTop (𝓝 c) := by
  have hf_deg : f.natDegree ≠ 0 := by omega
  have hlead_z : 1 ≤ f.leadingCoeff := leadingCoeff_pos_of_eventually_ge_one hf_deg hf_pos
  let A : ℕ := f.leadingCoeff.toNat
  have hA_pos : 1 ≤ A := by omega
  have hA_cast : (A : ℤ) = f.leadingCoeff := Int.toNat_of_nonneg (by omega)
  obtain ⟨N₀_raw, _, hN₀_raw⟩ := eval_two_sided_bounds hf_deg hlead_z
  let N₀ : ℕ := max N₀_raw 2
  have hf_bounds : ∀ n : ℕ, N₀ ≤ n →
      1 ≤ f.eval (n : ℤ) ∧
        A * n ^ 2 ≤ 2 * ⌊f.eval (n : ℤ)⌋₊ ∧
        ⌊f.eval (n : ℤ)⌋₊ ≤ 2 * A * n ^ 2 := by
    intro n hn
    have hraw := hN₀_raw (n : ℤ) (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    rw [hf2, ← hA_cast] at hraw
    have heval_pos : 1 ≤ f.eval (n : ℤ) := by
      have hpos2 : (2 : ℤ) ≤ (A : ℤ) * (n : ℤ) ^ 2 := by
        have : 2 ≤ A * n ^ 2 := by nlinarith
        exact_mod_cast this
      omega
    have hm_cast : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) = f.eval (n : ℤ) :=
      cast_natFloor_int_of_nonneg (by omega)
    refine ⟨heval_pos, ?_, ?_⟩
    · have hz : ((A * n ^ 2 : ℕ) : ℤ) ≤ ((2 * ⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) := by
        push_cast
        rw [hm_cast]
        exact hraw.1
      exact_mod_cast hz
    · have hz : ((⌊f.eval (n : ℤ)⌋₊ : ℕ) : ℤ) ≤ ((2 * A * n ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [hm_cast]
        exact hraw.2
      exact_mod_cast hz
  have hharm := tendsto_harmonic_of_tendsto_cesaro hsum
  obtain ⟨B₀, hB₀_pos, hR_le, hH_le⟩ := modRoot_sum_and_harmonic_le f hsum
  refine ⟨2 * α, by positivity, ?_⟩
  let S_sum : ℝ → ℝ := fun x ↦ ∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)
  let H_fn : ℕ → ℝ := fun D ↦ ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ) / (d : ℝ)
  let R_fn : ℕ → ℝ := fun D ↦ ∑ d ∈ Finset.Icc 1 D, (modRootCount f d : ℝ)
  let C_init0 : ℝ := ∑ n ∈ Finset.Ico 0 N₀, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)
  have hC0_nonneg : 0 ≤ C_init0 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hW_lim := quadratic_lower_squeeze_tendsto f hB₀_pos hharm hR_le
  have hU_lim := quadratic_upper_squeeze_tendsto f hA_pos hC0_nonneg hB₀_pos hharm hR_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hW_lim hU_lim ?_ ?_
  · -- Pointwise lower inequality: `W_fn x ≤ S_sum x / (x * log x)` eventually
    filter_upwards [(tendsto_atTop.mp tendsto_div_log_atTop) ((N₀ + 4 : ℕ) : ℝ),
      eventually_ge_atTop (3 : ℝ)] with x hx_div hx3
    have hlog_ge1 : 1 ≤ Real.log x := by
      have := Real.exp_one_lt_d9
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlog_pos : 0 < Real.log x := by linarith
    let N : ℕ := ⌊x⌋₊
    let L : ℕ := ⌊x / Real.log x⌋₊
    have hL_ge : N₀ + 4 ≤ L := Nat.le_floor hx_div
    have hLN : L ≤ N := Nat.floor_le_floor (div_le_self (by linarith) hlog_ge1)
    have hsub_Icc : Finset.Icc L N ⊆ Finset.Iic N := fun n hn ↦
      Finset.mem_Iic.mpr (Finset.mem_Icc.mp hn).2
    have hS_ge_Icc : ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ) ≤ S_sum x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
    -- On `Icc L N`, `L / 2 ≤ Nat.sqrt ⌊f.eval ↑n⌋₊`
    have hsqrt_lo : ∀ n ∈ Finset.Icc L N, L / 2 ≤ Nat.sqrt ⌊f.eval (n : ℤ)⌋₊ := by
      intro n hn
      have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
      have hfb := hf_bounds n (by omega)
      refine Nat.le_sqrt.mpr ?_
      have h1 : 4 * (L / 2) ^ 2 ≤ L ^ 2 := by
        have hdiv : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
        calc
          4 * (L / 2) ^ 2 = (2 * (L / 2)) ^ 2 := by ring
          _ ≤ L ^ 2 := Nat.pow_le_pow_left hdiv 2
      have h2 : L ^ 2 ≤ A * n ^ 2 := by
        have : n ^ 2 ≤ A * n ^ 2 := Nat.le_mul_of_pos_left _ hA_pos
        have : L ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hnL 2
        omega
      nlinarith [hfb.2.1]
    have hpos_LN : ∀ n ∈ Finset.Icc L N, 1 ≤ f.eval (n : ℤ) := fun n hn ↦
      (hf_bounds n (by have := (Finset.mem_Icc.mp hn).1; omega)).1
    have hsmall_lo := sum_smallDivs_eval_lower f hLN hpos_LN hsqrt_lo
    -- `2 * #(smallDivs m) ≤ σ 0 m + 1` for `m ≥ 1`
    have hsigma_lo :
        2 * ∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) -
            ((N + 1 - L : ℕ) : ℝ) ≤
          ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
      have h1 :
          2 * ∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) ≤
            ∑ n ∈ Finset.Icc L N, ((σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hpos_m : 1 ≤ ⌊f.eval (n : ℤ)⌋₊ := by
          rw [natFloor_int_eq_toNat]
          have := hpos_LN n hn
          omega
        exact_mod_cast two_mul_smallDivs_le_sigma_zero_add_one hpos_m
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h1
      linarith
    have hlen_lo : x - x / Real.log x - 2 ≤ ((N + 1 - L : ℕ) : ℝ) := by
      have hN_gt : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
      have hL_le : (L : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
      have hcast : ((N + 1 - L : ℕ) : ℝ) = (N : ℝ) + 1 - (L : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    have hlen_hi : ((N + 1 - L : ℕ) : ℝ) ≤ x := by
      have hL_ge4 : 4 ≤ L := by omega
      have hsub_le : N + 1 - L ≤ N := by omega
      exact le_trans (by exact_mod_cast hsub_le) (Nat.floor_le (by linarith))
    have hH_nonneg : 0 ≤ H_fn (L / 2) := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hmul_lo :
        (x - x / Real.log x - 2) * H_fn (L / 2) ≤ ((N + 1 - L : ℕ) : ℝ) * H_fn (L / 2) :=
      mul_le_mul_of_nonneg_right hlen_lo hH_nonneg
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  · -- Pointwise upper inequality: `S_sum x / (x * log x) ≤ U_fn x` eventually
    filter_upwards [(tendsto_atTop.mp tendsto_div_log_atTop) ((N₀ + 4 : ℕ) : ℝ),
      eventually_ge_atTop (3 : ℝ)] with x hx_div hx3
    have hlog_ge1 : 1 ≤ Real.log x := by
      have := Real.exp_one_lt_d9
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    let N : ℕ := ⌊x⌋₊
    let L : ℕ := ⌊x / Real.log x⌋₊
    have hL_ge : N₀ + 4 ≤ L := Nat.le_floor hx_div
    have hLN : L ≤ N := Nat.floor_le_floor (div_le_self (by linarith) hlog_ge1)
    -- Cover `Finset.Iic N` by `Finset.Ico 0 N₀ ∪ Finset.Icc N₀ L ∪ Finset.Icc L N`
    have hcover : Finset.Iic N ⊆ Finset.Ico 0 N₀ ∪ (Finset.Icc N₀ L ∪ Finset.Icc L N) := by
      intro n hn
      simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
      omega
    have hsum_union : ∀ (s t : Finset ℕ) (g : ℕ → ℝ), (∀ n, 0 ≤ g n) →
        ∑ n ∈ s ∪ t, g n ≤ (∑ n ∈ s, g n) + ∑ n ∈ t, g n := by
      intro s t g hg
      have hu := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
      have hi : 0 ≤ ∑ n ∈ s ∩ t, g n := Finset.sum_nonneg fun n _ ↦ hg n
      linarith
    have hS_split :
        S_sum x ≤ C_init0 +
          (∑ n ∈ Finset.Icc N₀ L, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) +
          (∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) := by
      have hg_nn : ∀ n : ℕ, 0 ≤ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) := fun _ ↦ by positivity
      have hu1 := hsum_union (Finset.Ico 0 N₀) (Finset.Icc N₀ L ∪ Finset.Icc L N) _ hg_nn
      have hu2 := hsum_union (Finset.Icc N₀ L) (Finset.Icc L N) _ hg_nn
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hcover
        (f := fun n : ℕ ↦ (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) (fun _ _ _ ↦ by positivity)
      dsimp only [S_sum, C_init0]
      linarith
    -- Bound on `Finset.Icc N₀ L` with `D = 2 * A * L`:
    have hN₀L : N₀ ≤ L := by omega
    have hsqrt_mid : ∀ n ∈ Finset.Icc N₀ L, Nat.sqrt ⌊f.eval (n : ℤ)⌋₊ ≤ 2 * A * L := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn0, hnL⟩
      have hfb := hf_bounds n hn0
      have hle_sq : ⌊f.eval (n : ℤ)⌋₊ ≤ (2 * A * L) * (2 * A * L) := by
        have hn2 : n ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hnL 2
        have h1 : 2 * A * n ^ 2 ≤ 2 * A * L ^ 2 := by nlinarith
        have h2 : 2 * A * L ^ 2 ≤ (2 * A * L) * (2 * A * L) := by nlinarith
        omega
      exact le_trans (Nat.sqrt_le_sqrt hle_sq) (Nat.sqrt_eq (2 * A * L)).le
    have hmid_small := sum_smallDivs_eval_upper f hN₀L
      (fun n hn ↦ (hf_bounds n (Finset.mem_Icc.mp hn).1).1) hsqrt_mid
    have hmid_sigma :
        ∑ n ∈ Finset.Icc N₀ L, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤
          2 * ((L + 1 : ℕ) : ℝ) * B₀ * (2 + Real.log (((2 * A * L : ℕ) : ℝ))) +
            2 * B₀ * (((2 * A * L : ℕ) : ℝ)) := by
      have h1 :
          ∑ n ∈ Finset.Icc N₀ L, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤
            2 * ∑ n ∈ Finset.Icc N₀ L, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        exact_mod_cast sigma_zero_le_two_mul_smallDivs _
      have h2AL_ge1 : 1 ≤ 2 * A * L := by nlinarith
      have hH_mid := hH_le (2 * A * L) h2AL_ge1
      have hR_mid := hR_le (2 * A * L) h2AL_ge1
      have hlen_mid : ((L + 1 - N₀ : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (L + 1) N₀
      have hH_nn : 0 ≤ H_fn (2 * A * L) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hBlog_nn : 0 ≤ B₀ * (2 + Real.log (((2 * A * L : ℕ) : ℝ))) := by
        have hc1 : (1 : ℝ) ≤ (((2 * A * L : ℕ) : ℝ)) := by exact_mod_cast h2AL_ge1
        have := Real.log_nonneg hc1
        positivity
      have hm1 :
          ((L + 1 - N₀ : ℕ) : ℝ) * H_fn (2 * A * L) ≤
            ((L + 1 : ℕ) : ℝ) * (B₀ * (2 + Real.log (((2 * A * L : ℕ) : ℝ)))) :=
        mul_le_mul hlen_mid hH_mid hH_nn (by positivity)
      dsimp only [H_fn, R_fn] at hm1
      linarith
    -- Bound on `Finset.Icc L N` with `D = 2 * A * N`:
    have hsqrt_hi : ∀ n ∈ Finset.Icc L N, Nat.sqrt ⌊f.eval (n : ℤ)⌋₊ ≤ 2 * A * N := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hnL, hnN⟩
      have hfb := hf_bounds n (by omega)
      have hle_sq : ⌊f.eval (n : ℤ)⌋₊ ≤ (2 * A * N) * (2 * A * N) := by
        have hn2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hnN 2
        have h1 : 2 * A * n ^ 2 ≤ 2 * A * N ^ 2 := by nlinarith
        have h2 : 2 * A * N ^ 2 ≤ (2 * A * N) * (2 * A * N) := by nlinarith
        omega
      exact le_trans (Nat.sqrt_le_sqrt hle_sq) (Nat.sqrt_eq (2 * A * N)).le
    have hhi_small := sum_smallDivs_eval_upper f hLN
      (fun n hn ↦ (hf_bounds n (by have := (Finset.mem_Icc.mp hn).1; omega)).1) hsqrt_hi
    have hhi_sigma :
        ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤
          2 * x * H_fn (2 * A * N) + 2 * R_fn (2 * A * N) := by
      have h1 :
          ∑ n ∈ Finset.Icc L N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤
            2 * ∑ n ∈ Finset.Icc L N, (#(smallDivs ⌊f.eval (n : ℤ)⌋₊) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        exact_mod_cast sigma_zero_le_two_mul_smallDivs _
      have hlen_hi : ((N + 1 - L : ℕ) : ℝ) ≤ x := by
        have hsub_le : N + 1 - L ≤ N := by omega
        exact le_trans (by exact_mod_cast hsub_le) (Nat.floor_le (by linarith))
      have hH_nn : 0 ≤ H_fn (2 * A * N) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hm2 : ((N + 1 - L : ℕ) : ℝ) * H_fn (2 * A * N) ≤ x * H_fn (2 * A * N) :=
        mul_le_mul_of_nonneg_right hlen_hi hH_nn
      dsimp only [H_fn, R_fn] at hm2 ⊢
      linarith
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp only [H_fn, R_fn, S_sum, N, L] at hS_split hmid_sigma hhi_sigma ⊢
    linarith

end Erdos975
