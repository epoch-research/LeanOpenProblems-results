import Submission.Dispersion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Montgomery–Vaughan Mean Value Theorem for Dirichlet Polynomials

This module proves an explicit, unconditional Montgomery–Vaughan mean value theorem
(`montgomery_vaughan_mean_value`) for general well-spaced and Dirichlet polynomials
`∑ n ∈ S, c n * Complex.exp (Complex.I * (t * Real.log n))` via Selberg/Montgomery–Vaughan's
compactly-supported Fejér tent majorant `K_T(t) = 2 * (1 - |t| / (2 * T))` on `[-2 * T, 2 * T]`.

Together with the `Route A1/A2` symmetry `D ≤ U` (`E * U ≥ X = T`), this bounds the continuous
`ℓ = 0` mode of `S_4(D, E; U, V)` on `[E * U]`-length Dirichlet polynomials without invoking
short-interval prime correlation estimates (`[MRTCor]`).
-/

open scoped BigOperators
open MeasureTheory

namespace Erdos972

noncomputable section

/-- Fejér tent majorant `K_T(t) = 2 * (1 - |t| / (2 * T))` on `[-2 * T, 2 * T]`. -/
def fejerTent (T t : ℝ) : ℝ :=
  2 * (1 - |t| / (2 * T))

lemma fejerTent_even (T t : ℝ) : fejerTent T (-t) = fejerTent T t := by
  simp [fejerTent]

lemma one_le_fejerTent {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (-T) T) :
    1 ≤ fejerTent T t := by
  have habs : |t| ≤ T := abs_le.mpr ht
  have hdiv : |t| / (2 * T) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  dsimp only [fejerTent]
  linarith

lemma fejerTent_nonneg {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc (-(2 * T)) (2 * T)) :
    0 ≤ fejerTent T t := by
  have habs : |t| ≤ 2 * T := abs_le.mpr ht
  have hdiv : |t| / (2 * T) ≤ 1 := (div_le_one (by positivity)).mpr habs
  dsimp only [fejerTent]
  linarith

@[fun_prop]
lemma continuous_fejerTent (T : ℝ) : Continuous (fejerTent T) := by
  unfold fejerTent
  fun_prop

/-- Exact half-line cosine transform of the Fejér tent on `[0, 2 * T]` for `ω ≠ 0`. -/
lemma integral_fejerTent_cos_Icc_pos {T ω : ℝ} (hT : 0 < T) (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * T), (2 * (1 - t / (2 * T))) * Real.cos (ω * t) =
      (1 - Real.cos (2 * T * ω)) / (T * ω ^ 2) := by
  let F : ℝ → ℝ := fun t ↦
    (2 / ω) * (1 - t / (2 * T)) * Real.sin (ω * t) - (1 / (T * ω ^ 2)) * Real.cos (ω * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * T),
      HasDerivAt F ((2 * (1 - t / (2 * T))) * Real.cos (ω * t)) t := by
    intro t _
    have hd_lin := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (2 * T))
    have hd_arg := (hasDerivAt_id t).const_mul ω
    have hd_sin := hd_arg.sin
    have hd_cos := hd_arg.cos
    have hd1 := (hd_lin.const_mul (2 / ω)).mul hd_sin
    have hd2 := hd_cos.const_mul (1 / (T * ω ^ 2))
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]
    have hT_ne : T ≠ 0 := hT.ne'
    field_simp
    ring
  have hint : IntervalIntegrable (fun t ↦ (2 * (1 - t / (2 * T))) * Real.cos (ω * t))
      volume 0 (2 * T) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hT_ne : T ≠ 0 := hT.ne'
  rw [div_self (by positivity : 2 * T ≠ 0)]
  simp only [sub_self, mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
  have harg : ω * (2 * T) = 2 * T * ω := by ring
  rw [harg]
  field_simp
  ring

/-- Full symmetric cosine integral of `fejerTent T` over `[-2 * T, 2 * T]` for `ω ≠ 0`. -/
lemma integral_fejerTent_cos {T ω : ℝ} (hT : 0 < T) (hω : ω ≠ 0) :
    ∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos (ω * t) =
      2 * (1 - Real.cos (2 * T * ω)) / (T * ω ^ 2) := by
  have hint1 : IntervalIntegrable (fun t ↦ fejerTent T t * Real.cos (ω * t)) volume (-(2 * T)) 0 :=
    ((continuous_fejerTent T).mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦ fejerTent T t * Real.cos (ω * t)) volume 0 (2 * T) :=
    ((continuous_fejerTent T).mul (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : ∫ t in (-(2 * T))..(0 : ℝ), fejerTent T t * Real.cos (ω * t) =
      ∫ t in (0 : ℝ)..(2 * T), fejerTent T t * Real.cos (ω * t) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t ↦ fejerTent T t * Real.cos (ω * t)) (a := 0) (b := 2 * T)
    simp only [neg_zero, fejerTent_even, mul_neg, Real.cos_neg] at hcomp
    exact hcomp.symm
  have hpos_eq : ∫ t in (0 : ℝ)..(2 * T), fejerTent T t * Real.cos (ω * t) =
      ∫ t in (0 : ℝ)..(2 * T), (2 * (1 - t / (2 * T))) * Real.cos (ω * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * T)] at ht
    simp [fejerTent, abs_of_nonneg ht.1]
  rw [hneg, hpos_eq, integral_fejerTent_cos_Icc_pos hT hω]
  ring

/-- Odd-function vanishing: `∫ t in (-2*T)..(2*T), fejerTent T t * sin (ω * t) = 0`. -/
lemma integral_fejerTent_sin (T ω : ℝ) :
    ∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.sin (ω * t) = 0 := by
  have hint1 : IntervalIntegrable (fun t ↦ fejerTent T t * Real.sin (ω * t)) volume (-(2 * T)) 0 :=
    ((continuous_fejerTent T).mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦ fejerTent T t * Real.sin (ω * t)) volume 0 (2 * T) :=
    ((continuous_fejerTent T).mul (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun t ↦ fejerTent T t * Real.sin (ω * t)) (a := 0) (b := 2 * T)
  simp only [neg_zero, fejerTent_even, mul_neg, Real.sin_neg, mul_neg] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

/-- Zero-frequency integral: `∫ t in (-2*T)..(2*T), fejerTent T t = 4 * T`. -/
lemma integral_fejerTent_zero {T : ℝ} (hT : 0 < T) :
    ∫ t in (-(2 * T))..(2 * T), fejerTent T t = 4 * T := by
  have hint1 : IntervalIntegrable (fejerTent T) volume (-(2 * T)) 0 :=
    (continuous_fejerTent T).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fejerTent T) volume 0 (2 * T) :=
    (continuous_fejerTent T).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hcomp := intervalIntegral.integral_comp_neg (fejerTent T) (a := 0) (b := 2 * T)
  simp only [neg_zero, fejerTent_even] at hcomp
  have hpos : ∫ t in (0 : ℝ)..(2 * T), fejerTent T t = 2 * T := by
    have hcongr : ∫ t in (0 : ℝ)..(2 * T), fejerTent T t =
        ∫ t in (0 : ℝ)..(2 * T), (2 - t / T) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * T)] at ht
      dsimp only [fejerTent]
      rw [abs_of_nonneg ht.1]
      have : T ≠ 0 := hT.ne'
      field_simp
    rw [hcongr]
    let G : ℝ → ℝ := fun t ↦ 2 * t - t ^ 2 / (2 * T)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * T), HasDerivAt G (2 - t / T) t := by
      intro t _
      have h1 := (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).div_const (2 * T)
      refine (h1.sub h2).congr_deriv ?_
      have : T ≠ 0 := hT.ne'
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp only [G]
    have : T ≠ 0 := hT.ne'
    field_simp
    ring
  linarith

/-- Pointwise dual-Fejér bound: for all `T > 0` and `ω ≠ 0`,
`0 ≤ ∫_{-2T}^{2T} fejerTent T t * cos(ω * t) ≤ min (4 * T) (4 / (T * ω ^ 2))`. -/
lemma integral_fejerTent_cos_bounds {T ω : ℝ} (hT : 0 < T) (hω : ω ≠ 0) :
    0 ≤ ∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos (ω * t) ∧
    (∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos (ω * t)) ≤
      min (4 * T) (4 / (T * ω ^ 2)) := by
  rw [integral_fejerTent_cos hT hω]
  have hcos_le1 : Real.cos (2 * T * ω) ≤ 1 := Real.cos_le_one _
  have hneg1_le : -1 ≤ Real.cos (2 * T * ω) := Real.neg_one_le_cos _
  have hpos_den : 0 < T * ω ^ 2 := mul_pos hT (sq_pos_of_ne_zero hω)
  refine ⟨div_nonneg (by linarith) hpos_den.le, le_min ?_ ?_⟩
  · -- Use `1 - cos(2 x) = 2 * sin(x)^2 ≤ 2 * x^2`
    have htrig : 1 - Real.cos (2 * T * ω) = 2 * Real.sin (T * ω) ^ 2 := by
      have h2 : 2 * T * ω = 2 * (T * ω) := by ring
      rw [h2, Real.cos_two_mul']
      have hpyth := Real.sin_sq_add_cos_sq (T * ω)
      linarith
    have hsin_le : Real.sin (T * ω) ^ 2 ≤ (T * ω) ^ 2 := by
      have habs : |Real.sin (T * ω)| ≤ |T * ω| := Real.abs_sin_le_abs
      nlinarith [abs_nonneg (Real.sin (T * ω)), abs_nonneg (T * ω), sq_abs (Real.sin (T * ω)),
        sq_abs (T * ω)]
    rw [htrig, div_le_iff₀ hpos_den]
    nlinarith
  · rw [div_le_div_iff₀ hpos_den hpos_den]
    nlinarith

/-- Telescoping tail bound `∑ k ∈ Ioc H M, 1 / (k : ℝ)^2 ≤ 1 / H` for `1 ≤ H`. -/
lemma sum_inv_sq_Ioc_le {H M : ℕ} (hH : 1 ≤ H) :
    ∑ k ∈ Finset.Ioc H M, (1 / (k : ℝ) ^ 2) ≤ 1 / (H : ℝ) := by
  rcases le_or_gt M H with hle | hlt
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hstep : ∀ k ∈ Finset.Ioc H M,
        (1 / (k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hsub_eq : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      rw [div_sub_div 1 1 hk1_pos.ne' hk_pos.ne', one_mul, mul_one, hsub_eq]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk1_pos hk_pos) ?_
      nlinarith
    calc
      ∑ k ∈ Finset.Ioc H M, (1 / (k : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Ioc H M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / (H : ℝ) - 1 / (M : ℝ) := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          clear hlt hstep
          induction d with
          | zero =>
              have hIoc : Finset.Ioc H (H + 0 + 1) = {H + 1} := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              rw [hIoc, Finset.sum_singleton]
              simp
          | succ m ih =>
              have hsplit : Finset.Ioc H (H + (m + 1) + 1) =
                  insert (H + m + 2) (Finset.Ioc H (H + m + 1)) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp), ih]
              have hsub : H + m + 2 - 1 = H + m + 1 := by omega
              rw [hsub]
              push_cast
              ring
      _ ≤ 1 / (H : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith

/-- Logarithmic spacing lower bound: for `1 ≤ m < n ≤ N`,
`((n - m : ℕ) : ℝ) / N ≤ Real.log n - Real.log m`. -/
lemma sub_div_le_log_sub_log {m n N : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hn : n ≤ N) :
    ((n - m : ℕ) : ℝ) / (N : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Real.log_div hn_pos.ne' hm_pos.ne']
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hm_pos)
  rw [inv_div] at hlog
  have h1 : 1 - (m : ℝ) / (n : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    field_simp
  rw [h1] at hlog
  have h2 : ((n - m : ℕ) : ℝ) / (N : ℝ) ≤ ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    refine div_le_div_of_nonneg_left (by positivity) hn_pos ?_
    exact_mod_cast hn
  exact h2.trans hlog

/-- Squared modulus `|∑_{n ∈ S} (a_n + i b_n) n^{i t}|^2` of a Dirichlet polynomial in real form. -/
def dirichletTrigNormSq (S : Finset ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  (∑ n ∈ S, (a n * Real.cos (t * Real.log n) - b n * Real.sin (t * Real.log n))) ^ 2 +
  (∑ n ∈ S, (a n * Real.sin (t * Real.log n) + b n * Real.cos (t * Real.log n))) ^ 2

lemma dirichletTrigNormSq_nonneg (S : Finset ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    0 ≤ dirichletTrigNormSq S a b t := by
  unfold dirichletTrigNormSq
  positivity

lemma dirichletTrigNormSq_eq_double_sum (S : Finset ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    dirichletTrigNormSq S a b t =
      ∑ m ∈ S, ∑ n ∈ S,
        ((a m * a n + b m * b n) * Real.cos ((Real.log m - Real.log n) * t) +
         (a m * b n - b m * a n) * Real.sin ((Real.log m - Real.log n) * t)) := by
  unfold dirichletTrigNormSq
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (Real.log (m : ℝ) - Real.log (n : ℝ)) * t =
      t * Real.log (m : ℝ) - t * Real.log (n : ℝ) := by ring
  rw [harg, Real.cos_sub, Real.sin_sub]
  ring

/-- Off-diagonal row sum bound for Montgomery–Vaughan's kernel over `m ∈ S \ {n}` (`S ⊆ [1, N]`):
`∑ m ∈ S.erase n, min (4 * T) (4 / (T * (log m - log n)^2)) ≤ 8 * T + 16 * N`. -/
lemma sum_erase_min_fejer_log_le {N n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) {T : ℝ} (hT : 0 < T) (hn : n ∈ S) :
    ∑ m ∈ S.erase n, min (4 * T) (4 / (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) ≤
      8 * T + 16 * (N : ℝ) := by
  classical
  have hn_Icc := Finset.mem_Icc.mp (hS hn)
  have hN_pos : 0 < N := by omega
  let distNat : ℕ → ℕ := fun m ↦ ((m : ℤ) - (n : ℤ)).natAbs
  have hterm_le : ∀ m ∈ S.erase n,
      min (4 * T) (4 / (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) ≤
        min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (distNat m : ℝ) ^ 2)) := by
    intro m hm
    rcases Finset.mem_erase.mp hm with ⟨hmn, hmS⟩
    have hm_Icc := Finset.mem_Icc.mp (hS hmS)
    refine min_le_min_left (4 * T) ?_
    have hk_pos : 0 < distNat m := Int.natAbs_pos.mpr (by omega)
    have hlog_ge : (distNat m : ℝ) / (N : ℝ) ≤ |Real.log (m : ℝ) - Real.log (n : ℝ)| := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hd : distNat m = n - m := by
          dsimp only [distNat]
          have : (m : ℤ) - (n : ℤ) = -(((n - m : ℕ) : ℤ)) := by omega
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
        rw [hd, abs_sub_comm, abs_of_nonneg]
        · exact sub_div_le_log_sub_log hm_Icc.1 hlt hn_Icc.2
        · exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hm_Icc.1) (by exact_mod_cast hlt.le))
      · have hd : distNat m = m - n := by
          dsimp only [distNat]
          have : (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_natCast]
        rw [hd, abs_of_nonneg]
        · exact sub_div_le_log_sub_log hn_Icc.1 hgt hm_Icc.2
        · exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hn_Icc.1) (by exact_mod_cast hgt.le))
    have hsq_ge : ((distNat m : ℝ) / (N : ℝ)) ^ 2 ≤ (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2 := by
      have h1 : 0 ≤ (distNat m : ℝ) / (N : ℝ) := by positivity
      have hsq := mul_le_mul hlog_ge hlog_ge h1 (abs_nonneg _)
      simpa only [← sq, sq_abs] using hsq
    have hLHS_eq : 4 * (N : ℝ) ^ 2 / (T * (distNat m : ℝ) ^ 2) =
        4 / (T * ((distNat m : ℝ) / (N : ℝ)) ^ 2) := by
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      have hT_ne : T ≠ 0 := hT.ne'
      have hk_ne : (distNat m : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      field_simp
    rw [hLHS_eq]
    refine div_le_div_of_nonneg_left (by positivity) ?_ (mul_le_mul_of_nonneg_left hsq_ge hT.le)
    have hpos : 0 < (distNat m : ℝ) / (N : ℝ) := div_pos (by exact_mod_cast hk_pos) (by positivity)
    exact mul_pos hT (sq_pos_of_pos hpos)
  have hdist_mem : ∀ m ∈ S.erase n, distNat m ∈ Finset.Icc 1 N := by
    intro m hm
    rcases Finset.mem_erase.mp hm with ⟨hmn, hmS⟩
    have hm_Icc := Finset.mem_Icc.mp (hS hmS)
    refine Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (by omega), ?_⟩
    dsimp only [distNat]
    omega
  have hfiber_card : ∀ k ∈ Finset.Icc 1 N, ((S.erase n).filter (fun m ↦ distNat m = k)).card ≤ 2 := by
    intro k _
    have hsub : (S.erase n).filter (fun m ↦ distNat m = k) ⊆ {n + k, n - k} := by
      intro m hm
      have hd : distNat m = k := (Finset.mem_filter.mp hm).2
      dsimp only [distNat] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  set H : ℕ := max 1 ⌈(N : ℝ) / T⌉₊
  have hH1 : 1 ≤ H := le_max_left _ _
  have hHT : (N : ℝ) / T ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(N : ℝ) / T⌉₊)
  have hH_upper : (H : ℝ) ≤ (N : ℝ) / T + 1 := by
    dsimp only [H]
    rw [Nat.cast_max, Nat.cast_one]
    have hdiv_nn : 0 ≤ (N : ℝ) / T := by positivity
    refine max_le (by linarith) ?_
    exact (Nat.ceil_lt_add_one hdiv_nn).le
  calc
    ∑ m ∈ S.erase n, min (4 * T) (4 / (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2))
      ≤ ∑ m ∈ S.erase n, min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (distNat m : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ k ∈ Finset.Icc 1 N,
          ∑ m ∈ (S.erase n).filter (fun m ↦ distNat m = k),
            min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (distNat m : ℝ) ^ 2)) := by
        rw [← Finset.sum_fiberwise_of_maps_to hdist_mem]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, 2 * min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hcongr : ∑ m ∈ (S.erase n).filter (fun m ↦ distNat m = k),
            min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (distNat m : ℝ) ^ 2)) =
            (((S.erase n).filter (fun m ↦ distNat m = k)).card : ℝ) *
              min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2)) := by
          calc
            ∑ m ∈ (S.erase n).filter (fun m ↦ distNat m = k),
                min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (distNat m : ℝ) ^ 2))
              = ∑ _m ∈ (S.erase n).filter (fun m ↦ distNat m = k),
                  min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2)) := by
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                rw [(Finset.mem_filter.mp hm).2]
            _ = (((S.erase n).filter (fun m ↦ distNat m = k)).card : ℝ) *
                  min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hc : (((S.erase n).filter (fun m ↦ distNat m = k)).card : ℝ) ≤ 2 := by
          exact_mod_cast hfiber_card k hk
        have hnn : 0 ≤ min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2)) :=
          le_min (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hc hnn
    _ ≤ (∑ k ∈ Finset.Icc 1 (min N H), (8 * T : ℝ)) +
        ∑ k ∈ Finset.Ioc H N, (8 * (N : ℝ) ^ 2 / T) * (1 / (k : ℝ) ^ 2) := by
        have hpart : Finset.Icc 1 N = Finset.Icc 1 (min N H) ∪ Finset.Ioc H N := by
          ext k
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc, le_min_iff]
          omega
        have hdisj : Disjoint (Finset.Icc 1 (min N H)) (Finset.Ioc H N) := by
          refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
          have h1 := (Finset.mem_Icc.mp hk1).2
          have h2 := (Finset.mem_Ioc.mp hk2).1
          omega
        rw [hpart, Finset.sum_union hdisj]
        refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
        · linarith [min_le_left (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2))]
        · have h2 := min_le_right (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2))
          calc
            2 * min (4 * T) (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2))
              ≤ 2 * (4 * (N : ℝ) ^ 2 / (T * (k : ℝ) ^ 2)) := by linarith
            _ = (8 * (N : ℝ) ^ 2 / T) * (1 / (k : ℝ) ^ 2) := by ring
    _ ≤ 8 * T + 16 * (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have hcard1 : ((Finset.Icc 1 (min N H)).card : ℝ) ≤ (H : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : min N H + 1 - 1 ≤ H)
        have h1 : ((Finset.Icc 1 (min N H)).card : ℝ) * (8 * T) ≤ 8 * (N : ℝ) + 8 * T := by
          have hmul : (H : ℝ) * (8 * T) ≤ ((N : ℝ) / T + 1) * (8 * T) :=
            mul_le_mul_of_nonneg_right hH_upper (by positivity)
          have heq : ((N : ℝ) / T + 1) * (8 * T) = 8 * (N : ℝ) + 8 * T := by
            have : T ≠ 0 := hT.ne'; field_simp
          have hcard_mul : ((Finset.Icc 1 (min N H)).card : ℝ) * (8 * T) ≤ (H : ℝ) * (8 * T) :=
            mul_le_mul_of_nonneg_right hcard1 (by positivity)
          linarith
        have htail := sum_inv_sq_Ioc_le (M := N) hH1
        have h2 : (8 * (N : ℝ) ^ 2 / T) * ∑ k ∈ Finset.Ioc H N, (1 / (k : ℝ) ^ 2) ≤ 8 * (N : ℝ) := by
          calc
            (8 * (N : ℝ) ^ 2 / T) * ∑ k ∈ Finset.Ioc H N, (1 / (k : ℝ) ^ 2)
              ≤ (8 * (N : ℝ) ^ 2 / T) * (1 / (H : ℝ)) :=
                mul_le_mul_of_nonneg_left htail (by positivity)
            _ ≤ 8 * (N : ℝ) := by
                have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
                rw [mul_one_div, div_le_iff₀ hH_pos]
                have hNT : (N : ℝ) ≤ T * (H : ℝ) := (div_le_iff₀' hT).mp hHT
                rw [div_le_iff₀ hT]
                nlinarith
        linarith

/-- **Montgomery–Vaughan Mean Value Theorem** (unconditional real/complex trigonometric form):
For any finite subset `S ⊆ [1, N]` (`N ≥ 1`), real/imaginary coefficient sequences `a, b : ℕ → ℝ`,
and height `T > 0`,
`∫ t in (-T)..T, dirichletTrigNormSq S a b t ≤ (12 * T + 16 * N) * ∑ n ∈ S, (a n ^ 2 + b n ^ 2)`. -/
theorem montgomery_vaughan_mean_value {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (a b : ℕ → ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (-T)..T, dirichletTrigNormSq S a b t ≤
      (12 * T + 16 * (N : ℝ)) * ∑ n ∈ S, (a n ^ 2 + b n ^ 2) := by
  classical
  have hcont_norm : Continuous (dirichletTrigNormSq S a b) := by
    unfold dirichletTrigNormSq
    fun_prop
  have hdom : ∫ t in (-T)..T, dirichletTrigNormSq S a b t ≤
      ∫ t in (-(2 * T))..(2 * T), fejerTent T t * dirichletTrigNormSq S a b t := by
    have hsub_dom : ∫ t in (-T)..T, dirichletTrigNormSq S a b t ≤
        ∫ t in (-T)..T, fejerTent T t * dirichletTrigNormSq S a b t := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont_norm.intervalIntegrable _ _)
        (((continuous_fejerTent T).mul hcont_norm).intervalIntegrable _ _) fun t ht ↦ ?_
      have h1 := one_le_fejerTent hT ht
      have hnn := dirichletTrigNormSq_nonneg S a b t
      nlinarith
    have hint_all : ∀ u v : ℝ,
        IntervalIntegrable (fun t ↦ fejerTent T t * dirichletTrigNormSq S a b t) volume u v :=
      fun u v ↦ ((continuous_fejerTent T).mul hcont_norm).intervalIntegrable u v
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-(2 * T)) (-T)) (hint_all (-T) T)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (-(2 * T)) T) (hint_all T (2 * T))
    have hleft_nn : 0 ≤ ∫ t in (-(2 * T))..(-T), fejerTent T t * dirichletTrigNormSq S a b t := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
      exact mul_nonneg (fejerTent_nonneg hT ⟨ht.1, by linarith [ht.2]⟩)
        (dirichletTrigNormSq_nonneg S a b t)
    have hright_nn : 0 ≤ ∫ t in T..(2 * T), fejerTent T t * dirichletTrigNormSq S a b t := by
      refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
      exact mul_nonneg (fejerTent_nonneg hT ⟨by linarith [ht.1], ht.2⟩)
        (dirichletTrigNormSq_nonneg S a b t)
    linarith
  have hexpand : ∫ t in (-(2 * T))..(2 * T), fejerTent T t * dirichletTrigNormSq S a b t =
      ∑ m ∈ S, ∑ n ∈ S,
        (a m * a n + b m * b n) *
          (∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos ((Real.log m - Real.log n) * t)) := by
    have hcongr : (fun t ↦ fejerTent T t * dirichletTrigNormSq S a b t) =
        fun t ↦ ∑ m ∈ S, ∑ n ∈ S,
          ((a m * a n + b m * b n) * (fejerTent T t * Real.cos ((Real.log m - Real.log n) * t)) +
           (a m * b n - b m * a n) * (fejerTent T t * Real.sin ((Real.log m - Real.log n) * t))) := by
      ext t
      rw [dirichletTrigNormSq_eq_double_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hc : IntervalIntegrable
            (fun t ↦ (a m * a n + b m * b n) * (fejerTent T t * Real.cos ((Real.log m - Real.log n) * t)))
            volume (-(2 * T)) (2 * T) := (by fun_prop : Continuous _).intervalIntegrable _ _
        have hs : IntervalIntegrable
            (fun t ↦ (a m * b n - b m * a n) * (fejerTent T t * Real.sin ((Real.log m - Real.log n) * t)))
            volume (-(2 * T)) (2 * T) := (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, integral_fejerTent_sin, mul_zero, add_zero]
      · intro n _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · intro m _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  let K_mn : ℕ → ℕ → ℝ := fun m n ↦
    if m = n then 4 * T
    else min (4 * T) (4 / (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2))
  have hK_symm : ∀ m n, K_mn m n = K_mn n m := by
    intro m n
    dsimp only [K_mn]
    by_cases h : m = n
    · subst h; simp
    · have h' : n ≠ m := Ne.symm h
      rw [if_neg h, if_neg h']
      congr 3
      ring
  have hterm_bound : ∀ m ∈ S, ∀ n ∈ S,
      (a m * a n + b m * b n) *
        (∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos ((Real.log m - Real.log n) * t)) ≤
        ((a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2) * K_mn m n := by
    intro m hm n hn
    by_cases hmn : m = n
    · subst hmn
      simp only [sub_self, zero_mul, Real.cos_zero, mul_one, integral_fejerTent_zero hT, K_mn,
        ↓reduceIte]
      linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS hm)).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).1
      have hω_ne : Real.log (m : ℝ) - Real.log (n : ℝ) ≠ 0 := by
        intro hzero
        have heq_log : Real.log (m : ℝ) = Real.log (n : ℝ) := sub_eq_zero.mp hzero
        have heq_R : (m : ℝ) = (n : ℝ) := Real.log_injOn_pos hm_pos hn_pos heq_log
        exact hmn (Nat.cast_injective heq_R)
      obtain ⟨hI_nn, hI_le⟩ := integral_fejerTent_cos_bounds hT hω_ne
      have hcs : a m * a n + b m * b n ≤ (a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2 := by
        nlinarith [sq_nonneg (a m - a n), sq_nonneg (b m - b n)]
      have hsq_nn : 0 ≤ (a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2 := by positivity
      dsimp only [K_mn]
      rw [if_neg hmn]
      calc
        (a m * a n + b m * b n) *
            (∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos ((Real.log m - Real.log n) * t))
          ≤ ((a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2) *
              (∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos ((Real.log m - Real.log n) * t)) :=
            mul_le_mul_of_nonneg_right hcs hI_nn
        _ ≤ ((a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2) *
              min (4 * T) (4 / (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hI_le hsq_nn
  have hsymm_sum :
      ∑ m ∈ S, ∑ n ∈ S, ((a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2) * K_mn m n =
        ∑ n ∈ S, (a n ^ 2 + b n ^ 2) * (∑ m ∈ S, K_mn m n) := by
    have hsplit : ∑ m ∈ S, ∑ n ∈ S, ((a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2) * K_mn m n =
        (1 / 2 : ℝ) * (∑ m ∈ S, ∑ n ∈ S, (a m ^ 2 + b m ^ 2) * K_mn m n) +
        (1 / 2 : ℝ) * (∑ m ∈ S, ∑ n ∈ S, (a n ^ 2 + b n ^ 2) * K_mn m n) := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hswap : ∑ m ∈ S, ∑ n ∈ S, (a m ^ 2 + b m ^ 2) * K_mn m n =
        ∑ m ∈ S, ∑ n ∈ S, (a n ^ 2 + b n ^ 2) * K_mn m n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hK_symm n m]
    rw [hsplit, hswap]
    have hfactor : ∑ m ∈ S, ∑ n ∈ S, (a n ^ 2 + b n ^ 2) * K_mn m n =
        ∑ n ∈ S, (a n ^ 2 + b n ^ 2) * (∑ m ∈ S, K_mn m n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum S _ _).symm
    rw [hfactor]
    ring
  calc
    ∫ t in (-T)..T, dirichletTrigNormSq S a b t
      ≤ ∫ t in (-(2 * T))..(2 * T), fejerTent T t * dirichletTrigNormSq S a b t := hdom
    _ = ∑ m ∈ S, ∑ n ∈ S,
          (a m * a n + b m * b n) *
            (∫ t in (-(2 * T))..(2 * T), fejerTent T t * Real.cos ((Real.log m - Real.log n) * t)) :=
        hexpand
    _ ≤ ∑ m ∈ S, ∑ n ∈ S, ((a m ^ 2 + b m ^ 2 + (a n ^ 2 + b n ^ 2)) / 2) * K_mn m n :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hterm_bound m hm n hn
    _ = ∑ n ∈ S, (a n ^ 2 + b n ^ 2) * (∑ m ∈ S, K_mn m n) := hsymm_sum
    _ ≤ ∑ n ∈ S, (a n ^ 2 + b n ^ 2) * (12 * T + 16 * (N : ℝ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hK_row : ∑ m ∈ S, K_mn m n ≤ 12 * T + 16 * (N : ℝ) := by
          rw [← Finset.add_sum_erase S (fun m ↦ K_mn m n) hn]
          have hdiag : K_mn n n = 4 * T := by simp [K_mn]
          have herase_eq : ∑ m ∈ S.erase n, K_mn m n =
              ∑ m ∈ S.erase n,
                min (4 * T) (4 / (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2)) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            simp [K_mn, (Finset.mem_erase.mp hm).1]
          rw [hdiag, herase_eq]
          linarith [sum_erase_min_fejer_log_le hS hT hn]
        exact mul_le_mul_of_nonneg_left hK_row (by positivity)
    _ = (12 * T + 16 * (N : ℝ)) * ∑ n ∈ S, (a n ^ 2 + b n ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring

end

end Erdos972
