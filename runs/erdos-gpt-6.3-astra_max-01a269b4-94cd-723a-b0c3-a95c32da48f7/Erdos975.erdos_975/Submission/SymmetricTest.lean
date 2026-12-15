import Submission.Endpoint

/-!
# Symmetric tests concentrated near the endpoints

A test which is bounded by `M` away from the endpoints can be compared with
its integral up to `O_f(1 + M)` after normalization. This is uniform in the
height of the test at the endpoints (though the threshold for `N` can depend
on the individual test).
-/

noncomputable section
open Filter Finset Real Polynomial
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975

variable {f : ℤ[X]} {M α c B k : ℝ} {N m : ℕ} {w : ℝ → ℝ}

private lemma logScale_divisor (h : m ≤ N ^ (f.natDegree+1)) (hN : 0 < log N)
    {d : ℕ} (hd : d ∈ m.divisors) : logScale N d ∈ Set.Icc (0:ℝ) (f.natDegree + 1) := by
  have hd' := Nat.pos_of_mem_divisors hd
  have hl := log_le_log (Nat.cast_pos.mpr hd')
    (Nat.cast_le.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans h))
  rw [Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_one] at hl
  exact ⟨div_nonneg (log_natCast_nonneg _) hN.le, (div_le_iff₀ hN).mpr hl⟩

private def errTerm (w : ℝ → ℝ) (N d e : ℕ) :=
  w (logScale N d) - ((if d ≤ N then w (logScale N d) else 0) +
      (if e ≤ N then w (logScale N e) else 0))

private lemma errTerm_large {d e : ℕ} (hN : 0 < log N) (hN' : 0 < N)
    (hα : 0 < α) (hα' : α < 1/2) (hk : 3 ≤ k)
    (hsym : ∀ t, w (k-t) = w t)
    (hcont : ∀ x ∈ Set.Icc (0:ℝ) (k+1), ∀ y ∈ Set.Icc (0:ℝ) (k+1),
      dist x y < α → dist (w x) (w y) < 1)
    (hM : 0 ≤ M) (hw : ∀ x ∈ Set.Icc (1/2 : ℝ) (k-1/2), |w x| ≤ M)
    (hd : 0 < d) (he : 0 < e) (hp : |logScale N d + logScale N e - k| < α) :
    |errTerm w N d e| ≤ M + 1 := by
  have hle (r : ℕ) (hr : 0 < r) : r ≤ N ↔ logScale N r ≤ 1 := by
    rw [logScale,div_le_iff₀ hN,one_mul,log_le_log_iff (Nat.cast_pos.mpr hr)
      (Nat.cast_pos.mpr hN'),Nat.cast_le]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
  unfold errTerm
  simp only [hle d hd, hle e he]
  split_ifs with hd' he' he'
  · linarith
  · simp; positivity
  · have h₀ : 0 ≤ logScale N e := div_nonneg (log_natCast_nonneg _) hN.le
    have h := hcont (logScale N d) ⟨by linarith,by linarith⟩ (k-logScale N e) ⟨by linarith,by linarith⟩
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [hsym,Real.dist_eq] at h
    rw [zero_add]
    linarith
  · rw [add_zero,sub_zero]
    exact (hw _ ⟨by linarith,by linarith⟩).trans (le_add_of_nonneg_right zero_le_one)

private lemma symmetric_approx (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n)
    (hc : Continuous w) (hsym : ∀ t, w ((f.natDegree : ℝ)-t) = w t)
    (hM : 0 ≤ M) (hw : ∀ x ∈ Set.Icc (1/2 : ℝ) (f.natDegree-1/2), |w x| ≤ M) :
    ∀ᶠ N : ℕ in atTop, |testSum f N w - 2 * prefixTest f N w| ≤
      (M+1) * (tauSum f N / scale N) + 1 := by
  let k : ℝ := f.natDegree
  have hk : 3 ≤ k := by unfold k; exact_mod_cast hd
  have hd' : f.natDegree ≠ 0 := by omega
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Set.Icc (0:ℝ) (k+1)))
  let C := 3 * |K| + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r,hr,hr'⟩ := initial_small hd' hi hpos (one_div_pos.mpr hC)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.continuousOn (s := Set.Icc (0:ℝ) (k+1)))) 1 one_pos
  let α := min δ (1/4)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α < 1/2 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  filter_upwards [hr',polyVal_bound_uniform hd' hpos,log_poly hd' hpos hr (half_pos hα),
    eventually_gt_atTop (0:ℕ),log_N_atTop.eventually_gt_atTop 0,
    scale_atTop.eventually_gt_atTop 0] with N hN hb hp hN' hL hS
  let E (n : ℕ) := if r*n < N then (σ 0 (polyVal f n) : ℝ) else 0
  have hpoint (n : ℕ) (hn : n ≤ N) :
      |(∑ d ∈ (polyVal f n).divisors, w (logScale N d)) -
        2 * ∑ d ∈ (polyVal f n).divisors with d ≤ N, w (logScale N d)| ≤
          (M+1) * (σ 0 (polyVal f n) : ℝ) + C * E n := by
    let m := polyVal f n
    have he : 2 * (∑ d ∈ m.divisors with d ≤ N, w (logScale N d)) =
        ∑ d ∈ m.divisors, ((if d ≤ N then w (logScale N d) else 0) +
          (if m/d ≤ N then w (logScale N (m/d)) else 0)) := by
      rw [two_mul,sum_filter,sum_add_distrib,Nat.sum_div_divisors m
        (fun d => if d ≤ N then w (logScale N d) else 0)]
    rw [he, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    by_cases hsmall : r*n < N
    · refine le_trans ?_ (le_add_of_nonneg_of_le (by positivity) le_rfl)
      rw [show E n = _ from if_pos hsmall, ArithmeticFunction.sigma_zero_apply,mul_comm C,← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro d hd
      have hbound (a : ℕ) (ha : a ∈ m.divisors) : |w (logScale N a)| ≤ |K| :=
        ((Real.norm_eq_abs _).symm.le.trans (hK _ (logScale_divisor (hb n hn) hL ha))).trans
          (le_abs_self _)
      have h₁ := abs_le.mp (hbound d hd)
      have h₂ := abs_le.mp (hbound (m/d) (Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),(Nat.mem_divisors.mp hd).2⟩))
      unfold C
      rw [abs_le]; split_ifs <;> constructor <;> linarith [abs_nonneg K]
    · rw [show E n = _ from if_neg hsmall,mul_zero,add_zero,
        ArithmeticFunction.sigma_zero_apply,mul_comm,← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro d hd
      have hd' := Nat.pos_of_mem_divisors hd
      have hmd := Nat.dvd_of_mem_divisors hd
      have hm := (Nat.mem_divisors.mp hd).2
      have he' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) hd'
      refine errTerm_large hL hN' hα hα' hk hsym
        (fun x hx y hy hxy => h x hx y hy (hxy.trans_le (min_le_left ..))) hM hw hd' he' ?_
      rw [logScale,logScale,← add_div, Nat.cast_div_charZero hmd,
        log_div (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hd'.ne'), add_sub_cancel,
        abs_lt]
      obtain ⟨hl,hu⟩ := hp n hn (le_of_not_gt hsmall)
      have h₁ := (le_div_iff₀ hL).mpr hl
      have h₂ := (div_le_iff₀ hL).mpr hu
      unfold k; constructor <;> linarith
  unfold testSum prefixTest
  rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hS, div_le_iff₀ hS,
    mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ _ := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n hn => hpoint n (mem_Iic.mp hn))
    _ ≤ (M+1) * tauSum f N + C * (1/C * scale N) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hN hC.le)
    _ = _ := by field_simp

private lemma integral_sym (hk : 3 ≤ k) (hc : Continuous w) (hsym : ∀ t, w (k-t) = w t)
    (hM : 0 ≤ M) (hw : ∀ x ∈ Set.Icc (1/2 : ℝ) (k-1/2), |w x| ≤ M) :
    |2 * (∫ t in (0:ℝ)..1, w t) - ∫ t in (0:ℝ)..k, w t| ≤ M * k := by
  have he : (∫ t in (0:ℝ)..1, w t) = ∫ t in k-1..k, w t := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) w k
    simpa only [hsym,sub_zero] using h
  have he' : (∫ t in (0:ℝ)..k, w t) =
      2 * (∫ t in (0:ℝ)..1, w t) + (∫ t in (1:ℝ)..k-1, w t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (k-1))
      (hc.intervalIntegrable (k-1) k), ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 (k-1)),← he]
    ring
  rw [he',sub_add_cancel_left,abs_neg,← Real.norm_eq_abs]
  have h₁ : 1 ≤ k - 1 := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
  · intro x hx
    rw [Set.uIoc_of_le h₁] at hx
    rw [Real.norm_eq_abs]
    exact hw _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ k-1-1)]
    exact mul_le_mul_of_nonneg_left (by linarith) hM

/-- For a family of symmetric tests uniformly bounded in the middle, the
normalized sum differs from the uniform-density answer by a bounded amount
independent of the test. -/
theorem symmetric_test_bound (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hM : 0 ≤ M) : ∃ C > (0:ℝ), ∀ w w' : ℝ → ℝ,
      Continuous w' → (∀ t, HasDerivAt w (w' t) t) → (∀ t, w ((f.natDegree : ℝ)-t) = w t) →
      (∀ x ∈ Set.Icc (1/2 : ℝ) (f.natDegree-1/2), |w x| ≤ M) →
      ∀ᶠ N : ℕ in atTop, |testSum f N w - c * ∫ t in (0:ℝ)..f.natDegree, w t| ≤ C := by
  obtain ⟨_,B,_,hB⟩ := tauSum_order (by omega : f.natDegree ≠ 0) hi hpos
  refine ⟨(M+1) * |B| + 1 + 2 + |c| * (M * f.natDegree),by positivity,?_⟩
  intro w w' hc hw hsym hM'
  have hw₀ : Continuous w := continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)
  have h₀ := integral_sym (by exact_mod_cast hd) hw₀ hsym hM hM'
  filter_upwards [hB,symmetric_approx hd hi hpos hw₀ hsym hM hM',
    Metric.tendsto_nhds.mp (prefixTest_tendsto hm hpos hc hw) 1 one_pos] with N hB hN hN'
  have h₁ := mul_le_mul_of_nonneg_left (hB.2.trans (le_abs_self _)) (by positivity : 0 ≤ M+1)
  have h₂ := mul_le_mul_of_nonneg_left h₀ (abs_nonneg c)
  rw [← abs_mul] at h₂
  rw [Real.dist_eq] at hN'
  rw [abs_le] at hN h₂ ⊢
  rw [abs_lt] at hN'
  constructor <;> linarith

end Erdos975
