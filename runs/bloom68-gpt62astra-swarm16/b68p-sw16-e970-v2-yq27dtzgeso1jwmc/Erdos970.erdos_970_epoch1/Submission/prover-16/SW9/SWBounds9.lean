import Mathlib

/-!
# Subpower first jets on the direct Siegel–Walfisz box

In `Erdos970.SWBounds`, `eventually_nonprincipal` bounds both `χ.LFunction` and its
complex derivative by `L^η`, uniformly for `q ≤ L^C`, `|re s - 1| ≤ L^(-1/20)` and
`|im s| ≤ L^C`, including `s = 1`. No primitivity or ineffective lower bound is used.
`eventually_zeta_regular` bounds both jets of the entire pole-subtracted zeta function;
`eventually_zeta_additive` and `eventually_zeta_separated` give the corresponding zeta
bounds. `eventually_principal_shift` permits every `δ > 0` at `1 + δ + 2it`.

For a positive integer cutoff `N`, Abel summation on the omitted coefficients, followed by
subtraction of their period mean times `(t - N)`, leaves a Mellin transform of a function
bounded by `3q`. The identity theorem continues this representation to `re s > 0`; it does
not assert absolute Dirichlet-series convergence in that half-plane. `norm_truncation_error`
is the uniform explicit remainder estimate. A common polynomial cutoff `⌈L^(4C+4)⌉`
and Cauchy's estimate on a slightly larger disk bound the first jets. The only dependency
is Mathlib (tested with v4.33.1).
-/
namespace Erdos970.SWBounds

open Complex Finset Filter MeasureTheory Topology Asymptotics

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The mean of a complete period. -/
noncomputable def periodMean : ℂ := (∑ a : ZMod q, χ a) / q

lemma periodMean_nonprincipal (hχ : χ ≠ 1) : periodMean χ = 0 := by
  simp [periodMean, MulChar.sum_eq_zero_of_ne_one hχ]

lemma norm_periodMean_le : ‖periodMean χ‖ ≤ 1 := by
  rw [periodMean, norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
  simpa using (norm_sum_le_of_le (univ : Finset (ZMod q)) (fun a _ ↦ χ.norm_le_one a))

-- The `Fin`/`ZMod` change of indices here follows the period-sum argument of CharTail5.
private lemma full_period (a : ZMod q) :
    ∑ i ∈ range q, χ (a + (i : ZMod q)) = ∑ b : ZMod q, χ b := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ χ (a + i))]
  refine Fintype.sum_equiv ((ZMod.finEquiv q).toEquiv.trans (Equiv.addLeft a)) _ _ fun i ↦ ?_
  change χ (a + (i.val : ZMod q)) = χ (a + ZMod.finEquiv q i)
  let := Fin.instCommRing q
  rw [← map_natCast (ZMod.finEquiv q) i.val, Fin.cast_val_eq_self]

private lemma centered_interval (a : ZMod q) (n : ℕ) :
    ‖∑ i ∈ range n, (χ (a + (i : ZMod q)) - periodMean χ)‖ ≤ 2 * q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < q
    · calc _ ≤ ∑ _i ∈ range n, (2 : ℝ) := norm_sum_le_of_le _ fun i _ ↦
                (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (a + i), norm_periodMean_le χ])
           _ ≤ _ := by simp; linarith [show (n:ℝ) ≤ q by exact_mod_cast hn.le]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
      have hq := NeZero.pos q
      have hfull : ∑ i ∈ range q, (χ (a + (i : ZMod q)) - periodMean χ) = 0 := by
        rw [sum_sub_distrib, full_period, sum_const, card_range, nsmul_eq_mul, periodMean]
        field_simp [show (q:ℂ) ≠ 0 by exact_mod_cast (NeZero.ne q)]; simp
      rw [sum_range_add, hfull, zero_add]
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih k (by omega)

private noncomputable def tailCoeff (N k : ℕ) : ℂ := if N < k then χ k else 0

omit [NeZero q] in
private lemma norm_tailCoeff (N k : ℕ) : ‖tailCoeff χ N k‖ ≤ 1 := by
  unfold tailCoeff; split <;> simp [χ.norm_le_one]

omit [NeZero q] in
private lemma tailSum (N n : ℕ) :
    ∑ k ∈ Icc 1 n, tailCoeff χ N k = ∑ k ∈ Ioc N n, χ (k : ZMod q) := by
  classical
  rw [← show (Icc 1 n).filter (N < ·) = Ioc N n by ext; simp; omega, sum_filter]
  rfl

/-- Bounded remainder in the count of tail coefficients, vanishing below the cutoff. -/
noncomputable def discrepancy (N : ℕ) (t : ℝ) : ℂ :=
  if (N : ℝ) < t then (∑ k ∈ Ioc N ⌊t⌋₊, χ (k : ZMod q)) - periodMean χ * (t - N) else 0

lemma measurable_discrepancy (N : ℕ) : Measurable (discrepancy χ N) := by
  unfold discrepancy
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
  · apply Measurable.sub
    · exact (measurable_of_countable (f := fun n : ℕ ↦ ∑ k ∈ Ioc N n, χ (k : ZMod q))).comp
        measurable_id.nat_floor
    · fun_prop
  · fun_prop

lemma norm_discrepancy_le (N : ℕ) (t : ℝ) : ‖discrepancy χ N t‖ ≤ 3 * q := by
  unfold discrepancy
  split_ifs with ht
  · have ht₀ : 0 ≤ t := (Nat.cast_nonneg N).trans ht.le
    let n := ⌊t⌋₊
    have hN : N ≤ n := Nat.le_floor ht.le
    have hcenter : ‖∑ k ∈ Ioc N n, (χ (k : ZMod q) - periodMean χ)‖ ≤ 2 * q := by
      rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
      simpa only [Nat.add_sub_add_right, Nat.cast_add] using
        centered_interval χ ((N + 1 : ℕ) : ZMod q) (n - N)
    rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hN] at hcenter
    have hrest : ‖periodMean χ * ((n : ℂ) - (t : ℂ))‖ ≤ 1 := by
      rw [norm_mul, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht₀))]
      exact mul_le_one₀ (norm_periodMean_le χ) (by have := Nat.floor_le ht₀; linarith) (by linarith [Nat.lt_floor_add_one t])
    have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    calc _ = ‖((∑ k ∈ Ioc N n, χ (k : ZMod q)) - ((n : ℂ) - N) * periodMean χ) +
              periodMean χ * ((n : ℂ) - t)‖ := by congr 1; ring
         _ ≤ _ := (norm_add_le _ _).trans (by linarith [hcenter, hrest])
  · simp

/-- Head of the approximate Dirichlet series. -/
noncomputable def poly (N : ℕ) (s : ℂ) : ℂ := ∑ k ∈ Icc 1 N, χ (k : ZMod q) * (k : ℂ) ^ (-s)

/-- The holomorphic part of the approximation with cutoff `N`. The only other term is
`periodMean χ * N^(1-s)/(s-1)`. -/
noncomputable def packet (N : ℕ) (s : ℂ) : ℂ := poly χ N s + s * mellin (discrepancy χ N) (-s)

private lemma mellin_discrepancy (N : ℕ) (s : ℂ) : mellin (discrepancy χ N) (-s) =
    ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s - 1) * discrepancy χ N t := by
  rw [mellin]
  simp only [smul_eq_mul]
  have hcut : (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * discrepancy χ N t) =
      (Set.Ioi (N:ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * discrepancy χ N t) := by
    ext t
    by_cases ht : (N : ℝ) < t <;> simp [ht, discrepancy]
  conv_lhs => rw [hcut]
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr
    (Set.Ioi_subset_Ioi (Nat.cast_nonneg N))]

private lemma diff_mellin {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ mellin (discrepancy χ N) (-z)) s := by
  have hD := norm_discrepancy_le χ N
  have hpos : 0 ≤ (3:ℝ) * q := by positivity
  have hmeas := (measurable_discrepancy χ N).aestronglyMeasurable (μ := volume)
  have hloc := (locallyIntegrable_const (3 * (q : ℝ)) (μ := volume)).mono hmeas
    (Eventually.of_forall (fun t ↦ (hD t).trans_eq (Real.norm_of_nonneg hpos).symm))
  have htop : discrepancy χ N =O[atTop] (fun t : ℝ ↦ t ^ (-(0:ℝ))) :=
    IsBigO.of_bound (3 * q) <| Eventually.of_forall fun t ↦ by simpa using hD t
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, discrepancy χ N t = 0 := by
    filter_upwards [(eventually_lt_nhds (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).filter_mono nhdsWithin_le_nhds] with t ht
    simp [discrepancy, not_lt.mpr ht.le]
  have hbot : discrepancy χ N =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-((-s).re - 1))) :=
    IsBigO.of_bound 0 <| hz.mono (fun t ht ↦ by simp [ht])
  exact (mellin_differentiableAt_of_isBigO_rpow (hloc.locallyIntegrableOn _) htop
    (by simpa : (-s).re < 0) hbot (by linarith)).comp s differentiableAt_id.neg

lemma differentiableAt_packet {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (packet χ N) s := by
  apply DifferentiableAt.add
  · unfold poly
    apply DifferentiableAt.fun_sum
    intro k hk
    have : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    fun_prop (disch := solve | assumption | exact Or.inl this)
  · exact differentiableAt_id.mul (diff_mellin χ hN hs)

private lemma split_series (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = poly χ N s + LSeries (tailCoeff χ N) s := by
  let f (k : ℕ) : ℂ := χ k
  let g := tailCoeff χ N
  have hf := χ.LSeriesSummable_of_one_lt_re hs
  have hg : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re
    (fun k _ ↦ norm_tailCoeff χ N k) hs
  rw [χ.LFunction_eq_LSeries hs, ← sub_eq_iff_eq_add, ← LSeries_sub (f := f) hf hg]
  unfold LSeries poly
  rw [tsum_eq_sum (s := Icc 1 N)]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_Icc.mp hk
    simp [LSeries.term_of_ne_zero (Nat.ne_of_gt hk'.1), f, g, tailCoeff,
      not_lt.mpr hk'.2, Complex.cpow_neg, div_eq_mul_inv]
  · intro k hk
    by_cases hk₀ : k = 0
    · simp [hk₀]
    · have hNk : N < k := by simp [mem_Icc, Nat.one_le_iff_ne_zero.mpr hk₀] at hk; omega
      simp [LSeries.term_of_ne_zero hk₀, f, g, tailCoeff, hNk]

omit [NeZero q] in
private lemma tail_integral {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (tailCoeff χ N) s = s * ∫ t in Set.Ioi (N:ℝ),
      (t : ℂ) ^ (-s-1) * ∑ k ∈ Ioc N ⌊t⌋₊, χ (k : ZMod q) := by
  have hO : (fun n ↦ ∑ k ∈ Icc 1 n, ‖tailCoeff χ N k‖) =O[atTop] fun n : ℕ ↦ (n:ℝ) ^ (1:ℝ) := by
    apply IsBigO.of_bound 1
    refine Eventually.of_forall fun n ↦ ?_
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n), one_mul]
    simpa using sum_le_sum (s := Icc 1 n) (fun k _ ↦ norm_tailCoeff χ N k)
  rw [LSeries_eq_mul_integral' _ zero_le_one hs hO]
  simp_rw [tailSum, show -(s+1) = -s-1 by ring]
  conv_lhs => enter [2, 2, t]; rw [mul_comm]
  congr 1
  let F (t : ℝ) := (t : ℂ) ^ (-s-1) * ∑ k ∈ Ioc N ⌊t⌋₊, χ (k : ZMod q)
  change (∫ t in Set.Ioi (1:ℝ), F t) = ∫ t in Set.Ioi (N:ℝ), F t
  have hcut : F = (Set.Ioi (N:ℝ)).indicator F := by
    funext t
    by_cases ht : (N:ℝ) < t
    · exact (Set.indicator_of_mem ht _).symm
    · have hf : ⌊t⌋₊ ≤ N := Nat.floor_le_of_le (le_of_not_gt ht)
      simp [F, ht, Finset.Ioc_eq_empty_of_le hf]
  conv_lhs => rw [hcut]
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr
    (Set.Ioi_subset_Ioi (by exact_mod_cast hN : (1:ℝ) ≤ N))]

private lemma dom_discrepancy {N : ℕ} (hN : 0 < N) (s : ℂ) :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (N:ℝ)), ‖(t:ℂ)^(-s-1) * discrepancy χ N t‖ ≤
      t ^ (-s.re-1) * (3 * q) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (N:ℝ)))] with t ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ((Nat.cast_pos.mpr hN).trans ht), sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_left (norm_discrepancy_le χ N t) (Real.rpow_nonneg ((Nat.cast_pos.mpr hN).trans ht).le _)

lemma norm_mellin_discrepancy_le {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    ‖mellin (discrepancy χ N) (-s)‖ ≤ (N:ℝ) ^ (-s.re) / s.re * (3 * q) := by
  rw [mellin_discrepancy]
  have hp : -s.re-1 < -1 := by linarith
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  refine (norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hp hn).mul_const _) <|
    dom_discrepancy χ hN s).trans_eq ?_
  rw [integral_mul_const, integral_Ioi_rpow_of_lt hp hn, sub_add_cancel, neg_div_neg_eq]

private lemma packet_eq_right {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = packet χ N s + periodMean χ * (N:ℂ) ^ (1-s) / (s-1) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs' : 0 < s.re := zero_lt_one.trans hs
  have hs₀ := ne_zero_of_re_pos hs'
  have hs₁ : s-1 ≠ 0 := ne_zero_of_re_pos (by simpa using sub_pos.mpr hs)
  have hp : (-s - 1).re < -1 := by simp; linarith
  have hp' : (-s).re < -1 := by simpa using neg_lt_neg hs
  let D (t : ℝ) := (t : ℂ) ^ (-s - 1) * discrepancy χ N t
  have hD : IntegrableOn D (Set.Ioi (N:ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hn).mul_const
      (3 * (q:ℝ))).mono' ?_ (dom_discrepancy χ hN s)
    apply AEStronglyMeasurable.mul
    · exact (integrableOn_Ioi_cpow_of_lt hp hn).aestronglyMeasurable
    · exact (measurable_discrepancy χ N).aestronglyMeasurable
  have hI := integrableOn_Ioi_cpow_of_lt hp hn
  have hI' := integrableOn_Ioi_cpow_of_lt hp' hn
  rw [split_series χ N hs, tail_integral χ hN hs, packet, mellin_discrepancy]
  have he : (∫ t in Set.Ioi (N:ℝ), (t:ℂ)^(-s-1) * ∑ k ∈ Ioc N ⌊t⌋₊, χ (k : ZMod q)) =
      (∫ t in Set.Ioi (N:ℝ), D t) + periodMean χ *
        ((∫ t in Set.Ioi (N:ℝ), (t:ℂ)^(-s)) - (N:ℂ) * ∫ t in Set.Ioi (N:ℝ), (t:ℂ)^(-s-1)) := by
    have hJ : IntegrableOn (fun t : ℝ ↦ periodMean χ * ((t:ℂ)^(-s) - (N:ℂ) * (t:ℂ)^(-s-1)))
        (Set.Ioi (N:ℝ)) := (hI'.sub (hI.const_mul (N:ℂ))).const_mul _
    rw [← integral_const_mul, ← integral_sub hI' (hI.const_mul _), ← integral_const_mul,
      ← integral_add hD hJ]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht₀ : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (hn.trans ht).ne'
    have hx : (t:ℂ)^(-s) = (t:ℂ)^(-s-1) * t := by
      simpa only [sub_add_cancel, cpow_one] using cpow_add (-s-1) 1 ht₀
    simp only [D, discrepancy, if_pos (show (N:ℝ) < t from ht), hx]
    ring
  rw [he, integral_Ioi_cpow_of_lt hp hn, integral_Ioi_cpow_of_lt hp' hn,
    sub_add_cancel, show -s + 1 = 1-s by ring, ofReal_natCast]
  have hx : (N:ℂ)^(1-s) = (N:ℂ)^(-s) * N := by
    simpa only [show -s+1 = 1-s by ring, cpow_one] using cpow_add (-s) 1 hn'
  change _ = poly χ N s + s * (∫ t in Set.Ioi (N:ℝ), D t) + _
  rw [hx]
  rw [show 1-s = -(s-1) by ring]
  field_simp [hs₀, hs₁]
  ring

private lemma continue_right {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (hfg : ∀ z : ℂ, 1 < z.re → f z = g z) {s : ℂ} (hs : 0 < s.re) : f s = g s := by
  have hO : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hF := DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ (hf z hz).differentiableWithinAt) hO
  have hG := DifferentiableOn.analyticOnNhd (fun z (hz : 0 < z.re) ↦ (hg z hz).differentiableWithinAt) hO
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show 0 < (2:ℂ).re by norm_num) (eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)) hfg) hs

/-- Approximation of the nonprincipal L-function, including at `1` itself. -/
lemma nonprincipal_eq_packet (hχ : χ ≠ 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = packet χ N s := by
  apply continue_right (fun z _ ↦ DirichletCharacter.differentiable_LFunction hχ z)
    (fun _ hz ↦ differentiableAt_packet χ hN hz) _ hs
  intro z hz
  simpa [periodMean_nonprincipal χ hχ] using packet_eq_right χ hN hz

/-- The numerator of the only possible pole term in the cutoff expansion. -/
noncomputable def polarNumer (N : ℕ) (s : ℂ) := periodMean χ * (N:ℂ) ^ (1-s)

lemma differentiable_polarNumer {N : ℕ} (hN : 0 < N) : Differentiable ℂ (polarNumer χ N) := by
  intro z
  exact (((differentiableAt_id.const_sub 1).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hN.ne'))).const_mul _)

/-- Uniform approximate L-series identity on the continued half-plane, away from the pole. -/
lemma LFunction_eq_packet_add {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    χ.LFunction s = packet χ N s + polarNumer χ N s / (s-1) := by
  by_cases hχ : χ ≠ 1
  · simp [nonprincipal_eq_packet χ hχ hN hs, polarNumer, periodMean_nonprincipal χ hχ]
  push Not at hχ
  subst χ
  let χ : DirichletCharacter ℂ q := 1
  let P (z : ℂ) := ∏ p ∈ q.primeFactors, (1 - (p:ℂ)^(-z))
  let F (z : ℂ) := P z * riemannZeta₁ z
  have hF : ∀ z : ℂ, z ≠ 1 → F z = (z-1) * χ.LFunction z := by
    intro z hz
    change _ = (z-1) * DirichletCharacter.LFunctionTrivChar q z
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz, riemannZeta_eq_inv_sub_mul hz]
    dsimp [F, P]; field_simp
  have he : F s = (s-1) * packet χ N s + polarNumer χ N s := by
    apply continue_right (f := F) (g := fun z ↦ (z-1) * packet χ N z + polarNumer χ N z) _ _ _ hs
    · intro z _
      apply DifferentiableAt.mul _ (differentiable_riemannZeta₁ z)
      apply DifferentiableAt.fun_finsetProd
      intro p hp
      have hpn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
      exact (differentiableAt_id.neg.const_cpow (Or.inl hpn)).const_sub _
    · intro z hz
      exact ((differentiableAt_id.sub_const _).mul (differentiableAt_packet χ hN hz)).add
        (differentiable_polarNumer χ hN z)
    · intro z hz
      have hz' : z ≠ 1 := fun h ↦ by simp [h] at hz
      rw [hF z hz', packet_eq_right χ hN hz, polarNumer]
      field_simp [sub_ne_zero.mpr hz']
  rw [hF s hs₁] at he
  change χ.LFunction s = _
  field_simp [sub_ne_zero.mpr hs₁]
  linear_combination he

end Erdos970.SWBounds

/-! # Uniform bounds at a polynomial cutoff -/
namespace Erdos970.SWBounds

open Complex Finset Filter MeasureTheory Topology Asymptotics Metric

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Explicit remainder estimate; unlike absolute Dirichlet-series bounds this holds left
of the line of absolute convergence. -/
lemma norm_packet_sub_poly_le {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    ‖packet χ N s - poly χ N s‖ ≤ ‖s‖ * ((N:ℝ) ^ (-s.re) / s.re * (3 * q)) := by
  rw [packet, add_sub_cancel_left, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_mellin_discrepancy_le χ hN hs) (norm_nonneg _)

/-- Explicit approximate Dirichlet-polynomial formula, including its polar term. At `1`
this statement applies to nonprincipal characters only (their polar numerator vanishes). -/
lemma norm_truncation_error {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re)
    (hreg : s ≠ 1 ∨ χ ≠ 1) :
    ‖χ.LFunction s - (poly χ N s + polarNumer χ N s / (s-1))‖ ≤
      ‖s‖ * ((N:ℝ)^(-s.re) / s.re * (3*q)) := by
  rcases hreg with h | h
  · rw [LFunction_eq_packet_add χ hN hs h, add_sub_add_right_eq_sub]
    exact norm_packet_sub_poly_le χ hN hs
  · simpa only [nonprincipal_eq_packet χ h hN hs, polarNumer,
      periodMean_nonprincipal χ h, zero_mul, zero_div, add_zero] using norm_packet_sub_poly_le χ hN hs

omit [NeZero q] in
lemma norm_poly_le (N : ℕ) {s : ℂ} {w : ℝ} (hw : 0 ≤ w) (hs : 1-w ≤ s.re) :
    ‖poly χ N s‖ ≤ (N:ℝ)^w * (1 + Real.log N) := by
  calc _ ≤ ∑ k ∈ Icc 1 N, (N:ℝ)^w * (k:ℝ)⁻¹ := by
            apply norm_sum_le_of_le
            intro k hk
            obtain ⟨hk1,hkN⟩ := mem_Icc.mp hk
            have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
            have hk₀ := zero_lt_one.trans_le hk'
            calc ‖χ (k:ZMod q) * (k:ℂ)^(-s)‖ ≤ 1 * (k:ℝ)^(-s.re) := by
                    rw [norm_mul, norm_natCast_cpow_of_pos hk1, neg_re]
                    gcongr; exact χ.norm_le_one _
                 _ ≤ (k:ℝ)^(w + (-1:ℝ)) := by
                    rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hk' (by linarith)
                 _ ≤ _ := by
                    rw [Real.rpow_add hk₀, Real.rpow_neg_one]
                    exact mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hkN) hw) (by positivity)
       _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum,
              Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log N) (by positivity)

lemma norm_polarNumer_le {N : ℕ} (hN : 0 < N) {s : ℂ} {w : ℝ} (hs : 1-w ≤ s.re) :
    ‖polarNumer χ N s‖ ≤ (N:ℝ)^w := by
  calc _ = ‖periodMean χ‖ * (N:ℝ)^(1-s.re) := by
            simp only [polarNumer, norm_mul, norm_natCast_cpow_of_pos hN, sub_re, one_re]
       _ ≤ 1 * (N:ℝ)^w := by
            apply mul_le_mul (norm_periodMean_le χ) _ (by positivity) zero_le_one
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
       _ = _ := one_mul _

/-- On `re s ≥ 1/2`, a cutoff with `√N ≥ q‖s‖` leaves a bounded remainder. -/
lemma norm_packet_le {N : ℕ} (hN : 0 < N) {s : ℂ} {w : ℝ} (hw : 0 ≤ w)
    (hs : 1-w ≤ s.re) (hhalf : 1/2 ≤ s.re)
    (hcut : ‖s‖ * q ≤ (N:ℝ)^(1/2:ℝ)) :
    ‖packet χ N s‖ ≤ (N:ℝ)^w * (1 + Real.log N) + 6 := by
  have hs₀ : 0 < s.re := by linarith
  have hn₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hp : (N:ℝ)^(-s.re) ≤ ((N:ℝ)^(1/2:ℝ))⁻¹ := by
    rw [← Real.rpow_neg hn₀.le]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
      (neg_le_neg hhalf)
  calc _ ≤ ‖poly χ N s‖ + ‖packet χ N s - poly χ N s‖ := by
            simpa only [add_sub_cancel] using norm_add_le (poly χ N s) (packet χ N s - poly χ N s)
       _ ≤ (N:ℝ)^w * (1 + Real.log N) + ‖s‖ * ((N:ℝ)^(-s.re) / s.re * (3*q)) :=
            add_le_add (norm_poly_le χ N hw hs) (norm_packet_sub_poly_le χ hN hs₀)
       _ ≤ _ := by
            gcongr
            calc ‖s‖ * ((N:ℝ)^(-s.re) / s.re * (3*q)) =
                   (‖s‖ * q * (N:ℝ)^(-s.re)) * 3 / s.re := by ring
                 _ ≤ ((N:ℝ)^(1/2:ℝ) * ((N:ℝ)^(1/2:ℝ))⁻¹) * 3 / s.re := by gcongr
                 _ ≤ _ := by rw [mul_inv_cancel₀ (by positivity)]; apply (div_le_iff₀ hs₀).mpr; linarith

private lemma cap_log {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r) :
    1 + Real.log x ≤ (1 + 1/r) * x^r := by
  have hle := Real.log_le_self (Real.rpow_nonneg (zero_le_one.trans hx) r)
  rw [Real.log_rpow (zero_lt_one.trans_le hx)] at hle
  have he : Real.log x ≤ x^r / r := (le_div_iff₀ hr).2 (mul_comm (Real.log x) r ▸ hle)
  have hpow := Real.one_le_rpow hx hr.le
  calc 1 + Real.log x ≤ x^r + x^r / r := add_le_add hpow he
       _ = _ := by ring

/-- The uniform cutoff has no dependence on the particular point, modulus, or character. -/
noncomputable def cutoff (L C : ℝ) := ⌈L ^ (4*C+4)⌉₊

private lemma cutoff_spec {L C : ℝ} (hL : 2 ≤ L) (hC : 0 < C) :
    0 < cutoff L C ∧ (cutoff L C : ℝ) ≤ L ^ (4*C+5) ∧
      4 * (L^C * L^C) ≤ (cutoff L C : ℝ)^(1/2:ℝ) := by
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  set X := L ^ (4*C+4)
  have hX : 1 ≤ X := Real.one_le_rpow hL1 (by linarith)
  have hN : X ≤ (cutoff L C : ℝ) := Nat.le_ceil _
  refine ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le hX), ?_, ?_⟩
  · calc (cutoff L C : ℝ) ≤ X+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ X)).le
         _ ≤ X * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (zero_le_one.trans hX)]
         _ = _ := by rw [show 4*C+5 = (4*C+4)+1 by ring, Real.rpow_add hLp, Real.rpow_one]
  · calc 4 * (L^C * L^C) ≤ L^(2:ℕ) * (L^C * L^C) := by gcongr; nlinarith
         _ = X^(1/2:ℝ) := by
           dsimp only [X]
           rw [← Real.rpow_add hLp, ← Real.rpow_natCast L 2, ← Real.rpow_add hLp,
             ← Real.rpow_mul hLp.le]; congr 1; push_cast; ring
         _ ≤ _ := Real.rpow_le_rpow (by positivity) hN (by norm_num)

/-- A first-order bound, used internally for both pieces of the meromorphic expansion. -/
def JetLE (f : ℂ → ℂ) (z : ℂ) (B : ℝ) : Prop := ‖f z‖ ≤ B ∧ ‖deriv f z‖ ≤ B

private lemma cauchy_jet {f : ℂ → ℂ} {s : ℂ} {r K B : ℝ} (hr : 0 < r)
    (hd : DiffContOnCl ℂ f (ball s r)) (hb : ∀ z ∈ closedBall s r, ‖f z‖ ≤ K)
    (hK : K ≤ B) (hKr : K/r ≤ B) : JetLE f s B :=
  ⟨(hb s (mem_closedBall_self hr.le)).trans hK,
    (norm_deriv_le_of_forall_mem_sphere_norm_le hr hd fun z hz ↦ hb z (sphere_subset_closedBall hz)).trans hKr⟩

/-- In fact for a given growth exponent there is a *fixed positive width* in which
both analytic pieces have subpower first jets, uniformly in the modulus and height. -/
theorem exists_width_packet {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^C →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), |s.re-1| ≤ r → |s.im| ≤ L^C →
      0 < cutoff L C ∧ 0 < s.re ∧ JetLE (packet χ (cutoff L C)) s (L^η/4) ∧
        JetLE (polarNumer χ (cutoff L C)) s (L^η/4) := by
  let B := 4*C+5
  have hB : 0 < B := by dsimp [B]; linarith
  let r : ℝ := min (1/8) (η/(8*B))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr₈ : r ≤ 1/8 := min_le_left _ _
  have hexp : B*(3*r) ≤ η/2 := by
    have h := (le_div_iff₀ (show 0 < 8*B by positivity)).mp (min_le_right (1/8:ℝ) (η/(8*B)))
    change r*(8*B) ≤ η at h
    nlinarith [mul_pos hr hB]
  let K := 7+1/r
  have hK : 1 ≤ K := by have := one_div_pos.mpr hr; dsimp [K]; linarith
  have hη₂ : 0 < η/2 := by positivity
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), (tendsto_rpow_atTop hη₂).eventually_ge_atTop
    (max (4*K) (4*(K/r)))] with L hL hbig
  intro q _ hq χ s hσ ht
  let N := cutoff L C
  obtain ⟨hN, hNu, hNc⟩ := cutoff_spec hL hC
  change (N:ℝ) ≤ L^B at hNu
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N:ℝ) := zero_lt_one.trans_le hNr
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  let H := L^(η/2)
  have hH : 1 ≤ H := Real.one_le_rpow hL1 hη₂.le
  have hHp : 0 ≤ H := zero_le_one.trans hH
  have hpower : (N:ℝ)^(3*r) ≤ H := by
    calc _ ≤ (L^B)^(3*r) := Real.rpow_le_rpow hN₀.le hNu (by positivity)
         _ = L^(B*(3*r)) := (Real.rpow_mul hLp.le ..).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 hexp
  have hbudget {a : ℝ} (ha : 4*a ≤ H) : a * H ≤ L^η/4 := by
    have hsq : H * H = L^η := by
      rw [show η = η/2 + η/2 by ring]; exact (Real.rpow_add hLp ..).symm
    rw [← hsq]
    calc a * H ≤ (H/4) * H := mul_le_mul_of_nonneg_right (by linarith) hHp
         _ = _ := by ring
  have hval := hbudget ((le_max_left _ _).trans hbig)
  have hder : K*H/r ≤ L^η/4 := by
    rw [mul_div_right_comm]; exact hbudget ((le_max_right _ _).trans hbig)
  have hT := Real.one_le_rpow hL1 hC.le
  obtain ⟨hσl,hσu⟩ := abs_le.mp hσ
  have hsr : 0 < s.re := by linarith
  have hsn : ‖s‖ ≤ 2 + L^C := by
    have hf := norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hsr] at hf; linarith
  have hbox (z : ℂ) (hz : z ∈ closedBall s r) :
      0 < z.re ∧ ‖packet χ N z‖ ≤ K*H ∧ ‖polarNumer χ N z‖ ≤ K*H := by
    have hd : ‖z-s‖ ≤ r := by simpa [dist_eq_norm] using (mem_closedBall.mp hz)
    have hrz := (abs_re_le_norm (z-s)).trans hd
    rw [sub_re, abs_le] at hrz
    have hlow : 1-2*r ≤ z.re := by linarith [hrz.1]
    have hhalf : 1/2 ≤ z.re := by linarith
    have hzn : ‖z‖ ≤ 4 * L^C := by
      have hn : ‖z‖ ≤ ‖z-s‖ + ‖s‖ := by simpa only [sub_add_cancel] using norm_add_le (z-s) s
      linarith
    have hcut : ‖z‖ * q ≤ (N:ℝ)^(1/2:ℝ) := by
      refine (mul_le_mul hzn hq (by positivity) (by positivity)).trans ?_
      exact (mul_assoc ..).le.trans hNc
    have hextra : (N:ℝ)^(2*r) * (1 + Real.log N) ≤ (1+1/r) * H := by
      calc _ ≤ (N:ℝ)^(2*r) * ((1+1/r) * (N:ℝ)^r) :=
              mul_le_mul_of_nonneg_left (cap_log hNr hr) (by positivity)
           _ = (1+1/r) * (N:ℝ)^(3*r) := by
              rw [mul_left_comm, ← Real.rpow_add hN₀, show 2*r+r = 3*r by ring]
           _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
    refine ⟨by linarith, (norm_packet_le χ hN (by positivity) hlow hhalf hcut).trans ?_,
      (norm_polarNumer_le χ hN hlow).trans ?_⟩
    · dsimp only [K]; linarith
    · calc _ ≤ (N:ℝ)^(3*r) := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
           _ ≤ H := hpower
           _ ≤ K*H := le_mul_of_one_le_left hHp hK
  refine ⟨hN, hsr, cauchy_jet hr ?_ (fun z hz ↦ (hbox z hz).2.1) hval hder,
    cauchy_jet hr (differentiable_polarNumer χ hN).diffContOnCl
      (fun z hz ↦ (hbox z hz).2.2) hval hder⟩
  exact DifferentiableOn.diffContOnCl_ball (U := {z : ℂ | 0 < z.re})
    (fun z hz ↦ (differentiableAt_packet χ hN hz).differentiableWithinAt) fun z hz ↦ (hbox z hz).1

lemma eventually_packet {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^C →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C →
      0 < cutoff L C ∧ 0 < s.re ∧ JetLE (packet χ (cutoff L C)) s (L^η/4) ∧
        JetLE (polarNumer χ (cutoff L C)) s (L^η/4) := by
  obtain ⟨r, hr, hf⟩ := exists_width_packet hC hη
  filter_upwards [hf, (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)).eventually_lt_const hr]
    with L hL hw
  intro q _ hq χ s hs ht
  exact hL q hq χ s (hs.trans hw.le) ht

end Erdos970.SWBounds

/-! # Subpower L-function and derivative bounds for the direct Siegel–Walfisz box -/
namespace Erdos970.SWBounds

open Complex Filter Topology Metric

private lemma nonprincipal_jet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) {B : ℝ} (hP : JetLE (packet χ N) s B) :
    JetLE χ.LFunction s B := by
  have heq : χ.LFunction =ᶠ[𝓝 s] packet χ N :=
    eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs) fun z hz ↦
      nonprincipal_eq_packet χ hχ hN hz
  exact ⟨heq.eq_of_nhds.symm ▸ hP.1, heq.deriv_eq.symm ▸ hP.2⟩

private lemma meromorphic_jet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) {B : ℝ}
    (hP : JetLE (packet χ N) s (B/4)) (hU : JetLE (polarNumer χ N) s (B/4)) :
    ‖χ.LFunction s‖ ≤ B * (1 + ‖s-1‖⁻¹) ∧
      ‖deriv χ.LFunction s‖ ≤ B * (1 + (‖s-1‖⁻¹)^2) := by
  let P := packet χ N
  let U := polarNumer χ N
  change ‖P s‖ ≤ _ ∧ ‖deriv P s‖ ≤ _ at hP
  change ‖U s‖ ≤ _ ∧ ‖deriv U s‖ ≤ _ at hU
  let u := ‖s-1‖⁻¹
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hB : 0 ≤ B := by linarith [norm_nonneg (P s), hP.1]
  have heq : χ.LFunction =ᶠ[𝓝 s] fun z ↦ P z + U z * (z-1)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs,
      compl_singleton_mem_nhds hs₁] with z hz hz'
    simpa only [div_eq_mul_inv] using LFunction_eq_packet_add χ hN hz hz'
  have hInv : HasDerivAt (fun z : ℂ ↦ (z-1)⁻¹) (-((s-1)⁻¹)^2) s := by
    simpa only [Pi.inv_apply, id_eq, div_eq_mul_inv, ← inv_pow, neg_one_mul] using!
      ((hasDerivAt_id s).sub_const 1).fun_inv (sub_ne_zero.mpr hs₁)
  have hD := (differentiableAt_packet χ hN hs).hasDerivAt.add
    ((differentiable_polarNumer χ hN s).hasDerivAt.mul hInv)
  have hD' : deriv χ.LFunction s = deriv P s + (deriv U s * (s-1)⁻¹ + U s * (-((s-1)⁻¹)^2)) :=
    heq.deriv_eq.trans hD.deriv
  constructor
  · calc ‖χ.LFunction s‖ ≤ ‖P s‖ + ‖U s‖ * u := by
              rw [heq.eq_of_nhds]; simpa only [norm_mul, norm_inv] using norm_add_le (P s) (U s * (s-1)⁻¹)
         _ ≤ B/4 + B/4 * u := add_le_add hP.1 (mul_le_mul_of_nonneg_right hU.1 hu)
         _ ≤ _ := by change _ ≤ B*(1+u); nlinarith [mul_nonneg hB hu]
  · calc ‖deriv χ.LFunction s‖ ≤ ‖deriv P s‖ + (‖deriv U s‖ * u + ‖U s‖ * u^2) := by
              rw [hD']
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              refine (norm_add_le _ _).trans_eq ?_
              change ‖deriv U s * (s-1)⁻¹‖ + ‖U s * (-((s-1)⁻¹)^2)‖ = _
              rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_inv]
         _ ≤ B/4 + (B/4 * u + B/4 * u^2) := add_le_add hP.2 (add_le_add
              (mul_le_mul_of_nonneg_right hU.2 hu) (mul_le_mul_of_nonneg_right hU.1 (sq_nonneg _)))
         _ ≤ _ := by
              change _ ≤ B*(1+u^2)
              nlinarith [mul_nonneg hB (sq_nonneg (u-1)), mul_nonneg hB (sq_nonneg u)]

/-- Uniformly for nonprincipal characters of all the indicated moduli, including `s = 1`.
The height, modulus, and point are quantified *after* the eventual threshold in `L`. -/
theorem eventually_nonprincipal {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^C →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ,
      |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C →
      ‖χ.LFunction s‖ ≤ L^η ∧ ‖deriv χ.LFunction s‖ ≤ L^η := by
  filter_upwards [eventually_packet hC hη, eventually_ge_atTop (1:ℝ)] with L hL hL₁
  intro q _ hq χ hχ s hs ht
  obtain ⟨hN, hsr, hP, _⟩ := hL q hq χ s hs ht
  have h := nonprincipal_jet χ hχ hN hsr hP
  have hb : L^η/4 ≤ L^η := by have := Real.rpow_nonneg (zero_le_one.trans hL₁) η; linarith
  exact ⟨h.1.trans hb,h.2.trans hb⟩

/-- All characters away from `1`, with explicit pole losses. There is no minimum distance
from `1` and no primitiveness hypothesis. -/
theorem eventually_LFunction {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^C →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C →
      s ≠ 1 → ‖χ.LFunction s‖ ≤ L^η * (1 + ‖s-1‖⁻¹) ∧
        ‖deriv χ.LFunction s‖ ≤ L^η * (1 + (‖s-1‖⁻¹)^2) := by
  filter_upwards [eventually_packet hC hη] with L hL
  intro q _ hq χ s hs ht hs₁
  obtain ⟨hN, hsr, hP, hU⟩ := hL q hq χ s hs ht
  exact meromorphic_jet χ hN hsr hs₁ hP hU

/-- Both value and derivative for the principal character, even left of the line `re = 1`. -/
theorem eventually_principal {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^C →
      ∀ s : ℂ, |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C → s ≠ 1 →
        ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤ L^η * (1 + ‖s-1‖⁻¹) ∧
        ‖deriv (DirichletCharacter.LFunctionTrivChar q) s‖ ≤ L^η * (1 + (‖s-1‖⁻¹)^2) := by
  filter_upwards [eventually_LFunction hC hη] with L hL
  intro q _ hq; exact hL q hq 1

/-- Riemann zeta and its first derivative throughout the punctured box. -/
theorem eventually_zeta {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℂ, |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C → s ≠ 1 →
      ‖riemannZeta s‖ ≤ L^η * (1 + ‖s-1‖⁻¹) ∧
      ‖deriv riemannZeta s‖ ≤ L^η * (1 + (‖s-1‖⁻¹)^2) := by
  filter_upwards [eventually_LFunction hC hη, eventually_ge_atTop (1:ℝ)] with L hL hL₁
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hL 1
    (by simpa only [Nat.cast_one] using Real.one_le_rpow hL₁ hC.le) 1

/-- Uniform first jet of the *entire* function `ζ(s) - (s-1)⁻¹`, with its removable
value filled in. Off a fixed unit disk this follows from the box estimate; inside that disk
a single compactness bound works for every `L`. -/
theorem eventually_zeta_regular {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℂ, |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C →
      ‖riemannZeta₀ s‖ ≤ L^η ∧ ‖deriv riemannZeta₀ s‖ ≤ L^η := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (1:ℂ) 1).exists_bound_of_continuousOn
    differentiable_riemannZeta₀.continuous.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall (1:ℂ) 1).exists_bound_of_continuousOn
    differentiable_riemannZeta₀.deriv.continuous.continuousOn
  have hη₂ : 0 < η/2 := by positivity
  filter_upwards [eventually_zeta hC hη₂, (tendsto_rpow_atTop hη).eventually_ge_atTop (max K D),
    (tendsto_rpow_atTop hη₂).eventually_ge_atTop 3, eventually_ge_atTop (1:ℝ)] with L hf hb hH hL
  intro s hs ht
  by_cases hnear : s ∈ closedBall (1:ℂ) 1
  · exact ⟨(hK s hnear).trans ((le_max_left ..).trans hb), (hD s hnear).trans ((le_max_right ..).trans hb)⟩
  have hs₁ : s ≠ 1 := fun e ↦ hnear (e ▸ mem_closedBall_self zero_le_one)
  have hfar : 1 ≤ ‖s-1‖ := by rw [mem_closedBall, dist_eq_norm, not_le] at hnear; exact hnear.le
  let u := ‖s-1‖⁻¹
  have hu : 0 ≤ u := inv_nonneg.mpr (norm_nonneg _)
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ hfar
  have hu₂ : u^2 ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu₁)]
  let H := L^(η/2)
  have hHp : 0 ≤ H := by dsimp [H]; linarith
  have hb' : 2*H+1 ≤ L^η := by
    have hsq : H*H = L^η := by rw [← Real.rpow_add (zero_lt_one.trans_le hL)]; ring_nf
    rw [← hsq]; change 3 ≤ H at hH
    nlinarith [mul_nonneg (sub_nonneg.mpr hH) hHp]
  have hz := hf s hs ht hs₁
  have he : riemannZeta₀ s = riemannZeta s - (s-1)⁻¹ := by
    linear_combination -(riemannZeta_eq_inv_sub_add hs₁)
  have he' : deriv riemannZeta₀ s = deriv riemannZeta s + ((s-1)⁻¹)^2 := by
    linear_combination -(deriv_riemannZeta_eq_neg_inv_sub_sq_add hs₁)
  rw [he, he']
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_inv]; change ‖riemannZeta s‖ + u ≤ _
    refine (add_le_add hz.1 le_rfl).trans (le_trans ?_ hb')
    change H*(1+u)+u ≤ 2*H+1
    nlinarith [mul_le_mul_of_nonneg_left hu₁ hHp]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_inv]; change ‖deriv riemannZeta s‖ + u^2 ≤ _
    refine (add_le_add hz.2 le_rfl).trans (le_trans ?_ hb')
    change H*(1+u^2)+u^2 ≤ 2*H+1
    nlinarith [mul_le_mul_of_nonneg_left hu₂ hHp]

/-- Sharp additive pole losses, not merely multiplicative ones. -/
theorem eventually_zeta_additive {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℂ, |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C → s ≠ 1 →
      ‖riemannZeta s‖ ≤ L^η + ‖s-1‖⁻¹ ∧ ‖deriv riemannZeta s‖ ≤ L^η + (‖s-1‖⁻¹)^2 := by
  filter_upwards [eventually_zeta_regular hC hη] with L hL
  intro s hs ht hs₁
  obtain ⟨h,hd⟩ := hL s hs ht
  constructor
  · rw [riemannZeta_eq_inv_sub_add hs₁, add_comm _ (riemannZeta₀ s)]
    exact (norm_add_le _ _).trans (add_le_add h (norm_inv _).le)
  · rw [deriv_riemannZeta_eq_neg_inv_sub_sq_add hs₁, add_comm _ (deriv riemannZeta₀ s)]
    exact (norm_add_le _ _).trans (add_le_add hd (by rw [norm_neg, norm_pow, norm_inv]))

/-- The stated pole separation costs at most twice the growth exponent for the derivative. -/
theorem eventually_zeta_separated {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℂ, |s.re-1| ≤ L^(-(1/20:ℝ)) → |s.im| ≤ L^C →
      L^(-η) ≤ ‖s-1‖ → ‖riemannZeta s‖ ≤ 2*L^η ∧ ‖deriv riemannZeta s‖ ≤ 2*L^(2*η) := by
  filter_upwards [eventually_zeta_additive hC hη, eventually_ge_atTop (1:ℝ)] with L hf hL
  intro s hs ht hsep
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hpos := Real.rpow_pos_of_pos hLp (-η)
  have hs₁ := sub_ne_zero.mp (norm_pos_iff.mp (hpos.trans_le hsep))
  have hu := inv_anti₀ hpos hsep
  rw [Real.rpow_neg hLp.le, inv_inv] at hu
  obtain ⟨h, hd⟩ := hf s hs ht hs₁
  constructor
  · linarith
  · have hsq : L^(2*η) = (L^η)^2 := by rw [mul_comm (2:ℝ) η]; exact Real.rpow_mul_natCast hLp.le η 2
    rw [hsq]
    have hH := Real.one_le_rpow hL hη.le
    nlinarith [sq_le_sq' (by have := inv_nonneg.mpr (norm_nonneg (s-1)); linarith) hu,
      mul_nonneg (sub_nonneg.mpr hH) (Real.rpow_nonneg hLp.le η)]

/-- To the right of any fixed `1+r`, absolute convergence gives a constant independent
of the conductor, height and real part. -/
lemma norm_LFunction_far_right {r : ℝ} (hr : 0 < r) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1+r ≤ s.re) :
    ‖χ.LFunction s‖ ≤ ∑' n : ℕ, (n:ℝ)^(-(1+r)) := by
  have hsr : 1 < s.re := by linarith
  let f := LSeries.term (fun n : ℕ ↦ χ n) s
  have hfn : Summable (fun n ↦ ‖f n‖) := summable_norm_iff.mpr (χ.LSeriesSummable_of_one_lt_re hsr)
  rw [χ.LFunction_eq_LSeries hsr]
  refine (norm_tsum_le_tsum_norm hfn).trans ?_
  apply Summable.tsum_le_tsum _ hfn (Real.summable_nat_rpow.mpr (by linarith))
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [f, LSeries.term_zero, norm_zero] using (Real.rpow_nonneg (Nat.cast_nonneg 0) (-(1+r)))
  · rw [show f n = χ (n:ZMod q) * (n:ℂ)^(-s) by simp [f, hn, cpow_neg, div_eq_mul_inv],
        norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
    refine (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (by positivity)).trans ?_
    rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (neg_le_neg hs)

/-- Value estimate for all `re s ≥ 1`, with no upper bound on the shift. -/
theorem eventually_right {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^C →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), 1 ≤ s.re → |s.im| ≤ L^C → s ≠ 1 →
        ‖χ.LFunction s‖ ≤ L^η * (1 + ‖s-1‖⁻¹) := by
  obtain ⟨r,hr,hf⟩ := exists_width_packet hC hη
  filter_upwards [hf, (tendsto_rpow_atTop hη).eventually_ge_atTop (∑' n : ℕ, (n:ℝ)^(-(1+r))),
    eventually_ge_atTop (1:ℝ)] with L hL hsum hL₁
  intro q _ hq χ s hs ht hs₁
  by_cases hw : |s.re-1| ≤ r
  · obtain ⟨hN,hsr,hP,hU⟩ := hL q hq χ s hw ht
    exact (meromorphic_jet χ hN hsr hs₁ hP hU).1
  · rw [abs_of_nonneg (sub_nonneg.mpr hs), not_le] at hw
    refine ((norm_LFunction_far_right hr χ (by linarith : 1+r ≤ s.re)).trans hsum).trans ?_
    have := Real.rpow_nonneg (zero_le_one.trans hL₁) η
    nlinarith [mul_nonneg this (inv_nonneg.mpr (norm_nonneg (s-1)))]

/-- The principal value specifically at `s = 1 + δ + 2it`, for every positive shift. -/
theorem eventually_principal_shift {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^C → ∀ (δ t : ℝ),
      0 < δ → |t| ≤ L^C → let s : ℂ := 1 + (δ:ℂ) + 2*t*I
      ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤ L^η * (1 + ‖s-1‖⁻¹) := by
  filter_upwards [eventually_right (C := C+1) (by linarith) hη, eventually_ge_atTop (2:ℝ)] with L hf hL
  intro q _ hq δ t hδ ht s
  have hLp : 0 < L := by linarith
  have hpow := Real.rpow_nonneg hLp.le C
  have hbig : 2*L^C ≤ L^(C+1) := by rw [Real.rpow_add hLp, Real.rpow_one]; nlinarith [mul_nonneg (sub_nonneg.mpr hL) hpow]
  have hsr : s.re = 1 + δ := by simp [s]
  have hsi : s.im = 2*t := by simp [s]
  exact hf q (hq.trans (by linarith)) 1 s (by linarith) (by rw [hsi, abs_mul, abs_of_pos (by norm_num : 0<(2:ℝ))]; linarith)
    (fun h ↦ by rw [h, one_re] at hsr; linarith)

end Erdos970.SWBounds
