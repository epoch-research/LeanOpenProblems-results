import Submission.Proof.Profile4.QuadCore

/-!
# Quadrature at the actual prime nodes

Mertens discrepancy on closed and open cuts controls every prefix, including
that of a strict cut at its right endpoint. Rescaling and the interval Abel
bound then give a single quadrature constant, independent of the test degree.

On a compact range of caps, an open shell strictly inside either cut gives
uniform positive slack for both the degree increase and the logarithmic loss.
-/

set_option autoImplicit false
noncomputable section
namespace Profile4
open Real Set MeasureTheory

private lemma vprime_le_iff {p : ℕ} (hp : p.Prime) {L t : ℝ} (hL : 0 < L) :
    vprime L p ≤ t ↔ (p : ℝ) ≤ exp (L*t) := by
  rw [vprime, div_le_iff₀ hL, mul_comm t L, log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)]

/-- A prefix of either cut is closed in the interior. At the last node we
must keep the original endpoint convention. -/
lemma filter_primeCut_vprime_le {cl : Bool} {L r t : ℝ} (hL : 0 < L) (ht : t ≤ r) :
    (primeCut cl (L*r)).filter (fun p ↦ vprime L p ≤ t) =
      primeCut (if t = r then cl else true) (L*t) := by
  by_cases he : t = r
  · subst t
    rw [if_pos rfl]
    exact Finset.filter_eq_self.mpr fun _ hp ↦ (mem_vprime hL hp).2.2
  · rw [if_neg he]
    ext p
    rw [Finset.mem_filter, mem_primeCut (closed := true)]
    change (_ ∧ _) ↔ p.Prime ∧ (p : ℝ) ≤ exp (L*t)
    constructor
    · rintro ⟨hp, ht'⟩
      have hprime := (mem_primeCut.mp hp).1
      exact ⟨hprime, (vprime_le_iff hprime hL).1 ht'⟩
    · rintro ⟨hp, ht'⟩
      have hr : (p : ℝ) < exp (L*r) := ht'.trans_lt
        (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (lt_of_le_of_ne ht he) hL))
      refine ⟨mem_primeCut.mpr ⟨hp, ?_⟩, (vprime_le_iff hp hL).2 ht'⟩
      cases cl
      · exact hr
      · exact hr.le

/-- Uniform discrepancy of the rescaled prime masses on every prefix of `[0,r]`. -/
theorem quad_prefix_discrepancy : ∃ M ≥ (0 : ℝ), ∀ (cl : Bool) {L r : ℝ}, 0 < L →
    ∀ t ∈ Icc 0 r, |prefixDiscrepancy (primeCut cl (L*r)) (vprime L)
      (fun p ↦ log p / p / L) 0 t| ≤ M / L := by
  obtain ⟨A, hA, ha⟩ := prime_log_mass_discrepancy
  obtain ⟨B, _, hb⟩ := prime_log_mass_discrepancy_open
  refine ⟨max A B, hA.trans (le_max_left ..), ?_⟩
  intro cl L r hL t ht
  have hcut (c : Bool) : |(∑ p ∈ primeCut c (L*t), log p / p) - L*t| ≤ max A B := by
    cases c
    · exact (hb _ (mul_nonneg hL.le ht.1)).trans (le_max_right ..)
    · exact (ha _ (mul_nonneg hL.le ht.1)).trans (le_max_left ..)
  rw [prefixDiscrepancy, prefixMass, filter_primeCut_vprime_le hL ht.2, sub_zero, ← Finset.sum_div]
  let S := primeCut (if t = r then cl else true) (L*t)
  calc
    _ = |((∑ p ∈ S, log p / p) - L*t) / L| := by rw [sub_div, mul_div_cancel_left₀ t hL.ne']
    _ ≤ _ := by
      rw [abs_div, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (hcut _) hL.le

/-- A single absolute Mertens constant controls the quadrature error for
both endpoint conventions, every degree, and every regular test. -/
theorem quad_error : ∃ M ≥ (0 : ℝ), ∀ (cl : Bool) (d : ℕ) {K L r : ℝ} {f : ℝ → ℝ},
    0 ≤ K → 0 < L → 0 ≤ r → Regular d K r f →
    |quad cl L r f - iq r f| ≤ 2*M*K*r^(d+1)/L := by
  obtain ⟨M, hM, hdisc⟩ := quad_prefix_discrepancy
  refine ⟨M, hM, ?_⟩
  intro cl d K L r f hK hL hr hreg
  obtain ⟨hfr, f', hd, htail, hbound⟩ := hreg
  have hi : (∫ t in 0..r, |f' t|) ≤ K*r^(d+1) := calc
    _ ≤ ∫ _ in (0 : ℝ)..r, K*r^d := intervalIntegral.integral_mono_on hr hd.abs
      intervalIntegrable_const fun t ht ↦ (hbound t ht).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 d) hK)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, pow_succ]; ring
  calc
    _ ≤ (M/L) * (|f r| + ∫ t in 0..r, |f' t|) :=
      abs_quadrature_error_le (primeCut cl (L*r)) (vprime L) (fun p ↦ log p / p / L) hr
        (fun _ hp ↦ (mem_vprime hL hp).2) hd htail (hdisc cl hL)
    _ ≤ (M/L) * (K*r^(d+1) + K*r^(d+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfr hi) (div_nonneg hM hL.le)
    _ = _ := by ring

/-- The open shell `a*L < log p < 2*a*L` carries at least `1/4` of
reciprocal-prime mass for all sufficiently large `L`. -/
theorem primeShell_reciprocal_lower (a : ℝ) (ha : 0 < a) :
    ∃ L0 > (0 : ℝ), ∀ L ≥ L0,
      1/4 ≤ ∑ p ∈ primeShell false false (a*L) (2*a*L), 1/(p : ℝ) := by
  obtain ⟨M, hM, hm⟩ := prime_log_mass_shell_discrepancy
  have hL0 : 0 < 2*(M+1)/a := by positivity
  refine ⟨_, hL0, ?_⟩
  intro L hL
  have hpos := hL0.trans_le hL
  have hlarge := (div_le_iff₀ ha).1 hL
  have hu : 0 ≤ a*L := mul_nonneg ha.le hpos.le
  let S := primeShell false false (a*L) (2*a*L)
  have hd := (abs_le.mp (hm false false (a*L) (2*a*L) hu (by linarith only [hu]))).1
  have hlo : (2*a*L)*(1/4) ≤ ∑ p ∈ S, log p / p := by
    dsimp only [S]
    linarith only [hd, hlarge]
  have hhi : (∑ p ∈ S, log p / p) ≤ (2*a*L) * ∑ p ∈ S, 1/(p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp', _, hright⟩ := mem_primeShell.mp hp
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      ((log_lt_iff_lt_exp (Nat.cast_pos.mpr hp'.pos)).2 hright).le (Nat.cast_nonneg p)
  exact le_of_mul_le_mul_left (hlo.trans hhi) (by positivity)

/-- The common minorant for the two slack kernels is `v * Hc (!b) (v⁻¹-1)`
with reciprocal-prime weights. On the selected shell `a < v < 2*a`, its
profile factor is at least the smaller of the two values at `a⁻¹ = 4*S0`. -/
private theorem compact_Hc_first_moment (S0 : ℝ) (hS0 : 3 ≤ S0) :
    ∃ η > (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ L ≥ L0, ∀ (b cl : Bool) (r : ℝ),
      r ∈ Icc (1/S0) (1/2) → η ≤ ∑ p ∈ primeCut cl (L*r),
        (1/(p : ℝ)) * Hc (!b) ((vprime L p)⁻¹-1) * vprime L p := by
  have hS : 0 < S0 := by linarith
  let a := (1/S0)/4
  have ha : 0 < a := by dsimp [a]; positivity
  have h2a : 2*a ≤ 1/S0 := by dsimp only [a]; linarith only [one_div_pos.mpr hS]
  let m := min (Hc false a⁻¹) (Hc true a⁻¹)
  have hm : 0 < m := lt_min (Hc_pos ..) (Hc_pos ..)
  have hmin (c : Bool) : m ≤ Hc c a⁻¹ := by
    cases c
    · exact min_le_left ..
    · exact min_le_right ..
  obtain ⟨L0, hL0, hmass⟩ := primeShell_reciprocal_lower a ha
  refine ⟨(1/4)*m*a, by positivity, L0, hL0, ?_⟩
  intro L hL b cl r hr
  have hpos := hL0.trans_le hL
  let S := primeShell false false (a*L) (2*a*L)
  let W (p : ℕ) := (1/(p : ℝ)) * Hc (!b) ((vprime L p)⁻¹-1)
  have hW (p : ℕ) : 0 ≤ W p := mul_nonneg (by positivity) (Hc_pos ..).le
  have hsub : S ⊆ primeCut cl (L*r) := by
    intro p hp
    obtain ⟨hp', _, hright⟩ := mem_primeShell.mp hp
    have hcap : 2*a*L ≤ L*r := by
      rw [mul_comm L r]
      exact mul_le_mul_of_nonneg_right (h2a.trans hr.1) hpos.le
    have hpr : (p : ℝ) < exp (L*r) := lt_of_lt_of_le hright (exp_le_exp.mpr hcap)
    refine mem_primeCut.mpr ⟨hp', ?_⟩
    cases cl
    · exact hpr
    · exact hpr.le
  have hv (p : ℕ) (hp : p ∈ S) : a ≤ vprime L p := by
    obtain ⟨hp', hleft, _⟩ := mem_primeShell.mp hp
    exact ((lt_div_iff₀ hpos).2 ((lt_log_iff_exp_lt (Nat.cast_pos.mpr hp'.pos)).2 hleft)).le
  have hH (p : ℕ) (hp : p ∈ S) : m ≤ Hc (!b) ((vprime L p)⁻¹-1) :=
    (hmin (!b)).trans (Hc_antitone (!b) (by linarith only [inv_anti₀ ha (hv p hp)]))
  calc
    _ ≤ (∑ p ∈ S, 1/(p : ℝ))*m*a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hmass L hL) hm.le) ha.le
    _ = ∑ p ∈ S, (1/(p : ℝ))*m*a := by simp only [Finset.sum_mul]
    _ ≤ ∑ p ∈ S, W p * vprime L p := Finset.sum_le_sum fun p hp ↦ mul_le_mul
      (mul_le_mul_of_nonneg_left (hH p hp) (by positivity)) (hv p hp) ha.le (hW p)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
      mul_nonneg (hW p) (mem_vprime hpos hp).2.1.le

private lemma slack_kernels {v : ℝ} (hv : 0 ≤ v) (hv₁ : v < 1) :
    v ≤ ((1-v)^3)⁻¹ - ((1-v)^2)⁻¹ ∧ v ≤ ((1-v)^2)⁻¹ * (-log (1-v)) := by
  have h : 0 < 1-v := sub_pos.mpr hv₁
  have hw (j : ℕ) : 1 ≤ ((1-v)^j)⁻¹ :=
    (one_le_inv₀ (pow_pos h _)).2 (pow_le_one₀ h.le (by linarith))
  have heq : ((1-v)^3)⁻¹ - ((1-v)^2)⁻¹ = v * ((1-v)^3)⁻¹ := by
    field_simp [h.ne']
    ring
  have hlog : v ≤ -log (1-v) := by linarith only [log_le_sub_one_of_pos h]
  rw [heq]
  exact ⟨le_mul_of_one_le_right hv (hw 3), hlog.trans
    (le_mul_of_one_le_left (hv.trans hlog) (hw 2))⟩

/-- Uniform positive slack on `1/S0 ≤ r ≤ 1/2`. The same `η` and `L0`
work for both operators, both components, and strict or closed prime cuts. -/
theorem compact_Hc_slack (S0 : ℝ) (hS0 : 3 ≤ S0) :
    ∃ η > (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ L ≥ L0, ∀ (b cl : Bool) (r : ℝ),
      r ∈ Icc (1/S0) (1/2) →
      η ≤ Q 3 cl L r (Hc (!b)) - Q 2 cl L r (Hc (!b)) ∧
      η ≤ ∑ p ∈ primeCut cl (L*r), (1/(p : ℝ)) / (1-vprime L p)^2 *
        Hc (!b) ((vprime L p)⁻¹-1) * (-log (1-vprime L p)) := by
  obtain ⟨η, hη, L0, hL0, hmass⟩ := compact_Hc_first_moment S0 hS0
  refine ⟨η, hη, L0, hL0, ?_⟩
  intro L hL b cl r hr
  let W (p : ℕ) := (1/(p : ℝ)) * Hc (!b) ((vprime L p)⁻¹-1)
  have hW (p : ℕ) : 0 ≤ W p := mul_nonneg (by positivity) (Hc_pos ..).le
  have hk (p : ℕ) (hp : p ∈ primeCut cl (L*r)) :=
    let hv := (mem_vprime (hL0.trans_le hL) hp).2
    slack_kernels hv.1.le (hv.2.trans_lt (hr.2.trans_lt (by norm_num)))
  have hm := hmass L hL b cl r hr
  constructor
  · simp only [Q, ← Finset.sum_sub_distrib]
    apply hm.trans (Finset.sum_le_sum _)
    intro p hp
    calc
      _ ≤ W p * (((1-vprime L p)^3)⁻¹ - ((1-vprime L p)^2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hk p hp).1 (hW p)
      _ = _ := by dsimp only [W]; ring
  · apply hm.trans (Finset.sum_le_sum _)
    intro p hp
    calc
      _ ≤ W p * (((1-vprime L p)^2)⁻¹ * (-log (1-vprime L p))) :=
        mul_le_mul_of_nonneg_left (hk p hp).2 (hW p)
      _ = _ := by dsimp only [W]; ring

end Profile4
