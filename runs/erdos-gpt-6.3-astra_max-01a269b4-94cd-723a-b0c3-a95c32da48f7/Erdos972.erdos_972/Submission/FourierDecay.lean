import Submission.Spectrum

/-!
# A Fourier decay criterion on log-slopes

Partition frequencies at `2^(2^j)`. On each block the integrated prime energy is
`O(2^j)` even when the upper frequency is proportional to the prime band.
In particular, decay of the Fourier transform as `O(1/log²)` rules out a
probability measure supported on a uniform-threshold exceptional set.
-/

noncomputable section
namespace Erdos972.Spectral
open MeasureTheory Filter Finset Erdos972.Analytic
open scoped Topology

variable {B T N j : ℕ} {H L C s D : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def transform (μ : Measure ℝ) (t : ℝ) := ∫ x, osc (t*x) ∂μ

lemma cosine_le (s t : ℝ) : |cosine μ s t| ≤ ‖transform μ t‖ := by
  have hi : Integrable (fun x => osc (t*(x-s))) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with x
    simp
  have h := Complex.reCLM.integral_comp_comm hi
  have h' : cosine μ s t = (∫ x, osc (t*(x-s)) ∂μ).re := by
    change (∫ x, (osc (t*(x-s))).re ∂μ) = (∫ x, osc (t*(x-s)) ∂μ).re at h
    simpa only [osc, Complex.exp_ofReal_mul_I_re, cosine] using h
  rw [h']
  apply (Complex.abs_re_le_norm _).trans
  simp_rw [show ∀ x : ℝ, t*(x-s) = t*x + -(t*s) by intros; ring, osc_add,
    integral_mul_const, norm_mul, norm_osc, mul_one]
  exact le_rfl

/-- Endpoints grow doubly exponentially. -/
def edge (j : ℕ) : ℝ := 2^(2^j : ℕ)

private lemma edge_mono : Monotone edge := fun _ _ h =>
  pow_le_pow_right₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) h)

lemma edge_limit : Tendsto edge atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))

lemma edge_log (j : ℕ) : Real.log (edge j) = 2^j * Real.log 2 := by
  simp [edge, Real.log_pow]

private lemma edge_upper (h : L ≤ edge (j+1)) (hl : 0 < L) :
    1 + Real.log (2*L) ≤ 4*2^j := by
  rw [Real.log_mul (by norm_num) hl.ne']
  have h₁ := Real.log_le_log hl h
  rw [edge_log, pow_succ] at h₁
  have h₂ : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (2:ℝ)^j by positivity)]

/-- A summable bound on the Fourier maxima over blocks, weighted by log frequency. -/
def Decays (μ : Measure ℝ) : Prop := ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧
  Summable (fun j => (2:ℝ)^j * b j) ∧
  ∀ j t, edge j ≤ t → t ≤ edge (j+1) → ‖transform μ t‖ ≤ b j

omit [IsProbabilityMeasure μ] in
lemma decays_of_log (hD : 0 ≤ D)
    (h : ∀ t ≥ 2, ‖transform μ t‖ ≤ D / (Real.log t)^2) : Decays μ := by
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨fun j => D / (2^j * Real.log 2)^2, fun _ => by positivity, ?_, ?_⟩
  · have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_left
      (D / (Real.log 2)^2)
    refine hs.congr fun j => ?_
    rw [inv_pow]
    field_simp
  · intro j t ht _
    have h₀ : 2 ≤ t := le_trans (show 2 ≤ edge j by simpa [edge] using edge_mono (Nat.zero_le j)) ht
    refine (h t h₀).trans (div_le_div_of_nonneg_left hD (by positivity)
      (pow_le_pow_left₀ (by positivity) ?_ 2))
    rw [← edge_log]
    exact Real.log_le_log (by unfold edge; positivity) ht

private lemma block_bound (hB : 0 < B) (hT : 2 ≤ T) (hH : H ≤ C*T) (hs : ℝ)
    {a b r : ℝ} (ha : B ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (hd : edge j ≤ a) (hu : b ≤ edge (j+1)) (hr : 0 ≤ r)
    (hf : ∀ t, edge j ≤ t → t ≤ edge (j+1) → ‖transform μ t‖ ≤ r) :
    |∫ t in a..b, signal μ B T H hs t| ≤ 4*E B C * (2^j * r) := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb' := ha'.trans_le hab
  have hH' := hb'.trans_le hb
  have hC := pos_of_mul_pos_left (hH'.trans_le hH) (Nat.cast_nonneg _)
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  calc
    _ ≤ ∫ t in a..b, energy B T t * r := by
      apply intervalIntegral.integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro t ht
      have ht' := ha'.trans_le ht.1
      rw [signal, abs_mul, abs_mul, abs_of_nonneg (energy_nonneg B T t),
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hH').mpr (ht.2.trans hb)))]
      apply (mul_le_of_le_one_left (mul_nonneg (energy_nonneg B T t) (abs_nonneg _))
        (sub_le_self _ (div_nonneg ht'.le hH'.le))).trans
      exact mul_le_mul_of_nonneg_left ((cosine_le hs t).trans (hf t (hd.trans ht.1) (ht.2.trans hu)))
        (energy_nonneg B T t)
    _ ≤ (E B C * (4*2^j)) * r := by
      rw [intervalIntegral.integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ hr
      refine (intervalIntegral.integral_mono_interval ha'.le hab (le_refl b) ?_
        ((continuous_energy B T).intervalIntegrable _ _)).trans ?_
      · filter_upwards with t using energy_nonneg B T t
      exact (mean_square hT hB (ha.trans hab) (hb.trans hH)).trans
        (mul_le_mul_of_nonneg_left (edge_upper hu hb') (E_nonneg B hC.le))
    _ = _ := by ring

lemma full_bound (hB : 0 < B) (hT : 2 ≤ T) (hH : H ≤ C*T) (s : ℝ)
    {m : ℕ} (hbm : B ≤ edge m) (hm : edge m ≤ H)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hs : Summable fun j => (2:ℝ)^j * b j)
    (hf : ∀ j t, edge j ≤ t → t ≤ edge (j+1) → ‖transform μ t‖ ≤ b j) :
    |tail μ B T (edge m) H s| ≤ 4*E B C * ∑' k, (2:ℝ)^(k+m) * b (k+m) := by
  obtain ⟨n,hn⟩ := (edge_limit.eventually (eventually_ge_atTop H)).exists
  let a (k : ℕ) := min (edge (k+m)) H
  have h₀ : a 0 = edge m := by simp [a,min_eq_left hm]
  have h₁ : a n = H := min_eq_right (hn.trans (edge_mono (Nat.le_add_right n m)))
  have hC := pos_of_mul_pos_left ((lt_of_lt_of_le (by positivity : (0:ℝ) < B)
    ((hbm.trans hm).trans hH))) (Nat.cast_nonneg _)
  have he := E_nonneg B hC.le
  unfold tail
  rw [← h₀, ← h₁] -- use a separate telescoping identity below
  have htel := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n) (μ := volume)
    (f := signal μ B T (a n) s) (fun _ _ => (continuous_signal ..).intervalIntegrable _ _)
  rw [← htel, h₁]
  have hu := ((summable_nat_add_iff m).mpr hs).sum_le_tsum (range n) (fun i _ => by
    exact mul_nonneg (by positivity) (hb _))
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : H ≤ edge (i+m)
  · have ha : a i = H := min_eq_right hi
    have ha' : a (i+1) = H := min_eq_right (hi.trans (edge_mono (by omega)))
    rw [ha,ha',intervalIntegral.integral_same, abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hb _))
  · have hi' := (not_le.mp hi).le
    have ha : a i = edge (i+m) := min_eq_left hi'
    rw [ha]
    apply block_bound hB hT hH s (hbm.trans (edge_mono (by omega)))
      (le_min (edge_mono (by omega)) hi') (min_le_right ..) le_rfl _ (hb _) (hf (i+m))
    exact (min_le_left ..).trans (edge_mono (by omega))

/-- With Fourier decay, the contrast detects mass uniformly over the laws of the log-slope. -/
theorem response_lower (hB : 0 < B) (h : C + 3 ≤ Real.log B) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : Measure ℝ, ∀ [IsProbabilityMeasure ν],
      (∀ᵐ x ∂ν, x ∈ Set.Icc 0 C) → Decays ν → ∀ᶠ T : ℕ in atTop, c ≤ response ν B T := by
  obtain ⟨c,hc,hmain⟩ := response_or_tail hB h hC
  refine ⟨c,hc,?_⟩
  rintro ν _ hl ⟨b,hb,hs,hf⟩
  let R := 16*(4*Real.pi*B)
  have ht := (tendsto_sum_nat_add (fun j => (2:ℝ)^j * b j)).const_mul (4*E B R)
  rw [mul_zero] at ht
  obtain ⟨m,hm,h⟩ := ((edge_limit.eventually (eventually_ge_atTop (B:ℝ))).and
    (ht.eventually_lt_const hc)).exists
  filter_upwards [hmain ν hl (edge m) (by unfold edge; positivity), eventually_ge_atTop 2]
    with T hT ht'
  refine hT.resolve_right ?_
  rintro ⟨H,s,hM,hH,_,_,hf'⟩
  have hH' : H ≤ R*T := by unfold R; unfold scale at hH; linarith
  exact h.not_ge (hf'.trans (full_bound hB ht' hH' s hm hM hb hs hf))

theorem no_decay (hC : 0 ≤ C) (hc : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 C)
    (hb : ∀ᵐ x ∂μ, bad N x) : ¬ Decays μ := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (C+3))
  have hB₀ : 0 < B := by exact_mod_cast (Real.exp_pos _).trans hB
  have hB' : C+3 ≤ Real.log B := by
    simpa using Real.log_le_log (Real.exp_pos _) hB.le
  obtain ⟨c,hc',hbad⟩ := tail_obstruction μ hB₀ hB' hC hc hb
  rintro ⟨b,hb',hs,hf⟩
  let R := 16*(4*Real.pi*B)
  have ht := (tendsto_sum_nat_add (fun j => (2:ℝ)^j * b j)).const_mul (4*E B R)
  rw [mul_zero] at ht
  obtain ⟨m,hm,h⟩ := ((edge_limit.eventually (eventually_ge_atTop (B:ℝ))).and
    (ht.eventually_lt_const hc')).exists
  obtain ⟨T,hT,H,s,hM,hH,_,_,hf'⟩ := ((eventually_ge_atTop 2).and
    (hbad (edge m) (by unfold edge; positivity))).exists
  have hH' : H ≤ R*T := by unfold R; unfold scale at hH; linarith
  exact h.not_ge (hf'.trans (full_bound hB₀ hT hH' s hm hM hb' hs hf))

/-- The pointwise obstruction without measures. -/
theorem point_obstruction {α : ℝ} (hα : 1 < α) (hB : 0 < B)
    (h : Real.log α + 3 ≤ Real.log B)
    (hf : {p : ℕ | p.Prime ∧ Nat.Prime ⌊α*p⌋₊}.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∀ M ≥ (0:ℝ), ∀ᶠ T : ℕ in atTop,
      ∃ H s : ℝ, M ≤ H ∧ H ≤ 16*scale B T ∧ 0 ≤ s ∧ H*s ≤ 16*Real.pi ∧
        c ≤ |∫ t in M..H, (1-t/H) * (energy B T t * Real.cos (t*(Real.log α - s)))| := by
  obtain ⟨N,hN⟩ := hf.bddAbove
  have hp := Real.log_nonneg hα.le
  have hbad : bad (N+1) (Real.log α) := by
    intro p h₁ h₂ h₃
    rw [Real.exp_log (zero_lt_one.trans hα)] at h₃
    exact (Nat.not_le_of_lt h₁) (hN (show p ∈ {p : ℕ | p.Prime ∧ Nat.Prime ⌊α*p⌋₊} from ⟨h₂,h₃⟩))
  have he := tail_obstruction (Measure.dirac (Real.log α)) (N := N+1) hB h hp
    (by rw [ae_dirac_eq]; exact ⟨hp,le_rfl⟩) (by rw [ae_dirac_eq]; exact hbad)
  simpa only [tail,signal,cosine,integral_dirac] using he

/-- A sufficient pointwise spectral test. The upper frequency and the permissible change
of phase have reciprocal scales; only one sufficiently good prime band is needed at each
error tolerance, provided that its lower endpoint can be chosen arbitrarily large. -/
theorem of_point_estimate {α : ℝ} (hα : 1 < α) (hB : 0 < B)
    (h : Real.log α + 3 ≤ Real.log B)
    (hest : ∀ c : ℝ, 0 < c → ∃ M ≥ (0:ℝ), ∃ᶠ T : ℕ in atTop,
      ∀ H s : ℝ, M ≤ H → H ≤ 16*scale B T → 0 ≤ s → H*s ≤ 16*Real.pi →
        |∫ t in M..H, (1-t/H) * (energy B T t * Real.cos (t*(Real.log α - s)))| < c) :
    {p : ℕ | p.Prime ∧ Nat.Prime ⌊α*p⌋₊}.Infinite := by
  intro hf
  obtain ⟨c,hc,he⟩ := point_obstruction hα hB h hf
  obtain ⟨M,hM,hf'⟩ := hest c hc
  obtain ⟨T,hT,H,s,h₁,h₂,h₃,h₄,h₅⟩ := (hf'.and_eventually (he M hM)).exists
  exact (hT H s h₁ h₂ h₃ h₄).not_ge h₅

end Erdos972.Spectral
