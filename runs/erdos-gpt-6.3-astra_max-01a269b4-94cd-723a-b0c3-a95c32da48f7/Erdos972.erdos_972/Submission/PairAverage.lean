import Submission.PairUpper
import Submission.PrimeIntervals
import Mathlib.MeasureTheory.Function.Floor

/-! Average of the simultaneous-primality count over slope intervals. -/

noncomputable section
namespace Erdos972

open MeasureTheory Finset Filter Analytic
open scoped Topology

variable {a b : ℝ} {B T N : ℕ}

private def success (p : ℕ) (x : ℝ) : ℝ := if Nat.Prime ⌊x*p⌋₊ then 1 else 0

private lemma success_meas (p : ℕ) : Measurable (success p) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (Set.to_countable {n : ℕ | n.Prime}).measurableSet.preimage
    ((measurable_id'.mul_const (p:ℝ)).nat_floor)

private lemma success_int (p : ℕ) : IntegrableOn (success p) (Set.Icc a b) := by
  apply Integrable.mono' (integrableOn_const (C := 1) measure_Icc_lt_top.ne)
    (success_meas p).aestronglyMeasurable
  exact Eventually.of_forall fun x => by unfold success; split <;> simp

private def cell (p n : ℕ) : Set ℝ := Set.Ico ((n:ℝ)/p) (((n:ℝ)+1)/p)

private lemma success_integral (ha : 1 < a) (B : ℕ) {p : ℕ} (hp : 0 < p) :
    #(targets a b B p) / (p:ℝ) ≤ ∫ x in Set.Icc a b, success p x := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  classical
  let f (n : ℕ) := (cell p n).indicator (fun _ => (1:ℝ))
  have h₀ (n : ℕ) : IntegrableOn (f n) (Set.Icc a b) :=
    (integrable_const (μ := volume.restrict (Set.Icc a b)) 1).indicator measurableSet_Ico
  have h₁ (n : ℕ) (hn : n ∈ targets a b B p) :
      (∫ x in Set.Icc a b, f n x) = 1/(p:ℝ) := by
    obtain ⟨_,_,h,h'⟩ := mem_filter.mp hn
    have h₂ : cell p n ⊆ Set.Icc a b := fun _ hx =>
      ⟨((le_div_iff₀ hp').mpr h).trans hx.1, hx.2.le.trans ((div_le_iff₀ hp').mpr h')⟩
    unfold f
    rw [setIntegral_indicator (show MeasurableSet (cell p n) from measurableSet_Ico), Set.inter_eq_self_of_subset_right h₂,
      setIntegral_const, smul_eq_mul, mul_one, cell, Real.volume_real_Ico,
      ← sub_div, add_sub_cancel_left, max_eq_left (by positivity)]
  have h₂ : (∫ x in Set.Icc a b, ∑ n ∈ targets a b B p, f n x) =
      #(targets a b B p) / (p:ℝ) := by
    rw [integral_finsetSum _ (fun n _ => h₀ n), sum_congr rfl h₁, sum_const, nsmul_eq_mul]
    ring
  rw [← h₂]
  apply setIntegral_mono_on (integrable_finsetSum _ (fun n _ => h₀ n)) (success_int _)
    measurableSet_Icc
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  have he (n : ℕ) (_ : n ∈ targets a b B p) :
      f n x = if ⌊x*p⌋₊ = n then 1 else 0 := by
    have hi : x ∈ cell p n ↔ ⌊x*p⌋₊ = n := by
      rw [cell,Set.mem_Ico, Nat.floor_eq_iff (by positivity),
        div_le_iff₀ hp',lt_div_iff₀ hp']
    simp only [f,Set.indicator_apply,hi]
  rw [sum_congr rfl he, sum_ite_eq]
  split
  next h => simp [success,(mem_filter.mp h).2.1]
  next => unfold success; split <;> simp

lemma pairs_meas (T : ℕ) : Measurable (pairs T) :=
  (inputs T).measurable_fun_sum (f := success) (fun p _ => success_meas p)

lemma pairs_int (T : ℕ) : IntegrableOn (pairs T) (Set.Icc a b) :=
  integrable_finsetSum _ (f := success) (fun p _ => success_int p)

lemma input_pos (hT : 10000 ≤ T) : (0:ℝ) < #(inputs T) := by
  have he : 0 < #(Fourier.primes T) :=
    (pow_pos (by omega : 0 < T) _).trans_le (Sieve.prime_card_lower hT)
  linarith only [inputs_size hT, show (0:ℝ) < #(Fourier.primes T) by exact_mod_cast he]

/-- Simultaneous pairs, normalized relative to the size of the input prime set. -/
def intensity (T : ℕ) (x : ℝ) := pairs T x * Real.log T / #(inputs T)

def rate (B : ℕ) := primeRate B / 3002

lemma rate_pos (h : 0 < B) : 0 < rate B := div_pos (primeRate_pos h) (by norm_num)

theorem mean_lower (ha : 1 < a) (hab : a < b) (hb : b ≤ B) :
    ∀ᶠ T : ℕ in atTop, 2 * rate B * (b-a) ≤ ∫ x in Set.Icc a b, intensity T x := by
  filter_upwards [target_count ha hab hb, eventually_ge_atTop 10000] with T hT hT'
  have hl := Real.log_nonneg (show 1 ≤ (T:ℝ) by exact_mod_cast (show 1 ≤ T by omega))
  have h₁ (p : ℕ) (hp : p ∈ inputs T) :
      primeRate B * (b-a)/1501 ≤ (∫ x in Set.Icc a b, success p x) * Real.log T := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    obtain ⟨h,hp'⟩ := mem_filter.mp h
    exact (hT _ h' (mem_range.mp h)).trans
      (mul_le_mul_of_nonneg_right (success_integral ha B hp'.pos) hl)
  have h₂ := sum_le_sum h₁
  rw [sum_const, nsmul_eq_mul, ← sum_mul,
    ← integral_finsetSum (inputs T) (f := success) (fun p _ => success_int p)] at h₂
  change (↑(#(inputs T)):ℝ) * _ ≤ (∫ x in Set.Icc a b, pairs T x) * _ at h₂
  unfold intensity rate
  rw [integral_div, integral_mul_const, le_div_iff₀ (input_pos hT')]
  linarith only [h₂]

/-- Slopes with at least the indicated normalized count at a later scale. -/
def active (B N : ℕ) : Set ℝ := ⋃ T : ℕ, ⋃ (_ : N < T), {x | rate B < intensity T x}

lemma measurable_active (B N : ℕ) : MeasurableSet (active B N) := by
  refine MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    (((pairs_meas T).mul_const (Real.log T)).div_const (↑(#(inputs T)) : ℝ))

set_option exponentiation.threshold 4096

private lemma intensity_upper (hT : 4^1500 ≤ T) (hN : N < T)
    {x : ℝ} (hx : 1 < x) (hx' : x ≤ B) :
    intensity T x ≤ rate B + (active B N).indicator (fun _ => 3000) x +
      (arcs B T).indicator (fun _ => Real.log T) x := by
  have hl := Real.log_nonneg (show 1 ≤ (T:ℝ) by exact_mod_cast (show 1 ≤ T by omega))
  have h₀ := input_pos (by omega : 10000 ≤ T)
  have hB : 0 < B := by exact_mod_cast (show 0 < (B:ℝ) by linarith)
  have hr := rate_pos hB
  by_cases hh : x ∈ arcs B T
  · rw [Set.indicator_of_mem hh]
    have h : intensity T x ≤ Real.log T := by
      rw [intensity, div_le_iff₀ h₀, mul_comm (Real.log T)]
      exact mul_le_mul_of_nonneg_right (pairs_le T x) hl
    exact le_add_of_nonneg_of_le (add_nonneg hr.le
      (Set.indicator_nonneg (fun _ _ => by norm_num) _)) h
  rw [Set.indicator_of_notMem hh, add_zero]
  by_cases he : rate B < intensity T x
  · rw [Set.indicator_of_mem (show x ∈ active B N from Set.mem_iUnion₂.mpr ⟨T,hN,he⟩)]
    exact le_add_of_nonneg_of_le hr.le ((div_le_iff₀ h₀).mpr (pairs_bound hx hx' hT hh))
  exact le_add_of_le_of_nonneg (not_lt.mp he) (Set.indicator_nonneg (fun _ _ => by norm_num) _)

private lemma mean_upper (ha : 1 < a) (hab : a < b) (hb : b ≤ B)
    (hT : 4^1500 ≤ T) (hN : N < T) :
    (∫ x in Set.Icc a b, intensity T x) ≤ (b-a)*rate B +
      volume.real (active B N ∩ Set.Icc a b)*3000 + 2*(B+2)*(Real.log T / T) := by
  have h₁ : IntegrableOn (fun _ => rate B) (Set.Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  have h₂ : IntegrableOn ((active B N).indicator (fun _ => (3000:ℝ))) (Set.Icc a b) :=
    (integrable_const (μ := volume.restrict (Set.Icc a b)) _).indicator (measurable_active B N)
  have hm := (compact_arcs B T).measurableSet
  have h₃ : IntegrableOn ((arcs B T).indicator (fun _ => Real.log T)) (Set.Icc a b) :=
    (integrable_const (μ := volume.restrict (Set.Icc a b)) _).indicator hm
  have h₄ : IntegrableOn (intensity T) (Set.Icc a b) :=
    ((pairs_int T).mul_const _).div_const _
  refine (setIntegral_mono_on h₄ ((h₁.add h₂).add h₃) measurableSet_Icc
    (fun x hx => intensity_upper hT hN (ha.trans_le hx.1) (hx.2.trans hb))).trans ?_
  erw [integral_add (h₁.add h₂) h₃, integral_add h₁ h₂, setIntegral_const,
    Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab.le), setIntegral_indicator hm,
    setIntegral_indicator (measurable_active B N), setIntegral_const, setIntegral_const,
    Set.inter_comm _ (active B N)]
  simp only [smul_eq_mul]
  have h := (measureReal_mono (Set.inter_subset_right (s := Set.Icc a b))
    (compact_arcs B T).measure_lt_top.ne).trans (arcs_small B (by omega : 0 < T))
  have hl := Real.log_nonneg (show 1 ≤ (T:ℝ) by exact_mod_cast (show 1 ≤ T by omega))
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right h hl).trans ?_)
  exact le_of_eq (by ring)

lemma active_lower (ha : 1 < a) (hab : a < b) (hb : b ≤ B) (N : ℕ) :
    rate B * (b-a) ≤ volume.real (active B N ∩ Set.Icc a b) * 3000 := by
  have h : Tendsto (fun T : ℕ => Real.log T / T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht := (h.const_mul (2*((B:ℝ)+2))).const_add (volume.real (active B N ∩ Set.Icc a b)*3000)
  rw [mul_zero, add_zero] at ht
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [mean_lower ha hab hb, eventually_ge_atTop (4^1500), eventually_gt_atTop N]
    with T hl hT hN
  linarith only [hl, mean_upper ha hab hb hT hN]

end Erdos972
