import Mathlib

/-! # Detecting unrestricted tangent failure by flagged finite windows

The unrestricted predicate need not be measurable. A nonmodel has a finite witness
which eventually stays in the good roster. When the gate is open, the normalized
residual is feasible and the screen must be flagged. Failure therefore forces
uniformly positive flag probability along a subsequence. We also choose deterministic
vanishing clipping thresholds for exceptional rosters of samplewise sublinear size.
-/

open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace E101DefectGate1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The global `F` need not be measurable; only outer measures of `E n` are used. -/
theorem ae_no_failure {F : Ω → Prop} {E : ℕ → Set Ω}
    (hE : Tendsto (fun n => P (E n)) atTop (𝓝 0))
    (hF : ∀ᵐ x ∂P, F x → ∀ᶠ n in atTop, x ∈ E n) : ∀ᵐ x ∂P, ¬ F x := by
  let T (k : ℕ) := {x | ∀ n ≥ k, x ∈ E n}
  have hz (k) : P (T k) = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hE
    filter_upwards [eventually_ge_atTop k] with n hn
    exact measure_mono fun x (hx : x ∈ T k) => hx n hn
  have hT (k) : ∀ᵐ x ∂P, x ∉ T k := by rw [ae_iff]; simpa using hz k
  filter_upwards [hF,ae_all_iff.mpr hT] with x hx hTx
  intro hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx hf)
  exact hTx N hN

/-- Positive failure forces nonvanishing probability of the finite observable, even
if screenability is guaranteed only on a high-probability gate. -/
theorem not_tendsto_flag_zero [IsFiniteMeasure P]
    {F : Ω → Prop} (hF : ¬ ∀ᵐ x ∂P, ¬ F x) {gate flag : ℕ → Set Ω}
    (hgate : Tendsto (fun n => P (gate n)ᶜ) atTop (𝓝 0))
    (hflag : ∀ᵐ x ∂P, F x → ∀ᶠ n in atTop, x ∈ gate n → x ∈ flag n) :
    ¬ Tendsto (fun n => P (flag n)) atTop (𝓝 0) := by
  intro h
  apply hF
  apply ae_no_failure (E := fun n => (gate n)ᶜ ∪ flag n)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => P (gate n)ᶜ + P (flag n)) atTop (𝓝 0) by
        simpa only [add_zero] using hgate.add h) (fun _ => zero_le) fun n => measure_union_le ..
  · filter_upwards [hflag] with x hx hfx; filter_upwards [hx hfx] with n hn
    exact (em (x ∈ gate n)).elim (fun H => Or.inr (hn H)) (fun H => Or.inl H)

/-- The lower bound consumed by the clopen success-flag test on any limit screen. -/
theorem exists_positive_flag [IsFiniteMeasure P] {F : Ω → Prop}
    (hF : ¬ ∀ᵐ x ∂P, ¬ F x) {gate flag : ℕ → Set Ω}
    (hgate : Tendsto (fun n => P (gate n)ᶜ) atTop (𝓝 0))
    (hflag : ∀ᵐ x ∂P, F x → ∀ᶠ n in atTop, x ∈ gate n → x ∈ flag n) :
    ∃ (η : ℝ) (_ : 0 < η) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, η ≤ P.real (flag (φ n)) := by
  have h := not_tendsto_flag_zero hF hgate hflag
  have hr : ¬ Tendsto (fun n => P.real (flag n)) atTop (𝓝 0) := fun h' =>
    h ((ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp h')
  rw [Metric.tendsto_nhds] at hr
  push Not at hr
  obtain ⟨η,hη,hη'⟩ := hr
  have hfreq : ∃ᶠ n in atTop, η ≤ P.real (flag n) := by
    apply hη'.mono; intro n hn
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg] using hn
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨η,hη,φ,hφ,hφ'⟩

/-- Deterministic stages and thresholds. Fast enough for Borel–Cantelli, so the new
uniform clipping gate eventually passes a.e.; no asserted deterministic pointwise
speed for the original full sequence. -/
theorem exists_cutoff_subseq [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (f n)) (h : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, P {x | (1/2 : ℝ)^n < f (φ n) x} ≤ (2⁻¹ : ℝ≥0∞)^n) ∧
      (∀ᵐ x ∂P, ∀ᶠ n in atTop, f (φ n) x ≤ (1/2 : ℝ)^n) := by
  have ht : TendstoInMeasure P f atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) h
  let φ := ExistsSeqTendstoAe.seqTendstoAeSeq ht
  have hφ := ExistsSeqTendstoAe.seqTendstoAeSeq_strictMono ht
  have hbound n := ExistsSeqTendstoAe.seqTendstoAeSeq_spec ht n (φ n) le_rfl
  have hh (n : ℕ) : P {x | (1/2 : ℝ)^n < f (φ n) x} ≤ (2⁻¹ : ℝ≥0∞)^n := by
    refine (measure_mono ?_).trans (hbound n)
    intro x hx
    change (2⁻¹ : ℝ≥0∞)^n ≤ edist (f (φ n) x) (0:ℝ)
    rw [edist_dist,Real.dist_eq,sub_zero,show (2⁻¹ : ℝ≥0∞)^n = ENNReal.ofReal ((1/2:ℝ)^n) by
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]; congr 1; rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num]
    exact ENNReal.ofReal_le_ofReal (le_trans hx.le (le_abs_self _))
  refine ⟨φ,hφ,hh,?_⟩
  have hfin : (∑' n : ℕ, P {x | (1/2 : ℝ)^n < f (φ n) x}) ≠ ∞ := ne_top_of_le_ne_top
    (show (∑' n : ℕ, (2⁻¹ : ℝ≥0∞)^n) ≠ ∞ by rw [ENNReal.tsum_geometric]; norm_num)
    (ENNReal.tsum_le_tsum hh)
  simpa only [mem_ofPred_eq,not_lt] using ae_eventually_notMem hfin

/-- A sample-dependent eventual roster-size constant is enough: the successful compact mark
bound need only work for ONE fixed countable gate index on a positive outer-probability
subsequence. `hfit` only needs to apply on a finite witness, at stages that pass the gate. -/
theorem exists_positive_flag_of_rosters [IsFiniteMeasure P]
    {I : Type*} {F : Ω → Prop} (hF : ¬ ∀ᵐ x ∂P, ¬F x)
    {line : Ω → Set I} {keep : ℕ → Ω → Finset I} {gate flag : ℕ → ℕ → Set Ω}
    (hcover : ∀ᵐ x ∂P, ∃ k, ∀ᶠ n in atTop, x ∈ gate k n)
    (hkeep : ∀ᵐ x ∂P, ∀ i ∈ line x, ∀ᶠ n in atTop, i ∈ keep n x)
    (hfit : ∀ᵐ x ∂P, F x → ∃ V : Finset I, ↑V ⊆ line x ∧
      ∀ k n, V ⊆ keep n x → x ∈ gate k n → x ∈ flag k n) :
    ∃ (k : ℕ) (η : ℝ) (_ : 0 < η) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, η ≤ P.real (flag k (φ n)) := by
  by_contra! hh
  have hshrink (k : ℕ) : Tendsto (fun n => P (flag k n)) atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
    apply Metric.tendsto_nhds.mpr
    intro η hη
    by_contra! h
    have hf : ∃ᶠ n in atTop, η ≤ P.real (flag k n) := by
      apply h.mono; intro n hn
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg,Measure.real] using hn
    obtain ⟨φ,hφ,hn⟩ := extraction_of_frequently_atTop hf
    obtain ⟨n,hlt⟩ := hh k η hη φ hφ
    exact hlt.not_ge (hn n)
  have hk k := ae_no_failure (F := fun x => ∀ᶠ n in atTop, x ∈ flag k n) (hshrink k)
    (ae_of_all _ fun _ h => h)
  apply hF
  filter_upwards [ae_all_iff.mpr hk,hcover,hkeep,hfit] with x hlim hc hw hfe
  intro hx
  obtain ⟨k,hk⟩ := hc
  obtain ⟨V,hV,hVk⟩ := hfe hx
  have hv := V.eventually_all.mpr (fun i hi => hw i (hV hi))
  apply hlim k
  filter_upwards [hk,hv] with n hgate hVn
  exact hVk k n hVn hgate

/-- Put an almost-surely sublinear exceptional set into one deterministic vanishing
card bound at EVERY stage, by using the source gate. Off that gate both the array and
the bad roster can be empty, so the local exact row test remains true. -/
theorem cut_bad_rosters [IsFiniteMeasure P] {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable I] (B : ℕ → Ω → Finset I) (hB : ∀ n, Measurable (B n))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hsmall : ∀ᵐ x ∂P, Tendsto (fun n => ((B n x).card:ℝ)/R n) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → Set Ω) (B' : ℕ → Ω → Finset I), StrictMono φ ∧
    (∀ n, MeasurableSet (G n)) ∧ (∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∈ G n) ∧
    (∀ n, Measurable (B' n)) ∧ (∀ n x, x ∈ G n → B' n x = B (φ n) x) ∧
    (∀ n x, ((B' n x).card:ℝ) ≤ (1/2 : ℝ)^n * R (φ n)) := by
  classical
  let f n x := ((B n x).card:ℝ)/R n
  have hm (n : ℕ) : Measurable (f n) :=
    ((measurable_of_countable (fun s : Finset I => (s.card:ℝ))).comp (hB n)).div_const _
  obtain ⟨φ,hφ,-,hgood⟩ := exists_cutoff_subseq hm hsmall
  let G n := {x | f (φ n) x ≤ (1/2 : ℝ)^n}
  have hmG n : MeasurableSet (G n) := measurableSet_le (hm _) measurable_const
  let B' n := (G n).piecewise (B (φ n)) fun _ => ∅
  refine ⟨φ,G,B',hφ,hmG,hgood,fun n => Measurable.piecewise (hmG n) (hB _) measurable_const,?_,?_⟩
  · exact fun n _ hx => Set.piecewise_eq_of_mem (s := G n) _ _ hx
  · intro n x; by_cases hx : x ∈ G n
    · rw [show B' n x = B (φ n) x from Set.piecewise_eq_of_mem (G n) _ _ hx]
      exact (div_le_iff₀ (hR _)).mp hx
    · rw [show B' n x = ∅ from Set.piecewise_eq_of_notMem (G n) _ _ hx,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) (hR _).le

end E101DefectGate1
