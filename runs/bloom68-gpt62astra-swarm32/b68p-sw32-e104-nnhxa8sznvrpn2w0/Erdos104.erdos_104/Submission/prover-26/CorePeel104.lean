import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Tactic

/-!
# Positive-frequency core of a stationary track system

A finite measure on track positions is used for counting time (length Palm).
An entire track may be removed at once. The sub-σ-algebra `m` specifies the
allowable invariant removals. `exists_core` only needs a monotone mark
retention rule and a bound on the finite number of sibling positions that a
removal can cost. `exists_core3` instantiates this for a measure-preserving
three-cycle rotating the marked triples. No ergodicity is assumed.
-/

open MeasureTheory Set Filter MeasurableSpace
open scoped MeasureTheory Topology

namespace Erdos104.CorePeel

variable {α : Type*} [m₀ : MeasurableSpace α]

/-- Conditional mark frequency on the track-invariant σ-algebra. -/
noncomputable def frequency (μ : Measure α) (m : MeasurableSpace α) (S : Set α) : α → ℝ :=
  μ[S.indicator (1 : α → ℝ) | m]

lemma frequency_measurable {μ : Measure α} {m : MeasurableSpace α} {S : Set α} :
    Measurable[m] (@frequency α m₀ μ m S) := stronglyMeasurable_condExp.measurable

lemma integral_frequency {μ : Measure α} [IsFiniteMeasure μ] {m : MeasurableSpace α}
    (hm : m ≤ m₀) {S D : Set α} (hS : MeasurableSet[m₀] S) (hD : MeasurableSet[m] D) :
    ∫ x in D, @frequency α m₀ μ m S x ∂μ = μ.real (D ∩ S) := by
  let _ : MeasurableSpace α := m₀
  rw [frequency, setIntegral_condExp (μ := μ) (f := S.indicator (1 : α → ℝ)) hm ((integrable_const (1:ℝ)).indicator hS) hD,
    setIntegral_indicator hS]
  simp

lemma tendsto_measureReal_inter {μ : Measure α} [IsFiniteMeasure μ]
    {H : ℕ → Set α} (hH : ∀ n, MeasurableSet (H n)) (hA : Antitone H) :
    Tendsto (fun n => μ.real (H n)) atTop (𝓝 (μ.real (⋂ n, H n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hH n).nullMeasurableSet) hA
      ⟨0, measure_ne_top μ _⟩)

/-- `M H` is the set of marks whose *entire* star survives the retention of
`H` tracks. `hloss` compares lost marks to marked time on the removed tracks.
If marked time exceeds `C * κ * μ.real univ` then the final core has positive
marked time; on the core the final conditional mark frequency is at least κ. -/
theorem exists_core (μ : Measure α) [IsFiniteMeasure μ] (m : MeasurableSpace α)
    (hm : m ≤ m₀) (M : Set α → Set α) (hmono : Monotone M)
    (hmeas : ∀ H, MeasurableSet[m] H → MeasurableSet[m₀] (M H))
    (hinter : ∀ H : ℕ → Set α, M (⋂ n, H n) = ⋂ n, M (H n))
    (C κ : ℝ) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hloss : ∀ {J H : Set α}, MeasurableSet[m] J → MeasurableSet[m] H → J ⊆ H →
      μ.real (M H \ M J) ≤ C * μ.real ((H \ J) ∩ M H)) :
    ∃ H : Set α, MeasurableSet[m] H ∧
      μ.real (M univ) - C * κ * μ.real univ ≤ μ.real (M H) ∧
      (∀ᵐ x ∂μ, x ∈ H → κ ≤ @frequency α m₀ μ m (M H) x) := by
  let _ : MeasurableSpace α := m₀
  classical
  let K : ℕ → Set α := Nat.rec univ fun _ H => H ∩ {x | κ ≤ @frequency α m₀ μ m (M H) x}
  have h0 : K 0 = univ := rfl
  have hstep (n : ℕ) : K (n+1) = K n ∩ {x | κ ≤ @frequency α m₀ μ m (M (K n)) x} := rfl
  have hsel (n : ℕ) : MeasurableSet[m] (K n) := by
    induction n with
    | zero => exact MeasurableSet.univ
    | succ n hn => exact hn.inter (measurableSet_le measurable_const frequency_measurable)
  have hsel' (n : ℕ) : MeasurableSet (K n) := hm _ (hsel n)
  have hmark (n : ℕ) := hmeas (K n) (hsel n)
  have hdec : Antitone K := antitone_nat_of_succ_le fun n => inter_subset_left
  have hdec' : Antitone (fun n => M (K n)) := hmono.comp_antitone hdec
  have hrem (n : ℕ) : μ.real (M (K n))-μ.real (M (K (n+1))) ≤
      C * κ * (μ.real (K n)-μ.real (K (n+1))) := by
    have hsub := hdec (Nat.le_succ n)
    let D := K n \ K (n+1)
    have hD : MeasurableSet[m] D := (hsel n).diff (hsel (n+1))
    have hb : μ.real (D ∩ M (K n)) ≤ μ.real D * κ := by
      rw [← integral_frequency hm (hmark n) hD, ← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_mono_on integrable_condExp.integrableOn (integrable_const κ).integrableOn
        (hm _ hD)
      intro x hx
      apply le_of_not_ge
      exact fun hh => hx.2 ⟨hx.1, hh⟩
    rw [← measureReal_sdiff (hmono hsub) (hmark (n+1)), ← measureReal_sdiff hsub (hsel' (n+1))]
    refine (hloss (J := K (n+1)) (H := K n) (hsel (n+1)) (hsel n) hsub).trans ?_
    change C * μ.real (D ∩ M (K n)) ≤ C * κ * μ.real D
    rw [mul_assoc, mul_comm κ]
    exact mul_le_mul_of_nonneg_left hb hC
  have htotal (n : ℕ) : μ.real (M univ) - μ.real (M (K n)) ≤
      C * κ * (μ.real (univ : Set α) - μ.real (K n)) := by
    induction n with
    | zero => simp [h0]
    | succ n hn => linarith [hrem n]
  let H := ⋂ n, K n
  have hH : MeasurableSet[m] H := MeasurableSet.iInter hsel
  have hHM : M H = ⋂ n, M (K n) := hinter K
  refine ⟨H, hH, ?_, ?_⟩
  · rw [hHM]
    apply ge_of_tendsto' (tendsto_measureReal_inter (μ := μ) hmark hdec')
    intro n
    have hh := htotal n
    have := mul_nonneg (mul_nonneg hC hκ) (measureReal_nonneg (μ := μ) (s := K n))
    linarith
  · have htest (B : Set α) (hB : MeasurableSet[m] B) (hBH : B ⊆ H) :
        μ.real B * κ ≤ μ.real (B ∩ M H) := by
      have heq : B ∩ M H = ⋂ n, (B ∩ M (K n)) := by rw [hHM, inter_iInter]
      rw [heq]
      apply ge_of_tendsto' (tendsto_measureReal_inter (μ := μ) (fun n => (hm _ hB).inter (hmark n))
        (fun i j hij => inter_subset_inter_right B (hdec' hij)))
      intro n
      rw [← integral_frequency hm (hmark n) hB, ← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_mono_on (integrable_const κ).integrableOn integrable_condExp.integrableOn
        (hm _ hB)
      intro x hx
      exact ((iInter_subset K (n+1)) (hBH hx)).2
    have hq (r : ℚ) (hr : (r : ℝ) < κ) :
        ∀ᵐ x ∂μ, x ∈ H → (r:ℝ) < @frequency α m₀ μ m (M H) x := by
      let B := H ∩ {x | @frequency α m₀ μ m (M H) x ≤ (r : ℝ)}
      have hB : MeasurableSet[m] B := hH.inter (measurableSet_le frequency_measurable measurable_const)
      have hlow := htest B hB inter_subset_left
      have hup : μ.real (B ∩ M H) ≤ μ.real B * (r : ℝ) := by
        rw [← integral_frequency hm (hmeas _ hH) hB, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on integrable_condExp.integrableOn (integrable_const _).integrableOn
          (hm _ hB) fun _ hx => hx.2
      have hzero : μ B = 0 := (measureReal_eq_zero_iff).mp (le_antisymm
        (nonpos_of_mul_nonpos_left (show μ.real B * (κ - (r:ℝ)) ≤ 0 by linarith)
          (sub_pos.mpr hr)) measureReal_nonneg)
      have hnot : ∀ᵐ x ∂μ, x ∉ B := ae_iff.mpr (by simpa using hzero)
      filter_upwards [hnot] with x hx hmem
      exact lt_of_not_ge fun hh => hx ⟨hmem, hh⟩
    have hall : ∀ᵐ x ∂μ, ∀ r : ℚ, (r : ℝ) < κ → x ∈ H → (r:ℝ) < @frequency α m₀ μ m (M H) x :=
      ae_all_iff.mpr fun r => by
        by_cases hr : (r : ℝ) < κ
        · filter_upwards [hq r hr] with x hx _ using hx
        · filter_upwards [] with x using fun h => (hr h).elim
    filter_upwards [hall] with x hx hxH
    by_contra! hh
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hh
    exact (not_lt_of_gt hr1) (hx r hr2 hxH)

/-- Cyclic siblings. `U` is the set of eligible time tokens, closed under
`x → f x → f (f x) → x` there. Requiring all three siblings to survive does
not multiply the *number* of rounds, only the coefficient in the loss bound. -/
def marks3 (U : Set α) (f : α → α) (H : Set α) :=
  {x | x ∈ U ∧ x ∈ H ∧ f x ∈ H ∧ f (f x) ∈ H}

omit m₀ in
lemma marks3_mono (U : Set α) (f : α → α) : Monotone (marks3 U f) :=
  fun _ _ h _ hx => ⟨hx.1, h hx.2.1, h hx.2.2.1, h hx.2.2.2⟩

lemma marks3_measurable {U H : Set α} {f : α → α} (hU : MeasurableSet U)
    (hH : MeasurableSet H) (hf : Measurable f) : MeasurableSet (marks3 U f H) :=
  hU.inter (hH.inter ((hf hH).inter (hf (hf hH))))

omit m₀ in
lemma marks3_iInter (U : Set α) (f : α → α) (H : ℕ → Set α) :
    marks3 U f (⋂ n, H n) = ⋂ n, marks3 U f (H n) := by
  ext x
  constructor
  · intro h
    exact mem_iInter.mpr (fun n => marks3_mono U f (iInter_subset H n) h)
  · intro h
    have h' := mem_iInter.mp h
    exact ⟨(h' 0).1, mem_iInter.mpr (fun n => (h' n).2.1),
      mem_iInter.mpr (fun n => (h' n).2.2.1), mem_iInter.mpr (fun n => (h' n).2.2.2)⟩

omit m₀ in
lemma marks3_next {U H : Set α} {f : α → α} (hstable : ∀ x ∈ U, f x ∈ U)
    (horder : ∀ x ∈ U, f (f (f x)) = x) {x : α} (hx : x ∈ marks3 U f H) :
    f x ∈ marks3 U f H := ⟨hstable x hx.1, hx.2.2.1, hx.2.2.2, by simpa [horder x hx.1] using hx.2.1⟩

lemma marks3_loss {μ : Measure α} [IsFiniteMeasure μ] {U H J : Set α} {f : α → α}
    (hU : MeasurableSet U) (hH : MeasurableSet H) (hJ : MeasurableSet J)
    (hf : MeasurePreserving f μ μ) (hstable : ∀ x ∈ U, f x ∈ U)
    (horder : ∀ x ∈ U, f (f (f x)) = x) :
    μ.real (marks3 U f H \ marks3 U f J) ≤ 3 * μ.real ((H \ J) ∩ marks3 U f H) := by
  classical
  let D := (H \ J) ∩ marks3 U f H
  have hD : MeasurableSet D := (hH.diff hJ).inter (marks3_measurable hU hH hf.measurable)
  suffices h : marks3 U f H \ marks3 U f J ⊆ D ∪ f ⁻¹' D ∪ f ⁻¹' (f ⁻¹' D) by
    have h1 := hf.measureReal_preimage hD.nullMeasurableSet
    have h2 := hf.measureReal_preimage (hf.measurable hD).nullMeasurableSet
    calc
      _ ≤ _ := measureReal_mono h
      _ ≤ μ.real (D ∪ f ⁻¹' D) + μ.real (f ⁻¹' (f ⁻¹' D)) := measureReal_union_le ..
      _ ≤ μ.real D + μ.real (f ⁻¹' D) + μ.real (f ⁻¹' (f ⁻¹' D)) := by
        gcongr; apply measureReal_union_le
      _ = _ := by rw [h2, h1]; ring
  intro x hx
  by_cases h0 : x ∈ J
  · by_cases h1 : f x ∈ J
    · exact Or.inr ⟨⟨hx.1.2.2.2, fun hh => hx.2 ⟨hx.1.1,h0,h1,hh⟩⟩,
                  marks3_next hstable horder (marks3_next hstable horder hx.1)⟩
    · exact Or.inl (Or.inr ⟨⟨hx.1.2.2.1, h1⟩, marks3_next hstable horder hx.1⟩)
  · exact Or.inl (Or.inl ⟨⟨hx.1.2.1, h0⟩, hx.1⟩)

theorem exists_core3 {μ : Measure α} [IsFiniteMeasure μ] {U : Set α} {f : α → α}
    (hU : MeasurableSet U) (hf : MeasurePreserving f μ μ) (hstable : ∀ x ∈ U, f x ∈ U)
    (horder : ∀ x ∈ U, f (f (f x)) = x) (step : α → α) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ H : Set α, MeasurableSet[invariants step] H ∧
      μ.real U - 3 * κ * μ.real univ ≤ μ.real (marks3 U f H) ∧
      (∀ᵐ x ∂μ, x ∈ H → κ ≤ frequency μ (invariants step) (marks3 U f H) x) := by
  have h := exists_core μ (invariants step) (invariants_le step) (marks3 U f)
    (marks3_mono U f) (fun _ h => marks3_measurable hU ((invariants_le step) _ h) hf.measurable)
    (marks3_iInter U f) 3 κ (by norm_num) hκ
    (fun hJ hH _ => marks3_loss hU ((invariants_le step) _ hH) ((invariants_le step) _ hJ)
      hf hstable horder)
  simpa [marks3] using h

end Erdos104.CorePeel
