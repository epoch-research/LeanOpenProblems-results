/-
Copyright (c) 2026 Lua Viana Reis, Oliver Butterley, Pietro Monticone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lua Viana Reis, Oliver Butterley, Pietro Monticone
-/

import Mathlib
/-!
# LeanPool.PointwiseBirkhoff.Main
-/

open scoped MeasureTheory

namespace LeanPool.PointwiseBirkhoff

variable {α : Type*}
variable {f : α → α} {φ : α → ℝ} {n : ℕ} {x : α}

/-- The maximum of `birkhoffSum f φ i` for `i` ranging from `1` to `n + 1`. -/
def birkhoffMax (f : α → α) (φ : α → ℝ) : ℕ →o (α → ℝ) :=
  partialSups (birkhoffSum f φ ∘ .succ)

lemma birkhoffMax_succ : birkhoffMax f φ n.succ x = φ x + 0 ⊔ birkhoffMax f φ n (f x) := by
  have : birkhoffSum f φ ∘ .succ = fun k ↦ φ + birkhoffSum f φ k ∘ f := by
    funext k x; dsimp
    rw [add_comm k 1, birkhoffSum_add f φ 1, birkhoffSum_one];
    rfl
  nth_rw 1 [birkhoffMax, this, partialSups_const_add]
  simp only [Pi.add_apply, add_right_inj]
  change (partialSups (fun k ↦ birkhoffSum f φ k ∘ f) (n + 1)) x = _
  rw [partialSups_add_one']
  simp only [Pi.sup_apply]
  simp_rw [Pi.partialSups_apply, Function.comp_apply, ← Pi.partialSups_apply]; rfl

/-- The one-step difference between consecutive Birkhoff maxima along the orbit. -/
abbrev birkhoffMaxDiff (f : α → α) (φ : α → ℝ) (n : ℕ) (x : α) :=
  birkhoffMax f φ (n + 1) x - birkhoffMax f φ n (f x)

theorem birkhoffMaxDiff_aux :
    birkhoffMaxDiff f φ n x = φ x - (0 ⊓ birkhoffMax f φ n (f x)) := by
  rw [sub_eq_sub_iff_add_eq_add, birkhoffMax_succ, add_assoc, add_right_inj, max_add_min, zero_add]

lemma birkhoffMaxDiff_antitone : Antitone (birkhoffMaxDiff f φ) := by
  intro m n h x
  rw [birkhoffMaxDiff_aux, birkhoffMaxDiff_aux]
  apply sub_le_sub_left
  exact inf_le_inf_left _ ((birkhoffMax f φ).monotone' h _)

@[fun_prop]
lemma birkhoffSum_measurable [MeasurableSpace α]
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    Measurable (birkhoffSum f φ n) := by
  apply Finset.measurable_sum
  measurability

@[fun_prop]
lemma birkhoffMax_measurable [MeasurableSpace α]
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    Measurable (birkhoffMax f φ n) := by
  induction n with
  | zero =>
      unfold birkhoffMax
      measurability
  | succ n hn =>
      have hsucc :
          birkhoffMax f φ n.succ = φ + (0 ⊔ (birkhoffMax f φ n ∘ f)) := by
        funext x
        exact birkhoffMax_succ
      rw [hsucc]
      exact hφ.add (measurable_const.sup (hn.comp hf))

open MeasureTheory Measure MeasurableSpace Filter Topology

variable {α : Type*} [msα : MeasurableSpace α] (μ : Measure α := by volume_tac)
variable {f : α → α} {φ : α → ℝ} {n : ℕ} {x : α}

/-- The supremum of `birkhoffSum f φ (n + 1) x` over `n : ℕ`. -/
noncomputable def birkhoffSup (f : α → α) (φ : α → ℝ) (x : α) : EReal :=
  iSup fun n ↦ ↑(birkhoffSum f φ (n + 1) x)

lemma birkhoffSup_measurable
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    Measurable (birkhoffSup f φ) := Measurable.iSup
  (fun _ ↦ Measurable.coe_real_ereal (birkhoffSum_measurable hf hφ))

/-- The set of points `x` for which `birkhoffSup f φ x = ⊤`. -/
def divergentSet (f : α → α) (φ : α → ℝ) : Set α := (birkhoffSup f φ)⁻¹' {⊤}

lemma divergentSet_invariant : f x ∈ divergentSet f φ ↔ x ∈ divergentSet f φ := by
  constructor
  · intro hx
    simp only [divergentSet, Set.mem_preimage, birkhoffSup, Set.mem_singleton_iff,
      iSup_eq_top] at hx ⊢
    intro M hM
    cases M using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe _⟩
    | top => contradiction
    | coe a =>
        rcases hx ↑(- φ x + a) (EReal.coe_lt_top _) with ⟨N, hN⟩
        norm_cast at *
        rw [neg_add_lt_iff_lt_add, ← birkhoffSum_succ'] at hN
        use N + 1
  · intro hx
    simp only [divergentSet, Set.mem_preimage, birkhoffSup, Set.mem_singleton_iff,
      iSup_eq_top] at hx ⊢
    intro M hM
    cases M using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe _⟩
    | top => contradiction
    | coe a =>
      rcases hx ↑(φ x + a) (EReal.coe_lt_top _) with ⟨N, hN⟩
      norm_cast at *
      conv =>
        congr
        intro i
        rw [← add_lt_add_iff_left (φ x), ← birkhoffSum_succ']
      cases N with
      | zero =>
        rcases hx ↑(birkhoffSum f φ 1 x) (EReal.coe_lt_top _) with ⟨N, hNN⟩
        cases N with
        | zero => exact absurd hNN (lt_irrefl _)
        | succ N =>
          use N
          norm_cast at hNN
          exact lt_trans hN hNN
      | succ N =>
        use N

lemma divergentSet_measurable
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    MeasurableSet (divergentSet f φ) :=
      measurableSet_preimage (birkhoffSup_measurable hf hφ) (measurableSet_singleton _)

lemma divergentSet_mem_invalg
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    MeasurableSet[invariants f] (divergentSet f φ) :=
  /- should be `Set.ext divergentSet_invariant` but it is VERY slow -/
  ⟨divergentSet_measurable hf hφ, funext (fun _ ↦ propext divergentSet_invariant)⟩

lemma birkhoffMax_tendsto_top_mem_divergentSet (hx : x ∈ divergentSet f φ) :
    Tendsto (birkhoffMax f φ · x) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  simp only [divergentSet, Set.mem_preimage, birkhoffSup, Set.mem_singleton_iff, iSup_eq_top] at hx
  rcases hx b (EReal.coe_lt_top _) with ⟨N, hN⟩
  norm_cast at hN
  use N
  exact fun n hn ↦
    le_trans (le_of_lt hN) (le_partialSups_of_le (birkhoffSum f φ ∘ .succ) hn x)

lemma birkhoffMaxDiff_tendsto_of_mem_divergentSet (hx : x ∈ divergentSet f φ) :
    Tendsto (birkhoffMaxDiff f φ · x) atTop (𝓝 (φ x)) := by
  have hx' : f x ∈ divergentSet f φ := divergentSet_invariant.mpr hx
  simp_rw [birkhoffMaxDiff_aux]
  nth_rw 2 [← sub_zero (φ x)]
  apply Tendsto.sub tendsto_const_nhds
  rcases tendsto_atTop_atTop.mp (birkhoffMax_tendsto_top_mem_divergentSet hx') 0 with
    ⟨N, hN⟩
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun i hi ↦ inf_of_le_left (hN i hi)

/-- The filter on real numbers approaching the non-positive half-line from above. -/
abbrev nonneg : Filter ℝ := ⨅ ε > 0, 𝓟 (Set.Iio ε)

lemma birkhoffAverage_tendsto_nonpos_of_not_mem_divergentSet
    (hx : x ∉ divergentSet f φ) :
    Tendsto (birkhoffAverage ℝ f φ · x) atTop nonneg := by
  /- it suffices to show there are upper bounds ≤ ε for all ε > 0 -/
  simp only [tendsto_iInf, gt_iff_lt, tendsto_principal, Set.mem_Iio, eventually_atTop]
  intro ε hε
  /- from `hx` hypothesis, the birkhoff sums are bounded above -/
  simp only [divergentSet, Set.mem_preimage, birkhoffSup, Set.mem_singleton_iff, iSup_eq_top,
    not_forall, not_exists, not_lt, exists_prop] at hx
  rcases hx with ⟨M', M_lt_top, M_is_bound⟩
  /- the upper bound is, in fact, a real number -/
  cases M' using EReal.rec with
  | bot =>
      exact False.elim ((not_le_of_gt (EReal.bot_lt_coe _)) (M_is_bound 0))
  | top => contradiction
  | coe M =>
      norm_cast at M_is_bound
      /- use archimedian property of reals -/
      rcases Archimedean.arch M hε with ⟨N, hN⟩
      have upperBound (n : ℕ) (hn : N ≤ n) : birkhoffAverage ℝ f φ (n + 1) x < ε := by
        have : M < (n + 1) • ε := hN.trans_lt <| smul_lt_smul_of_pos_right (Nat.lt_succ_of_le hn) hε
        rw [nsmul_eq_mul] at this
        exact (inv_smul_lt_iff_of_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ n))).mpr
          ((M_is_bound n).trans_lt this)
      /- conclusion -/
      use N + 1
      intro n hn
      specialize upperBound n.pred (Nat.le_pred_of_lt hn)
      rwa [← Nat.succ_pred_eq_of_pos (Nat.zero_lt_of_lt hn)]

/- From now on, assume f is measure-preserving and φ is integrable. -/
variable {f : α → α} (hf : MeasurePreserving f μ μ)
         {φ : α → ℝ} (hφ : Integrable φ μ) (hφ' : Measurable φ) /- seems necessary? -/

lemma iterates_integrable {i : ℕ} (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    Integrable (φ ∘ f^[i]) μ := by
  apply (integrable_map_measure _ _).mp
  · rwa [(hf.iterate i).map_eq]
  · rw [(hf.iterate i).map_eq]
    exact hφ.aestronglyMeasurable
  exact (hf.iterate i).measurable.aemeasurable

lemma birkhoffSum_integrable (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    Integrable (birkhoffSum f φ n) μ :=
  integrable_finsetSum _ fun _ _ ↦ iterates_integrable μ hf hφ

lemma birkhoffMax_integrable (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    Integrable (birkhoffMax f φ n) μ := by
  unfold birkhoffMax
  induction n with
  | zero => simpa
  | succ n hn => simpa using Integrable.sup hn (birkhoffSum_integrable μ hf hφ)

lemma birkhoffMaxDiff_integrable (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    Integrable (birkhoffMaxDiff f φ n) μ := by
  apply Integrable.sub (birkhoffMax_integrable μ hf hφ)
  apply (integrable_map_measure _ hf.measurable.aemeasurable).mp <;> rw [hf.map_eq]
  · exact birkhoffMax_integrable μ hf hφ
  · exact (birkhoffMax_integrable μ hf hφ).aestronglyMeasurable

lemma int_birkhoffMaxDiff_in_divergentSet_tendsto (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    Tendsto (fun n ↦ ∫ x in divergentSet f φ, birkhoffMaxDiff f φ n x ∂μ) atTop
            (𝓝 <| ∫ x in divergentSet f φ, φ x ∂ μ) := by
  apply MeasureTheory.tendsto_integral_of_dominated_convergence
    (abs φ ⊔ abs (birkhoffMaxDiff f φ 0))
  · exact fun _ ↦ (birkhoffMaxDiff_integrable μ hf hφ).aestronglyMeasurable.restrict
  · apply Integrable.sup <;> apply Integrable.abs
    · exact hφ.restrict
    · exact (birkhoffMaxDiff_integrable μ hf hφ).restrict
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (by simp [birkhoffMaxDiff_aux])
      (birkhoffMaxDiff_antitone (Nat.zero_le n) _)
  · exact (ae_restrict_iff' (divergentSet_measurable hf.measurable hφ')).mpr
      (ae_of_all _ fun _ hx ↦ birkhoffMaxDiff_tendsto_of_mem_divergentSet hx)

lemma int_birkhoffMaxDiff_in_divergentSet_nonneg (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    0 ≤ ∫ x in divergentSet f φ, birkhoffMaxDiff f φ n x ∂μ := by
  unfold birkhoffMaxDiff
  have : (μ.restrict (divergentSet f φ)).map f = μ.restrict (divergentSet f φ) := by
    nth_rw 1 [
        ← (divergentSet_mem_invalg hf.measurable hφ').2,
        ← μ.restrict_map hf.measurable (divergentSet_measurable hf.measurable hφ'),
        hf.map_eq
      ]
  have mi {n : ℕ} := birkhoffMax_integrable μ hf hφ (n := n)
  have mm {n : ℕ} := birkhoffMax_measurable hf.measurable hφ' (n := n)
  rw [integral_sub, sub_nonneg]
  · rw [← integral_map (hf.aemeasurable.restrict) mm.aestronglyMeasurable, this]
    exact integral_mono mi.restrict mi.restrict ((birkhoffMax f φ).monotone (Nat.le_succ _))
  · exact mi.restrict
  · apply (integrable_map_measure mm.aestronglyMeasurable hf.aemeasurable.restrict).mp
    rw [this]
    exact mi.restrict

lemma int_in_divergentSet_nonneg (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    0 ≤ ∫ x in divergentSet f φ, φ x ∂μ :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds
    (int_birkhoffMaxDiff_in_divergentSet_tendsto μ hf hφ hφ')
    (fun _ ↦ int_birkhoffMaxDiff_in_divergentSet_nonneg μ hf hφ hφ')

/- these seem to be missing? -/
lemma nullMeasurableSpace_le {μ : Measure α} :
    msα ≤ NullMeasurableSpace.instMeasurableSpace (α := α) (μ := μ) :=
  fun s hs ↦ ⟨s, hs, ae_eq_refl s⟩

variable [hμ : IsProbabilityMeasure μ]

lemma divergentSet_zero_meas_of_condexp_neg
    (h : ∀ᵐ x ∂μ, (μ[φ | invariants f]) x < 0) (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    μ (divergentSet f φ) = 0 := by
  have pos : ∀ᵐ x ∂μ.restrict (divergentSet f φ), 0 < -(μ[φ | invariants f]) x := by
    exact ae_restrict_of_ae (h.mono fun _ hx ↦ neg_pos.mpr hx)
  have ds_meas := divergentSet_mem_invalg hf.measurable hφ'
  by_contra hm; simp_rw [← pos_iff_ne_zero] at hm
  have : ∫ x in divergentSet f φ, φ x ∂μ < 0 := by
    rw [← setIntegral_condExp (invariants_le f) hφ ds_meas,
        ← Left.neg_pos_iff, ← integral_neg]
    apply (integral_pos_iff_support_of_nonneg_ae (ae_le_of_ae_lt pos)
      integrable_condExp.restrict.neg).mpr
    unfold Function.support
    rw [(ae_iff_measure_eq _).mp]
    · rwa [Measure.restrict_apply_univ _]
    · conv in _ ≠ _ => rw [ne_comm]
      exact Eventually.ne_of_lt pos
    · apply measurableSet_support _
      apply (stronglyMeasurable_condExp).measurable.neg.le _
      exact (le_trans (invariants_le f) nullMeasurableSpace_le)
  exact (not_le_of_gt this) (int_in_divergentSet_nonneg μ hf hφ hφ')

lemma limsup_birkhoffAverage_nonpos_of_condexp_neg (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ)
    (h : ∀ᵐ x ∂μ, (μ[φ | invariants f]) x < 0) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f φ · x) atTop nonneg := by
  apply Eventually.mono _ fun _ ↦ birkhoffAverage_tendsto_nonpos_of_not_mem_divergentSet
  apply ae_iff.mpr
  simp only [not_not, Set.ofPred_mem_eq]
  exact divergentSet_zero_meas_of_condexp_neg μ h hf hφ hφ'

/-- Conditional expectation of an observable onto the invariant measurable space of `f`. -/
noncomputable def invCondexp
    (μ : Measure α := by volume_tac) (f : α → α) (φ : α → ℝ) : α → ℝ :=
  μ[φ | invariants f]

theorem birkhoffErgodicTheorem_aux {ε : ℝ} (hε : 0 < ε) (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    ∀ᵐ x ∂μ, Tendsto
      (birkhoffAverage ℝ f φ · x - (invCondexp μ f φ x + ε)) atTop nonneg := by
  let ψ := φ - (invCondexp μ f φ + fun _ ↦ ε)
  have ψ_integrable : Integrable ψ μ := hφ.sub (integrable_condExp.add (integrable_const _))
  have ψ_measurable : Measurable ψ := by
    suffices Measurable (invCondexp μ f φ) by measurability
    exact stronglyMeasurable_condExp.measurable.le (invariants_le f)
  have condexpψ_const : invCondexp μ f ψ =ᵐ[μ] - fun _ ↦ ε := calc
    μ[ψ | invariants f]
    _ =ᵐ[μ] _ - _ := condExp_sub hφ (integrable_condExp.add (integrable_const _)) _
    _ =ᵐ[μ] _ - (_ + _) := (condExp_add integrable_condExp (integrable_const _) _).neg.add_left
    _ =ᵐ[μ] _ - (_ + _) := (condExp_condExp_of_le (le_of_eq rfl)
                            (invariants_le f)).add_right.neg.add_left
    _ = - μ[fun _ ↦ ε | invariants f] := by simp
    _ = - fun _ ↦ ε := by rw [condExp_const (invariants_le f)]
  have limsup_nonpos : ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f ψ · x) atTop nonneg := by
    suffices ∀ᵐ x ∂μ, invCondexp μ f ψ x < 0 from
      limsup_birkhoffAverage_nonpos_of_condexp_neg μ hf ψ_integrable ψ_measurable this
    exact condexpψ_const.mono fun x hx ↦ by simp [hx, hε]
  refine limsup_nonpos.mono fun x hx => ?_
  suffices ∀ (n : ℕ), 0 < n →
      birkhoffAverage ℝ f ψ n x =
        birkhoffAverage ℝ f φ n x - (invCondexp μ f φ x + ε) by
    simp only [tendsto_iInf, gt_iff_lt, tendsto_principal, Set.mem_Iio,
      eventually_atTop] at hx ⊢
    intro r hr
    rcases hx r hr with ⟨n, hn⟩
    use n + 1
    intro k hk
    rw [← this k (Nat.zero_lt_of_lt hk)]
    exact hn k (Nat.le_of_succ_le hk)
  have condexpφ_invariant : invCondexp μ f φ ∘ f = invCondexp μ f φ :=
    MeasurableSpace.comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable
  intro n hn
  simp [ψ, birkhoffAverage_sub, birkhoffAverage_add, birkhoffAverage_of_comp_eq ℝ
    (show _ = fun _ ↦ ε from rfl) (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn)),
    birkhoffAverage_of_comp_eq ℝ condexpφ_invariant
      (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))]

/-- This is the main result but assuming `Measurable φ`. -/
theorem birkhoffErgodicTheorem (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ)
    (hφ' : Measurable φ) :
    ∀ᵐ x ∂μ,
      Tendsto (birkhoffAverage ℝ f φ · x) atTop (𝓝 (invCondexp μ f φ x)) := by
  have : ∀ᵐ x ∂μ, ∀ (k : {k : ℕ // k > 0}),
      ∀ᶠ n in atTop,
        |birkhoffAverage ℝ f φ n x - (invCondexp μ f φ x)| < (k : ℝ)⁻¹ := by
    apply ae_all_iff.mpr
    rintro ⟨k, hk⟩
    let δ := (k : ℝ)⁻¹/2
    have hδ : δ > 0 := by simpa [δ]
    have p₁ := birkhoffErgodicTheorem_aux μ hδ hf hφ hφ'
    have p₂ := birkhoffErgodicTheorem_aux μ hδ hf hφ.neg hφ'.neg
    have : invCondexp μ f (-φ) =ᵐ[μ] -invCondexp μ f φ := condExp_neg _ _
    refine ((p₁.and p₂).and this).mono fun x ⟨⟨hx₁, hx₂⟩, hx₃⟩ => ?_
    simp only [tendsto_iInf, gt_iff_lt, tendsto_principal, Set.mem_Iio,
      eventually_atTop] at hx₁ hx₂ ⊢
    rcases hx₁ δ hδ with ⟨n₁, hn₁⟩
    rcases hx₂ δ hδ with ⟨n₂, hn₂⟩
    simp_rw [δ] at hn₁ hn₂ ⊢
    use (max n₁ n₂)
    intro m hm
    apply abs_lt.mpr
    constructor
    · specialize hn₂ m (le_of_max_le_right hm)
      rw [hx₃, birkhoffAverage_neg] at hn₂
      norm_num at hn₂
      linarith
    · specialize hn₁ m (le_of_max_le_left hm)
      linarith
  refine this.mono fun x hx => Metric.tendsto_atTop.mpr fun ε hε => ?_
  rcases Archimedean.arch 1 hε with ⟨k, hk⟩
  have hk' : 1 < (k + 1) • ε := hk.trans_lt <| smul_lt_smul_of_pos_right (lt_add_one k) hε
  simp only [eventually_atTop, Subtype.forall, gt_iff_lt] at hx
  rcases hx k.succ (Nat.zero_lt_succ k) with ⟨N, hN⟩
  use N
  intro n hn
  apply (hN n hn).trans
  rw [inv_lt_iff_one_lt_mul₀ (Nat.cast_pos.mpr k.succ_pos)]
  norm_num at hk' ⊢
  linarith

/-- Here we drop the assumption that the observable is `Measurable`. -/
theorem birkhoffErgodicTheorem' {Φ : α → ℝ} (hf : MeasurePreserving f μ μ)
    (hΦ : Integrable Φ μ) :
    ∀ᵐ x ∂μ,
      Tendsto (birkhoffAverage ℝ f Φ · x) atTop (𝓝 (invCondexp μ f Φ x)) := by
  -- Take `φ` as the measurable approximation to the ae measurable `Φ`.
  let φ := hΦ.left.mk
  have hφ' : Measurable φ := hΦ.left.measurable_mk
  have hΦ' : Φ =ᵐ[μ] φ := hΦ.left.ae_eq_mk
  have hφ : Integrable φ μ := (integrable_congr hΦ.left.ae_eq_mk).mp hΦ
  -- Obtain a full measure set such that the three relevant results hold.
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ ae μ, Set.EqOn (invCondexp μ f Φ) (invCondexp μ f φ) s :=
    eventuallyEq_iff_exists_mem.mp <| condExp_congr_ae hΦ'
  obtain ⟨t, ht, ht'⟩ := eventually_iff_exists_mem.mp <| birkhoffErgodicTheorem μ hf hφ hφ'
  have := ae_all_iff.mpr <|
    hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hΦ'
  obtain ⟨u, hu, hu'⟩ := eventually_iff_exists_mem.mp this
  -- Apply the three results on the chosen set.
  refine eventually_iff_exists_mem.mpr
    ⟨s ∩ t ∩ u, inter_mem (inter_mem hs ht) hu, fun y hy ↦ ?_⟩
  simp [hs' hy.1.1, ht' y hy.1.2, hu' y hy.2]

end LeanPool.PointwiseBirkhoff

/-! # Square weak maximal inequality for a stationary rank chart

The finite greedy argument below uses one-sided squares in the integer quadrant. Negative
directions follow by applying it to inverse shifts separately. No assumption of independence,
mixing or ergodicity is made.
-/

namespace Erdos101.SquareErgodic15

open Finset Filter Set MeasureTheory
open scoped BigOperators Topology

abbrev Grid := ℕ × ℕ

/-- One-sided closed discrete square, of side cardinality `r+1`. -/
def sq (p : Grid) (r : ℕ) : Finset Grid :=
  (Finset.Icc p.1 (p.1+r)) ×ˢ (Finset.Icc p.2 (p.2+r))

@[simp] theorem mem_sq {p z : Grid} {r : ℕ} :
    z ∈ sq p r ↔ (p.1 ≤ z.1 ∧ z.1 ≤ p.1 + r) ∧ (p.2 ≤ z.2 ∧ z.2 ≤ p.2 + r) := by
  simp [sq, and_assoc]

@[simp] theorem card_sq (p : Grid) (r : ℕ) : (sq p r).card = (r+1)^2 := by
  simp [sq, Nat.card_Icc, pow_two, Nat.add_assoc]

/-- Halo of origins of squares of radius at most `r` that can meet the square at `p`. -/
private def halo (p : Grid) (r : ℕ) : Finset Grid :=
  (Finset.Icc (p.1-r) (p.1+r)) ×ˢ (Finset.Icc (p.2-r) (p.2+r))

private theorem card_halo (p : Grid) (r : ℕ) : (halo p r).card ≤ 4 * (sq p r).card := by
  have h (x : ℕ) : (Finset.Icc (x-r) (x+r)).card ≤ 2*(r+1) := by
    rw [Nat.card_Icc]; omega
  calc
    (halo p r).card ≤ (2*(r+1)) * (2*(r+1)) := by
      simpa only [halo, Finset.card_product] using Nat.mul_le_mul (h p.1) (h p.2)
    _ = _ := by rw [card_sq]; ring

private theorem mem_halo_of_overlap {p q z : Grid} {r s : ℕ} (hs : s ≤ r)
    (hp : z ∈ sq p r) (hq : z ∈ sq q s) : q ∈ halo p r := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_sq.mp hp
  obtain ⟨⟨h5,h6⟩,h7,h8⟩ := mem_sq.mp hq
  simp only [halo, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Greedy finite weak bound: each selected origin supplies a high-average witness square,
contained in a common finite catalogue. The radii are arbitrary and may depend on the origin. -/
theorem finite_maximal (f : Grid → ℝ) (r : Grid → ℕ) (t : ℝ) (ht : 0 ≤ t)
    (s U : Finset Grid) (hU : ∀ p∈s, sq p (r p) ⊆ U)
    (hw : ∀ p∈s, t * (sq p (r p)).card ≤ ∑ z ∈ sq p (r p), f z)
    (hpos : ∀ z ∈ U, 0 ≤ f z) : t * s.card ≤ 4 * ∑ z ∈ U, f z := by
  classical
  induction s using Finset.strongInductionOn generalizing U with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨p,hp,hmax⟩ := s.exists_max_image r h
      let B := sq p (r p)
      let S := s \ halo p (r p)
      have hrem : S ⊆ s := Finset.sdiff_subset
      have hne : p ∉ S := by simp [S, halo]
      have hss : S ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hrem, fun hh ↦ hne (hh.symm ▸ hp)⟩
      have hsub : ∀ q ∈ S, sq q (r q) ⊆ U \ B := by
        intro q hq z hz
        obtain ⟨hqs,hqo⟩ := Finset.mem_sdiff.mp hq
        exact Finset.mem_sdiff.mpr ⟨hU q hqs hz, fun hz' ↦
          hqo (mem_halo_of_overlap (hmax q hqs) hz' hz)⟩
      have H := ih S hss (U \ B) hsub (fun q hq ↦ hw q (hrem hq))
        (fun z hz ↦ hpos z (Finset.mem_sdiff.mp hz).1)
      have hB : B ⊆ U := hU p hp
      have hsum := Finset.sum_sdiff hB (f := f)
      have hcard : (s \ S).card ≤ 4 * B.card := by
        apply le_trans _ (card_halo p (r p))
        apply Finset.card_le_card
        intro z hz
        by_contra hn
        exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, hn⟩)
      have hcard' : ((s \ S).card : ℝ) ≤ 4 * B.card := by exact_mod_cast hcard
      have hsc : ((s \ S).card : ℝ) + S.card = s.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hrem
      have hb : t * B.card ≤ ∑ z ∈ B, f z := hw p hp
      nlinarith [mul_le_mul_of_nonneg_left hcard' ht]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp only [Finset.card_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg hpos)


/-- A measure-preserving action of the positive quadrant. -/
structure Action {α : Type*} [MeasurableSpace α] (μ : Measure α) where
  run : Grid → α → α
  add_run : ∀ p q x, run (p+q) x = run q (run p x)
  preserves : ∀ z, MeasurePreserving (run z) μ μ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Averages over all `(r+1)²` translates including the origin. -/
noncomputable def average (A : Action μ) (f : α → ℝ) (r : ℕ) (x : α) : ℝ :=
  (∑ z ∈ sq 0 r, f (A.run z x)) / ((r+1 : ℕ) : ℝ)^2

private theorem avg_measurable (A : Action μ) {f : α → ℝ} (hf : Measurable f) (r : ℕ) :
    Measurable (average A f r) :=
  ((sq 0 r).measurable_sum fun z _ ↦ hf.comp (A.preserves z).measurable).div_const _

private theorem translated_sum (A : Action μ) (f : α → ℝ) (p : Grid) (r : ℕ) (x : α) :
    ∑ z ∈ sq 0 r, f (A.run z (A.run p x)) = ∑ z ∈ sq p r, f (A.run z x) := by
  apply Finset.sum_bij' (fun z _ ↦ p+z) (fun z _ ↦ z-p)
  · intro a ha
    simpa [Prod.fst_add,Prod.snd_add] using ha
  · intro a ha
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_sq.mp ha
    simp only [mem_sq,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
    omega
  · intro a _; simp
  · intro a ha
    obtain ⟨⟨h₁,_⟩,h₃,_⟩ := mem_sq.mp ha
    exact Prod.ext (show p.1+(a.1-p.1)=a.1 by omega) (show p.2+(a.2-p.2)=a.2 by omega)
  · intro a _; rw [A.add_run]

private def bad (A : Action μ) (f : α → ℝ) (t : ℝ) (M : ℕ) : Set α :=
  {x | ∃ r ≤ M, t < average A f r x}

private theorem bad_measurable (A : Action μ) {f : α → ℝ} (hf : Measurable f) (t : ℝ) (M : ℕ) :
    MeasurableSet (bad A f t M) := by
  have h : bad A f t M = ⋃ r ∈ Finset.range (M+1), {x | t < average A f r x} := by
    ext x
    simp [bad]
  rw [h]
  exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt measurable_const (avg_measurable A hf r)

private theorem grid_bound (A : Action μ) (f : α → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hf : 0 ≤ f) (M : ℕ) (x : α) :
    t * ∑ z ∈ sq 0 M, (bad A f t M).indicator (1 : α → ℝ) (A.run z x) ≤
      4 * ∑ z ∈ sq 0 (2*M), f (A.run z x) := by
  classical
  let s := (sq 0 M).filter fun z ↦ A.run z x ∈ bad A f t M
  have he : ∀ p ∈ s, ∃ r ≤ M, t < average A f r (A.run p x) := fun p h ↦
    (Finset.mem_filter.mp h).2
  let r : Grid → ℕ := fun p ↦ if h : p ∈ s then Nat.find (he p h) else 0
  have hr {p} (hp : p ∈ s) : r p ≤ M ∧ t < average A f (r p) (A.run p x) := by
    simpa [r,hp] using Nat.find_spec (he p hp)
  have hsub : ∀ p ∈ s, sq p (r p) ⊆ sq 0 (2*M) := by
    intro p hp z hz
    have h := mem_sq.mp (Finset.mem_filter.mp hp).1
    have hh := mem_sq.mp hz
    have hh' := (hr hp).1
    simp only [mem_sq, Prod.fst_zero,Prod.snd_zero,zero_add,zero_le,true_and] at h ⊢
    omega
  have hw : ∀ p ∈ s, t * (sq p (r p)).card ≤ ∑ z ∈ sq p (r p), f (A.run z x) := by
    intro p hp
    rw [card_sq, Nat.cast_pow, ← translated_sum]
    have h := (hr hp).2
    exact ((lt_div_iff₀ (by positivity)).mp h).le
  have H := finite_maximal (fun z ↦ f (A.run z x)) r t ht s (sq 0 (2*M)) hsub hw (fun _ _ ↦ hf _)
  simpa only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole] using H

private theorem integral_translate (A : Action μ) {g : α → ℝ} (hg : Integrable g μ) (z : Grid) :
    ∫ x, g (A.run z x) ∂μ = ∫ x, g x ∂μ := by
  have h := integral_map (A.preserves z).measurable.aemeasurable
    (show AEStronglyMeasurable g (μ.map (A.run z)) by rw [(A.preserves z).map_eq]; exact hg.1)
  rwa [(A.preserves z).map_eq, eq_comm] at h

private theorem integral_sum (A : Action μ) {g : α → ℝ} (hg : Integrable g μ) (s : Finset Grid) :
    (∫ x, ∑ z ∈ s, g (A.run z x) ∂μ) = s.card * ∫ x, g x ∂μ := by
  rw [integral_finsetSum (f := fun z x ↦ g (A.run z x)) s (fun z _ ↦ ((A.preserves z).integrable_comp hg.1).mpr hg)]
  simp [integral_translate A hg]

private theorem maximal_bounded [IsFiniteMeasure μ] (A : Action μ) {f : α → ℝ}
    (hf : Measurable f) (hint : Integrable f μ) (hp : 0 ≤ f) (t : ℝ) (ht : 0 < t) (M : ℕ) :
    μ (bad A f t M) ≤ ENNReal.ofReal (16 * (∫ x, f x ∂μ) / t) := by
  classical
  let g := (bad A f t M).indicator (1 : α → ℝ)
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator (bad_measurable A hf t M)
  have hint' (s : Finset Grid) {h : α → ℝ} (hh : Integrable h μ) :
      Integrable (fun x ↦ ∑ z ∈ s, h (A.run z x)) μ :=
    integrable_finsetSum _ fun z _ ↦ ((A.preserves z).integrable_comp hh.1).mpr hh
  have H := integral_mono ((hint' (sq 0 M) hg).const_mul t) ((hint' (sq 0 (2*M)) hint).const_mul 4)
    (fun x ↦ grid_bound A f t ht.le hp M x)
  change (∫ x, t * ∑ z ∈ sq 0 M, g (A.run z x) ∂μ) ≤ ∫ x, 4 * ∑ z ∈ sq 0 (2*M), f (A.run z x) ∂μ at H
  rw [integral_const_mul,integral_const_mul,integral_sum A hg,integral_sum A hint] at H
  have : (∫ x, g x ∂μ) = μ.real (bad A f t M) := integral_indicator_one (bad_measurable A hf t M)
  rw [this] at H
  have hc : ((sq 0 (2*M)).card : ℝ) ≤ 4 * (sq 0 M).card := by
    simp only [card_sq,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [show (0:ℝ) ≤ M by positivity]
  have H' : ((sq 0 M).card : ℝ)*(t*μ.real (bad A f t M)) ≤ (sq 0 M).card*(16* ∫ x,f x ∂μ) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (integral_nonneg (μ := μ) hp)]
  have ht' := (le_of_mul_le_mul_left H' (by simp [card_sq]; positivity))
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad A f t M))]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ ht).mpr
  simpa only [measureReal_def, mul_comm t] using ht'

/-- Weak type `(1,1)` maximal inequality for diagonal square averages of a nonnegative
measurable integrable observable. Applies equally to inverses of either generator; the sum
of four such one-sided estimates controls a centered-square maximal function. -/
theorem maximal [IsFiniteMeasure μ] (A : Action μ) {f : α → ℝ}
    (hf : Measurable f) (hint : Integrable f μ) (hp : 0 ≤ f) (t : ℝ) (ht : 0 < t) :
    μ {x | ∃ r : ℕ, t < average A f r x} ≤ ENNReal.ofReal (16 * (∫ x, f x ∂μ) / t) := by
  have h : {x | ∃ r : ℕ, t < average A f r x} = ⋃ M : ℕ, bad A f t M := by
    ext x
    exact ⟨fun ⟨r,hr⟩ ↦ Set.mem_iUnion.mpr ⟨r,r,le_rfl,hr⟩,
      fun hx ↦ let ⟨_,r,_,hr⟩ := Set.mem_iUnion.mp hx; ⟨r,hr⟩⟩
  have hm : Monotone (bad A f t) := fun _ _ h _ ⟨r,hr,ha⟩ ↦ ⟨r,hr.trans h,ha⟩
  rw [h,hm.measure_iUnion,iSup_le_iff]
  exact maximal_bounded A hf hint hp t ht


/-- Simultaneously in *all* radii: at almost every root the spatially averaged tails of a
decreasing sequence of bad loads are arbitrarily small. The cut-off may depend on the root.
This is stronger than a statement about each fixed large square separately. -/
theorem uniform_bad_tails [IsFiniteMeasure μ] (A : Action μ) (f : ℕ → α → ℝ)
    (hf : ∀ k, Measurable (f k)) (hi : ∀ k, Integrable (f k) μ) (hp : ∀ k, 0 ≤ f k)
    (ha : Antitone f) (hc : Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ r : ℕ, average A (f k) r x < ε := by
  have h (t : ℝ) (ht : 0 < t) : ∀ᵐ x ∂μ, ∃ k : ℕ, ∀ r : ℕ, average A (f k) r x ≤ t := by
    rw [ae_iff]
    apply nonpos_iff_eq_zero.mp
    have hl : Tendsto (fun k ↦ ENNReal.ofReal (16*(∫ x, f k x ∂μ)/t)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((hc.const_mul 16).div_const t)
    refine ge_of_tendsto' hl fun k ↦ (measure_mono ?_).trans (maximal A (hf k) (hi k) (hp k) t ht)
    intro x hx
    by_contra! hn
    exact hx ⟨k,fun r ↦ le_of_not_gt fun hr ↦ hn ⟨r,hr⟩⟩
  filter_upwards [ae_all_iff.mpr (fun j : ℕ ↦ h (1/(j+1)) (by positivity))] with x hx
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨k,hk⟩ := hx j
  refine ⟨k,fun m hm r ↦ (le_trans ?_ (hk r)).trans_lt hj⟩
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ ↦ ha hm (A.run z x)) (sq_nonneg _)

end Erdos101.SquareErgodic15

/-! # Pointwise square ergodic theorem

A bounded Maker-type triangular argument gives the diagonal limit for bounded observables,
and the square weak maximal estimate extends it to the full integrable class. The limit is
expressed through the iterated invariant conditional expectations, with no ergodicity
hypothesis required.
-/

namespace Erdos101.SquareErgodic15
open MeasureTheory MeasurableSpace Function Set Filter Finset LeanPool.PointwiseBirkhoff
open scoped Topology BigOperators

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {T V : α → α}

/-- The action of two commuting measure-preserving transformations of a space. -/
def generated (hT : MeasurePreserving T μ μ) (hV : MeasurePreserving V μ μ)
    (hc : Function.Commute T V) : Action μ where
  run z x := T^[z.1] (V^[z.2] x)
  add_run p q x := by
    dsimp only [Prod.fst_add,Prod.snd_add]
    rw [add_comm p.1 q.1,add_comm p.2 q.2,iterate_add_apply,iterate_add_apply,
      (hc.iterate_iterate p.1 q.2).eq]
  preserves z := (hT.iterate z.1).comp (hV.iterate z.2)

private lemma Q_as_iterated (hT : MeasurePreserving T μ μ) (hV : MeasurePreserving V μ μ)
    (hc : Function.Commute T V) (f : α → ℝ) (n : ℕ) (x : α) :
    average (generated hT hV hc) f n x =
      birkhoffAverage ℝ V (birkhoffAverage ℝ T f (n+1)) (n+1) x := by
  have hr : Finset.Icc 0 n = Finset.range (n+1) := by ext v; simp
  simp only [average, sq, Prod.fst_zero,Prod.snd_zero,zero_add,hr,generated,Finset.sum_product,
    birkhoffAverage,birkhoffSum,smul_eq_mul,← Finset.mul_sum, div_eq_mul_inv]
  rw [Finset.sum_comm]; ring

/-- A countable set of error tests suffices to get a single conull set of spatial roots. -/
private theorem ae_tendsto {u : ℕ → α → ℝ} {v : α → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᵐ x ∂μ, ∀ᶠ n in atTop, |u n x - v x| < ε) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)) := by
  filter_upwards [ae_all_iff.mpr (fun k : ℕ ↦ h (1/(k+1)) (by positivity))] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  exact (hx k).mono fun n hn ↦ (by simpa [Real.dist_eq] using hn.trans hk)

private theorem markov_real [IsFiniteMeasure μ] {f : α → ℝ}
    (hpos : 0 ≤ᵐ[μ] f) (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    μ {x | t ≤ f x} ≤ ENNReal.ofReal ((∫ x, f x ∂μ) / t) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | t ≤ f x})]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ ht).mpr
  simpa only [mul_comm t,measureReal_def] using mul_meas_ge_le_integral_of_nonneg hpos hf t

private theorem ae_exists_lt [IsFiniteMeasure μ] {h : ℕ → α → ℝ}
    (hh : ∀ k, Integrable (h k) μ) (hp : ∀ k, 0 ≤ᵐ[μ] h k)
    (hc : Tendsto (fun k ↦ ∫ x, h k x ∂μ) atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂μ, ∃ k, h k x < t := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  have H : Tendsto (fun k ↦ ENNReal.ofReal ((∫ x, h k x ∂μ) / t)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hc.div_const t)
  refine ge_of_tendsto' H fun k ↦ le_trans (measure_mono ?_) (markov_real (hp k) (hh k) ht)
  intro x hn
  exact le_of_not_gt fun hx ↦ hn ⟨k,hx⟩

omit [MeasurableSpace α] in
private theorem Babs {n : ℕ} (F G : α → ℝ) (i : ℕ → α) (s : Finset ℕ)
    (h : ∀ j ∈ s, |F (i j)| ≤ G (i j)) :
    |(n:ℝ)⁻¹ * ∑ j ∈ s, F (i j)| ≤ (n:ℝ)⁻¹ * ∑ j ∈ s, G (i j) := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h))
    (by positivity)

/-- A bounded sequence of observables may be averaged with the index of the observable
equal to the square's side. The pointwise bound `M` on approximation errors is merely
integrable: uniform essential boundedness of the limit is not needed. -/
private theorem maker [IsProbabilityMeasure μ] (hV : MeasurePreserving V μ μ)
    (u : ℕ → α → ℝ) (v M : α → ℝ) (hu : ∀ k, Measurable (u k))
    (hv : Measurable v) (hvint : Integrable v μ) (hm : Integrable M μ)
    (hbound : ∀ k x, |u k x - v x| ≤ M x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ V (u n) (n+1) x) atTop
      (𝓝 (invCondexp μ V v x)) := by
  classical
  let e : ℕ → α → ℝ := fun k x ↦ ⨆ j : ℕ, |u (k+j) x - v x|
  have em (k) : Measurable (e k) := Measurable.iSup fun j : ℕ ↦ ((hu (k+j)).sub hv).abs
  have eub (k) (x) : e k x ≤ M x := ciSup_le fun j ↦ hbound (k+j) x
  have elb {n k} (hn : k ≤ n) (x) : |u n x - v x| ≤ e k x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact le_ciSup (f := fun j : ℕ ↦ |u (k+j) x - v x|) (by
      exact ⟨M x,Set.forall_mem_range.mpr fun j ↦ hbound (k+j) x⟩) j
  have ep (k) : 0 ≤ e k := fun x ↦ (abs_nonneg _).trans (elb (le_refl k) x)
  have ei (k) : Integrable (e k) μ := hm.mono' (em k).aestronglyMeasurable <|
    Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (ep k x)] using eub k x
  have ec : ∀ᵐ x ∂μ, Tendsto (fun n ↦ e n x) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp hx (ε/2) (by positivity)
    refine ⟨k,fun n hn ↦ ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (ep n x)]
    exact (ciSup_le fun j ↦ (hk (n+j) (by omega)).le).trans_lt (by linarith)
  have eic : Tendsto (fun k ↦ ∫ x,e k x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0:ℝ)) M
      (fun k ↦ (em k).aestronglyMeasurable) hm
      (fun k ↦ Eventually.of_forall <| fun x ↦ by simpa [Real.norm_eq_abs,abs_of_nonneg (ep k x)] using eub k x) ec
  let H := fun k ↦ invCondexp μ V (e k)
  have hp (k) : 0 ≤ᵐ[μ] H k := condExp_nonneg (Eventually.of_forall (ep k))
  have Hi (k) : Integrable (H k) μ := integrable_condExp
  have HL : Tendsto (fun k ↦ ∫ x,H k x ∂μ) atTop (𝓝 0) := by
    simpa only [H,invCondexp,integral_condExp (invariants_le V)] using eic
  have HC (k) := birkhoffErgodicTheorem' μ hV (ei k)
  have VC := birkhoffErgodicTheorem' μ hV hvint
  apply ae_tendsto
  intro ε hε
  have hp' : 0 < ε/3 := by positivity
  filter_upwards [ae_all_iff.mpr HC, VC, ae_exists_lt Hi hp HL hp'] with x hx hvx hsel
  obtain ⟨k,hk⟩ := hsel
  have h₁ := Metric.tendsto_nhds.mp ((hx k).comp (tendsto_add_atTop_nat 1)) (ε/3) hp'
  have h₂ := Metric.tendsto_nhds.mp (hvx.comp (tendsto_add_atTop_nat 1)) (ε/3) hp'
  filter_upwards [h₁,h₂,eventually_ge_atTop k] with n hn hvn hkn
  have hb : |birkhoffAverage ℝ V (u n) (n+1) x - birkhoffAverage ℝ V v (n+1) x|
      ≤ birkhoffAverage ℝ V (e k) (n+1) x := by
    have hsub := congrFun (congrFun (birkhoffAverage_sub (R := ℝ) (f := V) (g := u n) (g' := v)) (n+1)) x
    change birkhoffAverage ℝ V (u n - v) (n+1) x = _ - _ at hsub
    rw [← hsub]
    exact Babs (fun y ↦ u n y-v y) (e k) (fun i ↦ V^[i] x) (Finset.range (n+1))
      (fun i _ ↦ elb hkn (V^[i] x))
  have hdiff := abs_sub_le (birkhoffAverage ℝ V (u n) (n+1) x)
    (birkhoffAverage ℝ V v (n+1) x) (invCondexp μ V v x)
  change dist (birkhoffAverage ℝ V (e k) (n+1) x) (H k x) < _ at hn
  change dist (birkhoffAverage ℝ V v (n+1) x) (invCondexp μ V v x) < _ at hvn
  rw [Real.dist_eq] at hn hvn
  have := (abs_lt.mp hn).2
  linarith


/-- The bounded part of the diagonal square theorem. -/
private theorem bounded_square [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hV : MeasurePreserving V μ μ) (hc : Function.Commute T V)
    {f : α → ℝ} (hf : Measurable f) (hint : Integrable f μ) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ average (generated hT hV hc) f n x) atTop
      (𝓝 (invCondexp μ V (invCondexp μ T f) x)) := by
  let v := invCondexp μ T f
  let u := fun n ↦ birkhoffAverage ℝ T f (n+1)
  have vm : Measurable v := stronglyMeasurable_condExp.measurable.le (invariants_le T)
  have vi : Integrable v μ := integrable_condExp
  have um (n) : Measurable (u n) :=
    measurable_const.mul ((Finset.range (n+1)).measurable_sum fun i _ ↦ hf.comp (hT.measurable.iterate i))
  have uC (n x) : |u n x| ≤ C := by
    calc
      |u n x| ≤ ((n+1:ℕ):ℝ)⁻¹ * ∑ _j ∈ Finset.range (n+1), C :=
        Babs (n := n+1) f (fun _ ↦ C) (fun i ↦ T^[i] x) (Finset.range (n+1)) (fun i _ ↦ hC (T^[i] x))
      _ = _ := by simp [← mul_assoc]; field_simp
  have ul : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)) :=
    (birkhoffErgodicTheorem' μ hT hint).mono fun x hx ↦ hx.comp (tendsto_add_atTop_nat 1)
  have H := maker hV u v (fun x ↦ C + |v x|) um vm vi ((integrable_const C).add vi.abs)
    (fun n x ↦ (abs_sub _ _).trans (add_le_add (uC n x) (le_refl _))) ul
  simpa only [Q_as_iterated] using H

/-- Both invariant conditional expectations are contractions in the integral of the absolute
difference. This estimate suffices to identify the almost-everywhere limit for all `L¹`. -/
private theorem contraction {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (U : α → α) :
    (∫ x, |invCondexp μ U f x - invCondexp μ U g x| ∂μ) ≤ ∫ x, |f x - g x| ∂μ := by
  have E := condExp_sub hf hg (invariants U)
  have h : (fun x ↦ |invCondexp μ U f x - invCondexp μ U g x|) =ᵐ[μ]
      (fun x ↦ |invCondexp μ U (f-g) x|) := E.symm.fun_comp abs
  rw [integral_congr_ae h]
  exact integral_abs_condExp_le (f-g)

private lemma avg_diff (A : Action μ) (f g : α → ℝ) (n : ℕ) (x : α) :
    |average A f n x - average A g n x| ≤ average A (fun y ↦ |f y-g y|) n x := by
  rw [average,average,average, ← sub_div, ← Finset.sum_sub_distrib,abs_div,abs_of_nonneg (sq_nonneg ((n+1:ℕ):ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)

/-- Extend from bounded observables by diagonal-square maximal control and truncation. -/
theorem square_ergodic [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hV : MeasurePreserving V μ μ) (hc : Function.Commute T V)
    {f : α → ℝ} (hf : Measurable f) (hint : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ average (generated hT hV hc) f n x) atTop
      (𝓝 (invCondexp μ V (invCondexp μ T f) x)) := by
  classical
  let A := generated hT hV hc
  let L := fun g : α → ℝ ↦ invCondexp μ V (invCondexp μ T g)
  let g : ℕ → α → ℝ := fun k ↦ {x | |f x| ≤ k}.indicator f
  let d := fun k x ↦ |f x - g k x|
  let D := fun k x ↦ |L f x - L (g k) x|
  have hs (k : ℕ) : MeasurableSet {x | |f x| ≤ k} := measurableSet_le hf.abs measurable_const
  have gm (k) : Measurable (g k) := hf.indicator (hs k)
  have gi (k) : Integrable (g k) μ := hint.indicator (hs k)
  have gb (k : ℕ) (x) : |g k x| ≤ k := by
    by_cases h : |f x| ≤ k <;> simp [g,h]
  have dm (k) : Measurable (d k) := (hf.sub (gm k)).abs
  have di (k) : Integrable (d k) μ := (hint.sub (gi k)).abs
  have dp (k) : 0 ≤ d k := fun _ ↦ abs_nonneg _
  have Di (k) : Integrable (D k) μ := integrable_condExp.sub integrable_condExp |>.abs
  have Dp (k) : 0 ≤ D k := fun _ ↦ abs_nonneg _
  have idlim : Tendsto (fun k ↦ ∫ x,d k x ∂μ) atTop (𝓝 0) := by
    apply (show (∫ _, (0 : ℝ) ∂μ) = 0 by simp) ▸
      tendsto_integral_of_dominated_convergence (fun x ↦ |f x|) (fun k ↦ (dm k).aestronglyMeasurable)
        hint.abs
    · exact fun k ↦ Eventually.of_forall fun x ↦ by
        by_cases h : |f x| ≤ k <;> simp [d,g,h]
    · apply Eventually.of_forall
      intro x
      obtain ⟨k,hk⟩ := exists_nat_ge |f x|
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      have h : |f x| ≤ n := hk.trans (by exact_mod_cast hn)
      simp [d,g,h]
  have iDb (k) : (∫ x, D k x ∂μ) ≤ ∫ x, d k x ∂μ :=
    (contraction (f := invCondexp μ T f) (g := invCondexp μ T (g k)) integrable_condExp integrable_condExp V).trans
      (contraction hint (gi k) T)
  have conv (k) := bounded_square hT hV hc (gm k) (gi k) (gb k)
  apply ae_tendsto
  intro ε hε
  let t := ε/4
  have ht : 0 < t := by dsimp [t]; positivity
  let B := fun k ↦ {x | ∃ n : ℕ, t < average A (d k) n x}
  let F := fun k ↦ {x | t ≤ D k x}
  have mB (k) := maximal A (dm k) (di k) (dp k) t ht
  have mF (k) := markov_real (Eventually.of_forall (Dp k)) (Di k) ht
  have hsel : ∀ᵐ x ∂μ, ∃ k : ℕ, x ∉ B k ∪ F k := by
    rw [ae_iff]
    apply nonpos_iff_eq_zero.mp
    have h₁ := ENNReal.tendsto_ofReal ((idlim.const_mul 16).div_const t)
    have h₂ := ENNReal.tendsto_ofReal (idlim.div_const t)
    refine ge_of_tendsto' (by simpa using h₁.add h₂) fun k ↦ ?_
    have hinc : {x | ¬ ∃ k : ℕ, x ∉ B k ∪ F k} ⊆ B k ∪ F k := fun x h ↦ by
      by_contra hn
      exact h ⟨k,hn⟩
    exact (measure_mono hinc).trans <| (measure_union_le _ _).trans <| add_le_add (mB k)
      ((mF k).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (iDb k) ht.le)))
  filter_upwards [hsel,ae_all_iff.mpr conv] with x hx H
  obtain ⟨k,hk⟩ := hx
  have hD : D k x < t := lt_of_not_ge (fun h ↦ hk <| Or.inr h)
  have hB (n) : average A (d k) n x ≤ t := le_of_not_gt (fun h ↦ hk <| Or.inl ⟨n,h⟩)
  have HC := Metric.tendsto_nhds.mp (H k) t ht
  filter_upwards [HC] with n hn
  rw [Real.dist_eq] at hn
  change |average A (g k) n x - L (g k) x| < t at hn
  change |average A f n x - L f x| < ε
  have hfg : |average A f n x - average A (g k) n x| ≤ t := (avg_diff A f (g k) n x).trans (hB n)
  change |L f x - L (g k) x| < t at hD
  rw [abs_sub_comm] at hD
  linarith [abs_sub_le (average A f n x) (average A (g k) n x) (L f x),
    abs_sub_le (average A (g k) n x) (L (g k) x) (L f x),show t=ε/4 from rfl]

end Erdos101.SquareErgodic15

/-! # Nonergodic centered-square averages and invariant positive intensity -/

namespace Erdos101.SquareErgodic15
open MeasureTheory MeasurableSpace Function Set Filter Finset LeanPool.PointwiseBirkhoff
open scoped Topology BigOperators

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

abbrev Lattice := ℤ × ℤ

/-- The rerooting action used in an ordinal stationary marked process. -/
structure ZAction {α : Type*} [MeasurableSpace α] (μ : Measure α) where
  run : Lattice → α → α
  zero_run : run 0 = id
  add_run : ∀ p q x, run (p+q) x = run q (run p x)
  preserves : ∀ p, MeasurePreserving (run p) μ μ

namespace ZAction
variable (A : ZAction μ)

theorem run_commute (p q : Lattice) : Function.Commute (A.run p) (A.run q) := by
  intro x; rw [← A.add_run, add_comm, A.add_run]

theorem run_iterate (p : Lattice) (k : ℕ) : (A.run p)^[k] = A.run (k • p) := by
  induction k with
  | zero => simp [A.zero_run]
  | succ n ih => funext x; rw [iterate_succ_apply,ih,succ_nsmul',A.add_run]

theorem inv_neg (p : Lattice) : invariants (A.run (-p)) = invariants (A.run p) := by
  have hh (a : Lattice) (s : Set α) (h : A.run a ⁻¹' s = s) : A.run (-a) ⁻¹' s = s := by
    have := congrArg (fun t ↦ A.run (-a) ⁻¹' t) h
    have hc : A.run a ∘ A.run (-a) = id := funext fun x ↦ by
      simp only [comp_apply, ← A.add_run, neg_add_cancel, A.zero_run, id_eq]
    simpa only [← Set.preimage_comp,hc,Set.preimage_id] using this.symm
  ext s
  simp only [measurableSet_invariants, and_congr_right_iff]
  intro _
  exact ⟨fun hs ↦ by simpa using hh (-p) s hs, hh p s⟩

theorem inv_smul (p : Lattice) (k : ℤ) : invariants (A.run p) ≤ invariants (A.run (k • p)) := by
  cases k with
  | ofNat n => simpa [A.run_iterate] using le_invariants_iterate (A.run p) n
  | negSucc n => rw [negSucc_zsmul,A.inv_neg,← A.run_iterate]; exact le_invariants_iterate _ _

abbrev ex1 : Lattice := (1,0)
abbrev ex2 : Lattice := (0,1)

/-- Invariant intensity attached to a stationary observable. -/
noncomputable def spatialLimit (f : α → ℝ) := invCondexp μ (A.run ex2) (invCondexp μ (A.run ex1) f)

theorem spatialLimit_measurable (f : α → ℝ) : Measurable (A.spatialLimit f) :=
  stronglyMeasurable_condExp.measurable.le (invariants_le _)

theorem spatialLimit_integrable (f : α → ℝ) : Integrable (A.spatialLimit f) μ := integrable_condExp

theorem spatialLimit_integral [IsProbabilityMeasure μ] (f : α → ℝ) :
    ∫ x, A.spatialLimit f x ∂μ = ∫ x, f x ∂μ := by
  simp only [spatialLimit, invCondexp, integral_condExp (invariants_le _)]

/-- The limiting density is invariant under every integer recentering; this is simultaneous
almost surely because the lattice is countable. -/
theorem spatialLimit_invariant [IsProbabilityMeasure μ] (f : α → ℝ) (z : Lattice) :
    A.spatialLimit f ∘ A.run z =ᵐ[μ] A.spatialLimit f := by
  let g := invCondexp μ (A.run ex1) f
  let V := A.run ex2
  let U := A.run (z.1 • ex1)
  have hg : Measurable[invariants U] g :=
    stronglyMeasurable_condExp.measurable.le (A.inv_smul ex1 z.1)
  have gu : g ∘ U = g := comp_eq_of_measurable_invariants hg
  have cg (i) (x) : g (V^[i] (U x)) = g (V^[i] x) := by
    rw [((A.run_commute ex2 (z.1 • ex1)).iterate_left i).eq]
    exact congrFun gu _
  have hau (n) (x) : birkhoffAverage ℝ V g n (U x) = birkhoffAverage ℝ V g n x := by
    simp only [birkhoffAverage,birkhoffSum,cg]
  have B := birkhoffErgodicTheorem' μ (A.preserves ex2) (show Integrable g μ from integrable_condExp)
  have zeq : z = z.1 • ex1 + z.2 • ex2 := by ext <;> simp [ex1,ex2]
  have hc : A.spatialLimit f ∘ A.run (z.2 • ex2) = A.spatialLimit f :=
    comp_eq_of_measurable_invariants (stronglyMeasurable_condExp.measurable.le (A.inv_smul ex2 z.2))
  filter_upwards [B,(A.preserves (z.1 • ex1)).quasiMeasurePreserving.ae B] with x hx hux
  change A.spatialLimit f (A.run z x) = A.spatialLimit f x
  rw [zeq,A.add_run]
  refine (congrFun hc (U x)).trans ?_
  have hu : Tendsto (fun n ↦ birkhoffAverage ℝ V g n x) atTop (𝓝 (A.spatialLimit f (U x))) := by
    change Tendsto (fun n ↦ birkhoffAverage ℝ V g n (U x)) atTop (𝓝 (A.spatialLimit f (U x))) at hux
    simpa only [hau] using hux
  exact tendsto_nhds_unique hu hx

/-- Positive mean leaves positive almost-sure local asymptotic density on a positive-mass
event, even in a nonergodic process. -/
theorem spatialLimit_positive [IsProbabilityMeasure μ] (f : α → ℝ) (hf : 0 < ∫ x,f x ∂μ) :
    0 < μ {x | 0 < A.spatialLimit f x} := by
  by_contra! h
  have hh : A.spatialLimit f ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE,ae_iff]
    simpa [nonpos_iff_eq_zero] using h
  exact (not_le_of_gt hf) (by rw [← A.spatialLimit_integral f]; exact integral_nonpos_of_ae hh)


/-- The exact integer rank catalogue, indexed by `n = R-1`. -/
noncomputable def catalogue (n : ℕ) : Finset Lattice :=
  Finset.Icc (-(n:ℤ)-1) n ×ˢ Finset.Icc (-(n:ℤ)-1) n

private abbrev Signs := Bool × Bool
private def sign (b : Bool) : ℤ := if b then -1 else 1
private def off (b : Bool) : ℤ := if b then -1 else 0
private def index (b : Bool) (n : ℕ) : ℤ := sign b * (n:ℤ) + off b
private def decodeSign (i : ℤ) : Bool := decide (i<0)
private def decodeIndex (i : ℤ) : ℕ := if i<0 then (-1-i).toNat else i.toNat

private theorem encode_decode (i : ℤ) : index (decodeSign i) (decodeIndex i) = i := by
  by_cases h : i < 0 <;> simp [decodeSign,decodeIndex,index,sign,off,h] <;> omega
private theorem decode_encode (b : Bool) (n : ℕ) :
    decodeSign (index b n) = b ∧ decodeIndex (index b n) = n := by
  cases b <;> simp [decodeSign,index,sign,off,decodeIndex]
  omega
private theorem decode_bounded {i : ℤ} {n : ℕ} (hi : -(n:ℤ)-1 ≤ i ∧ i ≤ n) :
    decodeIndex i ≤ n := by dsimp only [decodeIndex]; split <;> omega
private theorem encode_bounded (b : Bool) {i n : ℕ} (h : i ≤ n) :
    -(n:ℤ)-1 ≤ index b i ∧ index b i ≤ n := by cases b <;> simp [index,sign,off] <;> omega

private def gridIndex (c : Signs) (w : Grid) : Lattice := (index c.1 w.1,index c.2 w.2)

private theorem sum_split (n : ℕ) (g : Lattice → ℝ) :
    (∑ z ∈ catalogue n, g z) = ∑ c : Signs, ∑ w ∈ sq 0 n, g (gridIndex c w) := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij'
    (fun z _ ↦ ((decodeSign z.1,decodeSign z.2),(decodeIndex z.1,decodeIndex z.2)))
    (fun u _ ↦ gridIndex u.1 u.2)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    simp only [Finset.mem_product,Finset.mem_univ,mem_sq,Prod.fst_zero,Prod.snd_zero,
      zero_le,zero_add,true_and]
    exact ⟨decode_bounded (Finset.mem_Icc.mp h₁),decode_bounded (Finset.mem_Icc.mp h₂)⟩
  · rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ hu
    obtain ⟨_,hh⟩ := Finset.mem_product.mp hu
    simp only [mem_sq,Prod.fst_zero,Prod.snd_zero,zero_le,zero_add,true_and] at hh
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (encode_bounded a hh.1),
      Finset.mem_Icc.mpr (encode_bounded b hh.2)⟩
  · intro z _; exact Prod.ext (encode_decode z.1) (encode_decode z.2)
  · rintro ⟨⟨a,b⟩,⟨i,j⟩⟩ _
    simp only [gridIndex,(decode_encode a i).1,(decode_encode a i).2,
      (decode_encode b j).1,(decode_encode b j).2]
  · intro z _; congr 1; exact (Prod.ext (encode_decode z.1) (encode_decode z.2)).symm

private def quadrant (c : Signs) : Action μ :=
  generated (A.preserves (sign c.1 • ex1)) (A.preserves (sign c.2 • ex2)) (A.run_commute _ _)

private lemma quadrant_run (c : Signs) (w : Grid) (x : α) :
    (A.quadrant c).run w (A.run (off c.1,off c.2) x) = A.run (gridIndex c w) x := by
  dsimp only [quadrant,generated]
  simp only [A.run_iterate,← A.add_run]
  congr 1
  ext <;> simp [ex1,ex2,gridIndex,index] <;> ring

/-- The normalized true centered catalogue `[-n-1,n]^2`. -/
noncomputable def centeredAverage (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  (∑ z ∈ catalogue n, f (A.run z x)) / (4 * ((n+1:ℕ):ℝ)^2)

private theorem centered_quadrants (f : α → ℝ) (n : ℕ) (x : α) :
    A.centeredAverage f n x =
      (∑ c : Signs, average (A.quadrant c) f n (A.run (off c.1, off c.2) x)) / 4 := by
  simp only [centeredAverage,sum_split,average,A.quadrant_run,← Finset.sum_div]
  ring

private lemma inv_sign (p : Lattice) (b : Bool) :
    invariants (A.run (sign b • p)) = invariants (A.run p) := by
  cases b <;> simp [sign,A.inv_neg]

/-- Every square, every sufficiently large radius, one positive-mass compatible invariant
intensity. The test works for any measurable integrable cell load, not only indicators or
uniformly bounded cell catalogues. No ergodic decomposition is needed. -/
theorem centered_ergodic [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hint : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ A.centeredAverage f n x) atTop (𝓝 (A.spatialLimit f x)) := by
  have h (c : Signs) : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ average (A.quadrant c) f n (A.run (off c.1,off c.2) x)) atTop
        (𝓝 (A.spatialLimit f x)) := by
    let a := (off c.1,off c.2)
    have H := square_ergodic (A.preserves (sign c.1 • ex1)) (A.preserves (sign c.2 • ex2))
      (A.run_commute _ _) hf hint
    filter_upwards [(A.preserves a).quasiMeasurePreserving.ae H, A.spatialLimit_invariant f a] with x hx hi
    change A.spatialLimit f (A.run a x) = A.spatialLimit f x at hi
    rw [← hi]
    simpa only [a,quadrant,invCondexp,A.inv_sign,spatialLimit] using hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  have H := (tendsto_finsetSum Finset.univ fun c _ ↦ hx c).div_const (4:ℝ)
  simpa [A.centered_quadrants,Signs] using H

/-- Integrable observables, including ones initially only defined measurably almost everywhere. -/
theorem centered_ergodic' [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ A.centeredAverage f n x) atTop (𝓝 (A.spatialLimit f x)) := by
  let g := hf.1.mk f
  have hfg : f =ᵐ[μ] g := hf.1.ae_eq_mk
  have hl : A.spatialLimit f =ᵐ[μ] A.spatialLimit g := condExp_congr_ae (condExp_congr_ae hfg)
  have hg := A.centered_ergodic hf.1.measurable_mk ((integrable_congr hfg).mp hf)
  have h (z : Lattice) : ∀ᵐ x ∂μ, f (A.run z x) = g (A.run z x) :=
    (A.preserves z).quasiMeasurePreserving.ae hfg
  filter_upwards [ae_all_iff.mpr h,hl,hg] with x hx he ht
  simpa only [centeredAverage,hx,he] using ht

/-- Uniform centered-square tail conclusion for all cutoffs and radii at once. -/
theorem centered_uniform_bad_tails [IsFiniteMeasure μ] (f : ℕ → α → ℝ)
    (hf : ∀ k, Measurable (f k)) (hi : ∀ k, Integrable (f k) μ) (hp : ∀ k, 0 ≤ f k)
    (ha : Antitone f) (hc : Tendsto (fun k ↦ ∫ x,f k x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, A.centeredAverage (f k) n x < ε := by
  have h (c : Signs) := (A.preserves (off c.1,off c.2)).quasiMeasurePreserving.ae
    (uniform_bad_tails (A.quadrant c) f hf hi hp ha hc)
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro ε hε
  choose K hK using (fun c : Signs ↦ hx c ε hε)
  refine ⟨Finset.univ.sup K,fun k hk n ↦ ?_⟩
  rw [A.centered_quadrants]
  have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset Signs)) Finset.univ_nonempty
    (fun c hc' ↦ hK c k ((Finset.le_sup hc').trans hk) n)
  simpa [Signs,div_lt_iff₀, mul_comm ε] using hsum

end ZAction
end Erdos101.SquareErgodic15
