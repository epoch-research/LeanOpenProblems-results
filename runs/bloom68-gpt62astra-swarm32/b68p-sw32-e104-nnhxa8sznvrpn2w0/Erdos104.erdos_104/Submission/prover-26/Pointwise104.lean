/-
Copyright (c) 2026 Lua Viana Reis, Oliver Butterley, Pietro Monticone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lua Viana Reis, Oliver Butterley, Pietro Monticone
-/

import Mathlib.Algebra.Order.Group.PartialSups
import Mathlib.Algebra.Order.SuccPred.PartialSups
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pointwise Birkhoff averages in both time directions

The one-sided maximal-sum argument on finite measure spaces below is adapted from the Apache-2.0 file
`LeanPool/PointwiseBirkhoff/Main.lean` by Lua Viana Reis, Oliver Butterley, and
Pietro Monticone. No import from LeanPool is required.

`Work5.Pointwise104.birkhoffAverage_bilateral` gives the common forward and
backward limit as the conditional expectation onto the forward invariant σ-algebra.
`signedBirkhoffSum_sub` gives exact interval sums and `signedBirkhoffSum_slopes`
identifies their primitive’s asymptotic slope at both ends of `ℤ`.
-/

open scoped MeasureTheory

namespace Work5.Pointwise104

open MeasureTheory MeasurableSpace Filter Topology

variable {α : Type*}

section OneSided

variable {f : α → α} {φ : α → ℝ} {n : ℕ} {x : α}

/-- The maximum of `birkhoffSum f φ i` for `i` ranging from `1` to `n + 1`. -/
private def birkhoffMax (f : α → α) (φ : α → ℝ) : ℕ →o (α → ℝ) :=
  partialSups (birkhoffSum f φ ∘ .succ)

private lemma birkhoffMax_succ : birkhoffMax f φ n.succ x = φ x + 0 ⊔ birkhoffMax f φ n (f x) := by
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
private abbrev birkhoffMaxDiff (f : α → α) (φ : α → ℝ) (n : ℕ) (x : α) :=
  birkhoffMax f φ (n + 1) x - birkhoffMax f φ n (f x)

private theorem birkhoffMaxDiff_aux :
    birkhoffMaxDiff f φ n x = φ x - (0 ⊓ birkhoffMax f φ n (f x)) := by
  rw [sub_eq_sub_iff_add_eq_add, birkhoffMax_succ, add_assoc, add_right_inj, max_add_min, zero_add]

private lemma birkhoffMaxDiff_antitone : Antitone (birkhoffMaxDiff f φ) := by
  intro m n h x
  rw [birkhoffMaxDiff_aux, birkhoffMaxDiff_aux]
  apply sub_le_sub_left
  exact inf_le_inf_left _ ((birkhoffMax f φ).monotone' h _)

private lemma birkhoffSum_measurable [MeasurableSpace α]
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    Measurable (birkhoffSum f φ n) := by
  apply Finset.measurable_sum
  measurability

private lemma birkhoffMax_measurable [MeasurableSpace α]
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    Measurable (birkhoffMax f φ n) := by
  induction n with
  | zero => simpa [birkhoffMax] using hφ
  | succ n hn =>
      have hsucc :
          birkhoffMax f φ n.succ = φ + (0 ⊔ (birkhoffMax f φ n ∘ f)) := by
        funext x
        exact birkhoffMax_succ
      rw [hsucc]
      exact hφ.add (measurable_const.sup (hn.comp hf))

/-- The supremum of `birkhoffSum f φ (n + 1) x` over `n : ℕ`. -/
private noncomputable def birkhoffSup (f : α → α) (φ : α → ℝ) (x : α) : EReal :=
  iSup fun n ↦ ↑(birkhoffSum f φ (n + 1) x)

private lemma birkhoffSup_measurable [MeasurableSpace α]
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    Measurable (birkhoffSup f φ) := Measurable.iSup
  (fun _ ↦ Measurable.coe_real_ereal (birkhoffSum_measurable hf hφ))

/-- The set of points `x` for which `birkhoffSup f φ x = ⊤`. -/
private def divergentSet (f : α → α) (φ : α → ℝ) : Set α := (birkhoffSup f φ)⁻¹' {⊤}

private lemma divergentSet_invariant : f x ∈ divergentSet f φ ↔ x ∈ divergentSet f φ := by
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

private lemma divergentSet_measurable [MeasurableSpace α]
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    MeasurableSet (divergentSet f φ) :=
      measurableSet_preimage (birkhoffSup_measurable hf hφ) (measurableSet_singleton _)

private lemma divergentSet_mem_invalg [MeasurableSpace α]
    {f : α → α} (hf : Measurable f)
    {φ : α → ℝ} (hφ : Measurable φ) :
    MeasurableSet[invariants f] (divergentSet f φ) :=
  ⟨divergentSet_measurable hf hφ, funext (fun _ ↦ propext divergentSet_invariant)⟩

private lemma birkhoffMax_tendsto_top_mem_divergentSet (hx : x ∈ divergentSet f φ) :
    Tendsto (birkhoffMax f φ · x) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  simp only [divergentSet, Set.mem_preimage, birkhoffSup, Set.mem_singleton_iff, iSup_eq_top] at hx
  rcases hx b (EReal.coe_lt_top _) with ⟨N, hN⟩
  norm_cast at hN
  use N
  exact fun n hn ↦
    le_trans (le_of_lt hN) (le_partialSups_of_le (birkhoffSum f φ ∘ .succ) hn x)

private lemma birkhoffMaxDiff_tendsto_of_mem_divergentSet (hx : x ∈ divergentSet f φ) :
    Tendsto (birkhoffMaxDiff f φ · x) atTop (𝓝 (φ x)) := by
  have hx' : f x ∈ divergentSet f φ := divergentSet_invariant.mpr hx
  simp_rw [birkhoffMaxDiff_aux]
  nth_rw 2 [← sub_zero (φ x)]
  apply Tendsto.sub tendsto_const_nhds
  rcases tendsto_atTop_atTop.mp (birkhoffMax_tendsto_top_mem_divergentSet hx') 0 with
    ⟨N, hN⟩
  exact tendsto_atTop_of_eventually_const (i₀ := N) fun i hi ↦ inf_of_le_left (hN i hi)

/-- The filter on real numbers approaching the non-positive half-line from above. -/
private abbrev nonposFilter : Filter ℝ := ⨅ ε > 0, 𝓟 (Set.Iio ε)

private lemma birkhoffAverage_tendsto_nonpos_of_not_mem_divergentSet
    (hx : x ∉ divergentSet f φ) :
    Tendsto (birkhoffAverage ℝ f φ · x) atTop nonposFilter := by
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

variable [MeasurableSpace α] (μ : Measure α)

private lemma birkhoffSum_integrable (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    Integrable (birkhoffSum f φ n) μ :=
  integrable_finsetSum _ fun i _ ↦ (hf.iterate i).integrable_comp_of_integrable hφ

private lemma birkhoffMax_integrable (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    Integrable (birkhoffMax f φ n) μ := by
  unfold birkhoffMax
  induction n with
  | zero => simpa
  | succ n hn => simpa using Integrable.sup hn (birkhoffSum_integrable μ hf hφ)

private lemma birkhoffMaxDiff_integrable (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) :
    Integrable (birkhoffMaxDiff f φ n) μ :=
  (birkhoffMax_integrable μ hf hφ).sub
    (hf.integrable_comp_of_integrable (birkhoffMax_integrable μ hf hφ))

private lemma int_birkhoffMaxDiff_in_divergentSet_tendsto (hf : MeasurePreserving f μ μ)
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

private lemma int_birkhoffMaxDiff_in_divergentSet_nonneg (hf : MeasurePreserving f μ μ)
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

private lemma int_in_divergentSet_nonneg (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    0 ≤ ∫ x in divergentSet f φ, φ x ∂μ :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds
    (int_birkhoffMaxDiff_in_divergentSet_tendsto μ hf hφ hφ')
    (fun _ ↦ int_birkhoffMaxDiff_in_divergentSet_nonneg μ hf hφ hφ')

variable [IsFiniteMeasure μ]

private lemma divergentSet_zero_meas_of_condexp_neg
    (h : ∀ᵐ x ∂μ, μ[φ | invariants f] x < 0) (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    μ (divergentSet f φ) = 0 := by
  have pos : ∀ᵐ x ∂μ.restrict (divergentSet f φ), 0 < -μ[φ | invariants f] x := by
    exact ae_restrict_of_ae (h.mono fun _ hx ↦ neg_pos.mpr hx)
  have ds_meas := divergentSet_mem_invalg hf.measurable hφ'
  by_contra hm; simp_rw [← pos_iff_ne_zero] at hm
  have : ∫ x in divergentSet f φ, φ x ∂μ < 0 := by
    rw [← setIntegral_condExp (invariants_le f) hφ ds_meas,
        ← Left.neg_pos_iff, ← integral_neg]
    apply (integral_pos_iff_support_of_nonneg_ae (ae_le_of_ae_lt pos)
      integrable_condExp.restrict.neg).mpr
    have hs : Function.support (fun x ↦ -(μ[φ | invariants f] x))
        =ᵐ[μ.restrict (divergentSet f φ)] Set.univ :=
      eventuallyEq_univ.mpr (pos.mono fun _ hx ↦ hx.ne')
    rwa [measure_congr hs, Measure.restrict_apply_univ]
  exact (not_le_of_gt this) (int_in_divergentSet_nonneg μ hf hφ hφ')

private lemma limsup_birkhoffAverage_nonpos_of_condexp_neg (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ)
    (h : ∀ᵐ x ∂μ, μ[φ | invariants f] x < 0) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f φ · x) atTop nonposFilter := by
  apply Eventually.mono _ fun _ ↦ birkhoffAverage_tendsto_nonpos_of_not_mem_divergentSet
  apply ae_iff.mpr
  simp only [not_not, Set.ofPred_mem_eq]
  exact divergentSet_zero_meas_of_condexp_neg μ h hf hφ hφ'

private theorem birkhoffErgodicTheorem_aux {ε : ℝ} (hε : 0 < ε) (hf : MeasurePreserving f μ μ)
    (hφ : Integrable φ μ) (hφ' : Measurable φ) :
    ∀ᵐ x ∂μ, Tendsto
      (birkhoffAverage ℝ f φ · x - (μ[φ | invariants f] x + ε)) atTop nonposFilter := by
  let ψ := φ - ((μ[φ | invariants f]) + fun _ ↦ ε)
  have ψ_integrable : Integrable ψ μ := hφ.sub (integrable_condExp.add (integrable_const _))
  have ψ_measurable : Measurable ψ := by
    suffices Measurable ((μ[φ | invariants f])) by measurability
    exact stronglyMeasurable_condExp.measurable.le (invariants_le f)
  have condexpψ_const : (μ[ψ | invariants f]) =ᵐ[μ] - fun _ ↦ ε := calc
    μ[ψ | invariants f]
    _ =ᵐ[μ] _ - _ := condExp_sub hφ (integrable_condExp.add (integrable_const _)) _
    _ =ᵐ[μ] _ - (_ + _) := (condExp_add integrable_condExp (integrable_const _) _).neg.add_left
    _ =ᵐ[μ] _ - (_ + _) := (condExp_condExp_of_le (le_of_eq rfl)
                            (invariants_le f)).add_right.neg.add_left
    _ = - μ[fun _ ↦ ε | invariants f] := by simp
    _ = - fun _ ↦ ε := by rw [condExp_const (invariants_le f)]
  have limsup_nonpos : ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f ψ · x) atTop nonposFilter := by
    suffices ∀ᵐ x ∂μ, μ[ψ | invariants f] x < 0 from
      limsup_birkhoffAverage_nonpos_of_condexp_neg μ hf ψ_integrable ψ_measurable this
    exact condexpψ_const.mono fun x hx ↦ by simp [hx, hε]
  refine limsup_nonpos.mono fun x hx => ?_
  suffices ∀ (n : ℕ), 0 < n →
      birkhoffAverage ℝ f ψ n x =
        birkhoffAverage ℝ f φ n x - (μ[φ | invariants f] x + ε) by
    simp only [tendsto_iInf, gt_iff_lt, tendsto_principal, Set.mem_Iio,
      eventually_atTop] at hx ⊢
    intro r hr
    rcases hx r hr with ⟨n, hn⟩
    use n + 1
    intro k hk
    rw [← this k (Nat.zero_lt_of_lt hk)]
    exact hn k (Nat.le_of_succ_le hk)
  have condexpφ_invariant : (μ[φ | invariants f]) ∘ f = (μ[φ | invariants f]) :=
    MeasurableSpace.comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable
  intro n hn
  simp [ψ, birkhoffAverage_sub, birkhoffAverage_add, birkhoffAverage_of_comp_eq ℝ
    (show _ = fun _ ↦ ε from rfl) (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn)),
    birkhoffAverage_of_comp_eq ℝ condexpφ_invariant
      (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))]

/-- The one-sided theorem for a measurable representative. -/
private theorem birkhoffErgodicTheorem (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ)
    (hφ' : Measurable φ) :
    ∀ᵐ x ∂μ,
      Tendsto (birkhoffAverage ℝ f φ · x) atTop (𝓝 (μ[φ | invariants f] x)) := by
  have : ∀ᵐ x ∂μ, ∀ (k : {k : ℕ // k > 0}),
      ∀ᶠ n in atTop,
        |birkhoffAverage ℝ f φ n x - (μ[φ | invariants f] x)| < (k : ℝ)⁻¹ := by
    apply ae_all_iff.mpr
    rintro ⟨k, hk⟩
    let δ := (k : ℝ)⁻¹/2
    have hδ : δ > 0 := by simpa [δ]
    have p₁ := birkhoffErgodicTheorem_aux μ hδ hf hφ hφ'
    have p₂ := birkhoffErgodicTheorem_aux μ hδ hf hφ.neg hφ'.neg
    have : (μ[-φ | invariants f]) =ᵐ[μ] -(μ[φ | invariants f]) := condExp_neg _ _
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

/-- The one-sided pointwise ergodic theorem for a real integrable observable on a finite
measure space. No separate measurability hypothesis is required. -/
theorem birkhoffErgodicTheorem' {Φ : α → ℝ} (hf : MeasurePreserving f μ μ)
    (hΦ : Integrable Φ μ) :
    ∀ᵐ x ∂μ,
      Tendsto (birkhoffAverage ℝ f Φ · x) atTop (𝓝 (μ[Φ | invariants f] x)) := by
  -- Take `φ` as the measurable approximation to the ae measurable `Φ`.
  let φ := hΦ.left.mk
  have hφ' : Measurable φ := hΦ.left.measurable_mk
  have hΦ' : Φ =ᵐ[μ] φ := hΦ.left.ae_eq_mk
  have hφ : Integrable φ μ := (integrable_congr hΦ.left.ae_eq_mk).mp hΦ
  have hsum := ae_all_iff.mpr <|
    hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hΦ'
  filter_upwards [birkhoffErgodicTheorem μ hf hφ hφ', condExp_congr_ae (m := invariants f) hΦ',
    hsum] with x hlim hcond havg
  simpa only [havg, hcond] using hlim

end OneSided

section Bilateral

variable [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

/-- Inversion leaves the σ-algebra of invariant sets unchanged. -/
theorem invariants_symm (e : α ≃ᵐ α) : invariants e.symm = invariants e := by
  have hle (g : α ≃ᵐ α) : invariants g ≤ invariants g.symm := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    have h := congrArg (fun t : Set α ↦ g.symm ⁻¹' t) hs.2
    simpa [← Set.preimage_comp, Function.comp_def] using h.symm
  exact le_antisymm (hle e.symm) (hle e)

/-- Both time directions converge on one conull set, to exactly the same version of the
conditional expectation. No measurability hypothesis on `φ` beyond integrability is needed. -/
theorem birkhoffAverage_bilateral (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ)
    {φ : α → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ e φ n x) atTop (𝓝 (μ[φ | invariants e] x)) ∧
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ e.symm φ n x) atTop (𝓝 (μ[φ | invariants e] x)) := by
  apply (birkhoffErgodicTheorem' μ he hφ).and
  simpa only [invariants_symm] using
    birkhoffErgodicTheorem' μ (MeasurePreserving.symm e he) hφ

/-- The two limits hold simultaneously for every observable in a countable family. -/
theorem birkhoffAverage_bilateral_countable (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ)
    {ι : Type*} [Countable ι] (φ : ι → α → ℝ) (hφ : ∀ i, Integrable (φ i) μ) :
    ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ e (φ i) n x) atTop (𝓝 (μ[φ i | invariants e] x)) ∧
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ e.symm (φ i) n x) atTop
        (𝓝 (μ[φ i | invariants e] x)) :=
  ae_all_iff.mpr fun i ↦ birkhoffAverage_bilateral μ e he (hφ i)

end Bilateral

section Signed

variable {G : Type*} [AddCommGroup G] (e : Equiv.Perm α) (φ : α → G)

/-- The signed orbit sum based at time zero. For negative times the sum has a minus sign
and starts at `e.symm x`: the terms are at times `-1, -2, …, -n`, not at time zero. -/
def signedBirkhoffSum : ℤ → α → G
  | .ofNat n => birkhoffSum e φ n
  | .negSucc n => fun x ↦ -birkhoffSum e.symm φ (n + 1) (e.symm x)

variable (x : α)

@[simp] theorem signedBirkhoffSum_natCast (n : ℕ) :
    signedBirkhoffSum e φ (n : ℤ) x = birkhoffSum e φ n x := rfl

@[simp] theorem signedBirkhoffSum_neg_natCast (n : ℕ) :
    signedBirkhoffSum e φ (-(n : ℤ)) x = -birkhoffSum e.symm φ n (e.symm x) := by
  cases n with
  | zero => change birkhoffSum e φ 0 x = -birkhoffSum e.symm φ 0 (e.symm x); simp
  | succ n => rfl

/-- The discrete derivative of the signed sum is the observable at the integer iterate. -/
theorem signedBirkhoffSum_succ_sub (k : ℤ) :
    signedBirkhoffSum e φ (k + 1) x - signedBirkhoffSum e φ k x = φ ((e ^ k) x) := by
  cases k with
  | ofNat n =>
    change birkhoffSum e φ (n + 1) x - birkhoffSum e φ n x = φ (e^[n] x)
    rw [birkhoffSum_succ, add_sub_cancel_left]
  | negSucc n =>
    cases n with
    | zero =>
      change birkhoffSum e φ 0 x - -birkhoffSum e.symm φ 1 (e.symm x) = φ (e.symm x)
      simp
    | succ n =>
      change -birkhoffSum e.symm φ (n + 1) (e.symm x) -
        -birkhoffSum e.symm φ (n + 1 + 1) (e.symm x) = _
      rw [birkhoffSum_succ _ _ (n + 1), neg_sub_neg, add_sub_cancel_left]
      rfl

/-- Exact summation over `[a,b)`, including intervals crossing time zero. -/
theorem signedBirkhoffSum_sub (a b : ℤ) (hab : a ≤ b) :
    signedBirkhoffSum e φ b x - signedBirkhoffSum e φ a x =
      ∑ k ∈ Finset.Ico a b, φ ((e ^ k) x) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  calc
    _ = ∑ k ∈ Finset.range (b - a).toNat, (signedBirkhoffSum e φ (a + ↑(k + 1)) x -
          signedBirkhoffSum e φ (a + ↑k) x) := by
      simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr hab), add_sub_cancel, Nat.cast_zero,
        add_zero] using
        (Finset.sum_range_sub (fun k : ℕ ↦ signedBirkhoffSum e φ (a + ↑k) x) (b - a).toNat).symm
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by
      simpa [add_assoc] using signedBirkhoffSum_succ_sub e φ x (a + k)

end Signed

/-- The normalized signed sum has the same slope at `+∞` and `-∞` in integer time. -/
theorem signedBirkhoffSum_slopes [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ) {φ : α → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun k : ℤ ↦ signedBirkhoffSum e.toEquiv φ k x / (k : ℝ)) atTop
        (𝓝 (μ[φ | invariants e] x)) ∧
      Tendsto (fun k : ℤ ↦ signedBirkhoffSum e.toEquiv φ k x / (k : ℝ)) atBot
        (𝓝 (μ[φ | invariants e] x)) := by
  have h := birkhoffAverage_bilateral μ e he hφ
  have hinv : (μ[φ | invariants e]) ∘ e = μ[φ | invariants e] :=
    comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable
  filter_upwards [h, (MeasurePreserving.symm e he).quasiMeasurePreserving.ae h] with x hx hx'
  have hxinv : μ[φ | invariants e] (e.symm x) = μ[φ | invariants e] x := by
    simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using
      (congrFun hinv (e.symm x)).symm
  constructor
  · rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
    change Tendsto (fun n : ℕ ↦ signedBirkhoffSum e.toEquiv φ (n : ℤ) x / ((n : ℤ) : ℝ)) _ _
    simpa [birkhoffAverage, div_eq_inv_mul] using hx.1
  · rw [← map_neg_atTop, tendsto_map'_iff, ← Nat.map_cast_int_atTop, tendsto_map'_iff]
    simpa [Function.comp_def, birkhoffAverage, div_eq_inv_mul, hxinv] using hx'.2

end Work5.Pointwise104

/-
Relevant Lean Pool upstream NOTICE (PointwiseBirkhoff), abbreviated to this component.
Lean Pool
=========

Copyright the Lean Pool contributors and the respective project authors.

Lean Pool is licensed under the Apache License, Version 2.0. See the LICENSE
file for the full license text.

Lean Pool is an aggregation of third-party Lean 4 formalizations. Each project
under LeanPool/ is the work of its original authors, who retain copyright as
recorded in the per-file headers and in LeanPool/projects.yml. This NOTICE file
records, for every pooled project, the upstream repository it was imported from
and the license under which it was originally published.

Projects originally licensed under the Apache License, Version 2.0:
  LeanPool/PointwiseBirkhoff         https://github.com/lua-vr/pointwise-birkhoff

License of the adapted PointwiseBirkhoff contributions (from /opt/lean-pool/LICENSE):

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
