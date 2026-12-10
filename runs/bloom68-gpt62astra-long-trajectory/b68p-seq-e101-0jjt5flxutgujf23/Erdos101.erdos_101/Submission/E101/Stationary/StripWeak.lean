import Submission.E101.Stationary.StripLocal

/-!
# Weak local convergence along one deterministic sequence

Only in this file do we put a topology on the marks. For second-countable
marks with measurable opens, half-open rational height intervals times
finite intersections of countable basis sets form a countable determining
family on each finite window. This avoids any separability assumption on
the space of *bounded continuous functions* with its uniform norm, or any
compactness/tail moment assumption on the marks.
-/

namespace E101.Stationary
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

section Criterion
variable {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]

private def markCut (F : Finset (countableBasis A)) : Set A := ⋂ u ∈ F, (u : Set A)

private theorem isOpen_markCut (F : Finset (countableBasis A)) : IsOpen (markCut F) :=
  isOpen_biInter_finset fun u _ => isOpen_of_mem_countableBasis u.property

private theorem pi_markCut : IsPiSystem (range (markCut (A := A))) := by
  classical
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
  refine ⟨F ∪ G, ?_⟩
  ext z; simp only [markCut, mem_iInter, Finset.mem_union, mem_inter_iff]; grind

variable [MeasurableSpace A] [OpensMeasurableSpace A]

/-- A finite-measure rectangle criterion, including the case of a zero
limit. In the positive case we apply Mathlib's probability π-system
criterion only *after* proving convergence of the total masses. -/
private theorem weak_of_rects {M : ℕ → FiniteMeasure (ℝ × A)} {m : FiniteMeasure (ℝ × A)}
    (hmass : Tendsto (fun n => (M n : Measure (ℝ × A)).real univ) atTop (𝓝 ((m : Measure (ℝ × A)).real univ)))
    (hrect : ∀ (q r : ℚ) (F : Finset (countableBasis A)), Tendsto
      (fun n => (M n : Measure (ℝ × A)).real (Ico (q:ℝ) (r:ℝ) ×ˢ markCut F)) atTop
      (𝓝 ((m : Measure (ℝ × A)).real (Ico (q:ℝ) (r:ℝ) ×ˢ markCut F)))) : Tendsto M atTop (𝓝 m) := by
  have hm : Tendsto (fun n => (M n).mass) atTop (𝓝 m.mass) := NNReal.tendsto_coe.mp hmass
  rcases eq_or_ne m 0 with rfl | hn
  · exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  have hn' := m.mass_nonzero_iff.mpr hn
  have : Nonempty (ℝ × A) := ⟨(nonempty_of_measure_ne_zero ((m.null_iff_toMeasure_null univ).not.mp hn')).choose⟩
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto hn).mp ⟨?_, hm⟩
  apply ((isPiSystem_Ico ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)).prod pi_markCut).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨_, ⟨q,r,_,rfl⟩, _, ⟨F,rfl⟩, rfl⟩
    exact measurableSet_Ico.prod (isOpen_markCut F).measurableSet
  · rintro U hU ⟨x,z⟩ hxz
    obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hxz)
    obtain ⟨c,d,hx,hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    obtain ⟨q,hcq,hqx⟩ := exists_rat_btwn hx.1
    obtain ⟨r,hxr,hrd⟩ := exists_rat_btwn hx.2
    obtain ⟨B,hB,hz,hBt⟩ := (isBasis_countableBasis A).mem_nhds_iff.mp ht
    have hcut : markCut ({⟨B,hB⟩} : Finset (countableBasis A)) = B := by simp [markCut]
    refine ⟨Ico (q:ℝ) (r:ℝ) ×ˢ B, ⟨_, ⟨q,r,hqx.trans hxr,rfl⟩, _, ⟨_,hcut⟩, rfl⟩,
      prod_mem_nhds (mem_of_superset (Ioo_mem_nhds hqx hxr) Ioo_subset_Ico_self) ((isOpen_of_mem_countableBasis hB).mem_nhds hz), ?_⟩
    exact (prod_mono (fun y hy => hcd ⟨hcq.trans_le hy.1, hy.2.trans hrd⟩) hBt).trans hst
  · rintro _ ⟨_, ⟨q,r,_,rfl⟩, _, ⟨F,rfl⟩, rfl⟩
    rw [m.normalize_eq_of_nonzero hn]
    have ht := (hm.inv₀ hn').mul (NNReal.tendsto_coe.mp (hrect q r F))
    refine ht.congr' ?_
    filter_upwards [hm.eventually_ne hn'] with n hmn
    exact ((M n).normalize_eq_of_nonzero ((M n).mass_nonzero_iff.mp hmn) _).symm

end Criterion

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

private theorem real_restrict_rect (m : Measure (ℝ × A)) {s : Set A} (hs : MeasurableSet s) (a b c d : ℝ) :
    (m.restrict (offsetSlab a b)).real (Ico c d ×ˢ s) = m.real (Ico (max c a) (min d b) ×ˢ s) := by
  rw [measureReal_restrict_apply (measurableSet_Ico.prod hs),
    show offsetSlab a b = Ico a b ×ˢ (univ : Set A) from prod_univ.symm, prod_inter_prod, Ico_inter_Ico, inter_univ]

private theorem Ico_max_right (a b : ℝ) : Ico a (max a b) = Ico a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
  · simp [max_eq_left h, Ico_eq_empty (not_lt.mpr h)]

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

namespace IsStripKernel
variable (K : IsStripKernel μ ν v)
include K

theorem limit_finite (a b : ℝ) : stripLimitMeasure μ ν (offsetSlab a b) < ∞ := by
  let _ := K.finite_markMarginal
  rw [stripLimitMeasure, show offsetSlab a b = Ico a b ×ˢ (univ : Set A) from prod_univ.symm, Measure.prod_prod, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
  [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
  (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include h

/-- Local weak convergence of the *finite restrictions*, expressed by all
bounded continuous tests on the product. One subsequence for all prescribed
windows; no common-null-set issue involving uncountably many functions. -/
theorem exists_localWeak_subseq {J : Type*} [Countable J] (a b : J → ℝ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ j, ∀ f : (ℝ × A) →ᵇ ℝ,
      Tendsto (fun n => ∫ p in offsetSlab (a j) (b j), f p ∂empiricalOffset (ν x) (R (k n))) atTop
        (𝓝 (∫ p in offsetSlab (a j) (b j), f p ∂stripLimitMeasure μ ν)) := by
  let I := J × ℚ × ℚ × Finset (countableBasis A)
  let lo (i : I) := max (i.2.1 : ℝ) (a i.1)
  let hi (i : I) := min (i.2.2.1 : ℝ) (b i.1)
  let s (i : I) := markCut i.2.2.2
  obtain ⟨k, hk, he⟩ := K.exists_empiricalOffset_rect_subseq h s (fun i => (isOpen_markCut _).measurableSet)
    (a := lo) (b := fun i => max (lo i) (hi i)) (fun _ => le_max_left ..) hR
  simp only [Ico_max_right] at he
  refine ⟨k, hk, ?_⟩
  filter_upwards [he, K.ae_locallyFinite] with x hx hfin j
  let E n := empiricalOffset (ν x) (R (k n))
  let L := stripLimitMeasure μ ν
  let M n : FiniteMeasure (ℝ × A) := ⟨(E n).restrict (offsetSlab (a j) (b j)),
    isFiniteMeasure_restrict.mpr (empiricalOffset_finite hfin _ _ _).ne⟩
  let m : FiniteMeasure (ℝ × A) := ⟨L.restrict (offsetSlab (a j) (b j)), isFiniteMeasure_restrict.mpr (K.limit_finite _ _).ne⟩
  apply (FiniteMeasure.tendsto_iff_forall_integral_tendsto (μs := M) (μ := m)).mp
  apply weak_of_rects
  · obtain ⟨q,hq⟩ := exists_rat_lt (a j)
    obtain ⟨r,hr⟩ := exists_rat_gt (b j)
    have hh := hx (j,q,r,∅)
    simpa only [M, m, FiniteMeasure.toMeasure_mk, measureReal_restrict_apply_univ, lo, hi, s, max_eq_right hq.le,
      min_eq_right hr.le, markCut, Finset.notMem_empty, iInter_false, iInter_univ, prod_univ, offsetSlab, E, L] using hh
  · intro q r F
    simpa only [M, m, FiniteMeasure.toMeasure_mk, real_restrict_rect _ (isOpen_markCut F).measurableSet] using hx (j,q,r,F)

/-- In particular the same sample subsequence works for **every** bounded
continuous test supported in some bounded height strip (marks need not have
compact support). This gives the usual compactly supported local tests too. -/
theorem exists_heightSupported_subseq {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ f : (ℝ × A) →ᵇ ℝ,
      (∃ B : ℝ, ∀ p, B ≤ |p.1| → f p = 0) →
      Tendsto (fun n => ∫ p, f p ∂empiricalOffset (ν x) (R (k n))) atTop (𝓝 (∫ p, f p ∂stripLimitMeasure μ ν)) := by
  obtain ⟨k,hk,he⟩ := K.exists_localWeak_subseq h (fun n : ℕ => -(n:ℝ)) (fun n : ℕ => (n:ℝ)) hR
  refine ⟨k, hk, he.mono fun x hx f ⟨B,hB⟩ => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt B
  have hz (p : ℝ × A) (hp : p ∉ offsetSlab (-(N:ℝ)) N) : f p = 0 := by
    apply hB; change ¬ (-(N:ℝ) ≤ p.1 ∧ p.1 < N) at hp
    by_contra! h₀; exact hp ⟨by linarith [neg_le_abs p.1], by linarith [le_abs_self p.1]⟩
  simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero hz] using hx N f

end IsStripKernel
end
end E101.Stationary
