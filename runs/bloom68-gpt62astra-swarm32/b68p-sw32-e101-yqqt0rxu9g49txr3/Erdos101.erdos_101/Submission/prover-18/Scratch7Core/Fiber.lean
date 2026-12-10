import Submission.Scratch7Birkhoff.API
import Mathlib

/-!
# High-rate core with separate line and event Palm spaces

The measure `ν` counts event flags. Its `i`-th label is read in a different
space `X i` carrying a finite flag measure `μ i` and a return map `T i`.
The sole geometric transport input is an integral identity on invariant sets
(`IntensityLink.transport`). Neither the masses of the individual measures nor
any pair of return maps must agree. The pruning itself does not need ergodicity.
-/

open Set Filter MeasureTheory LeanPool.PointwiseBirkhoff Scratch7Birkhoff
open scoped BigOperators Topology

namespace Erdos101.FiberRate

variable {I Z : Type*} {X : I → Type*} [MeasurableSpace Z] [∀ i, MeasurableSpace (X i)]

/-- The shared event space and its `i`-th label-reading clock are linked
by a count observable. Transport on invariant `B` suffices. -/
structure IntensityLink (ν : Measure Z) (μ : (i : I) → Measure (X i))
    (T : (i : I) → X i → X i) (π : (i : I) → Z → X i) where
  proj_measurable : ∀ i, Measurable (π i)
  count : (i : I) → Set Z → X i → ℝ
  integrable_count : ∀ i {F : Set Z}, MeasurableSet F → Integrable (count i F) (μ i)
  transport : ∀ i {F : Set Z} {B : Set (X i)}, MeasurableSet F → MeasurableSet B →
    T i ⁻¹' B = B → ∫ x in B, count i F x ∂(μ i) = ν.real (F ∩ π i ⁻¹' B)

variable {ν : Measure Z} {μ : (i : I) → Measure (X i)}
  {T : (i : I) → X i → X i} {π : (i : I) → Z → X i}

namespace IntensityLink
variable (C : IntensityLink ν μ T π)

noncomputable def freq (i : I) (F : Set Z) : X i → ℝ :=
  invCondexp (μ i) (T i) (C.count i F)

theorem measurable_freq (i : I) (E : Set Z) : Measurable (C.freq i E) :=
  invCondexp_measurable

theorem freq_apply (i : I) (E : Set Z) (x : X i) : C.freq i E (T i x) = C.freq i E x :=
  congrFun invCondexp_comp x

theorem setIntegral_freq [∀ i, IsFiniteMeasure (μ i)] (i : I) {F : Set Z} {B : Set (X i)}
    (hF : MeasurableSet F) (hB : MeasurableSet B) (hBi : T i ⁻¹' B = B) :
    ∫ x in B, C.freq i F x ∂(μ i) = ν.real (F ∩ π i ⁻¹' B) := by
  exact (setIntegral_invCondexp (C.integrable_count i hF) hB hBi).trans
    (C.transport i hF hB hBi)

private theorem antitone_limit [IsFiniteMeasure ν] (a : ℕ → Set Z)
    (ha : ∀ n, MeasurableSet (a n)) (hm : Antitone a) :
    Tendsto (fun n => ν.real (a n)) atTop (𝓝 (ν.real (⋂ n, a n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iInter_atTop
    (μ := ν) (fun n => (ha n).nullMeasurableSet) hm ⟨0, measure_ne_top ν _⟩)

/-- Events all of whose label flags survive. -/
def surviving (E : Set Z) (a : (i : I) → Set (X i)) : Set Z :=
  E ∩ ⋂ i, π i ⁻¹' a i

private noncomputable def rounds (E : Set Z) (c : ℝ) : ℕ → (i : I) → Set (X i)
  | 0, _ => univ
  | n+1, i => rounds E c n i ∩ {x | c ≤ C.freq i (surviving (π := π) E (rounds E c n)) x}

/-- Remove, with a line-mass budget, the invariant portions of all clock
spaces on which there are too few surviving events. The final set is given
*exactly* as the events with all their `π i` flags in the retained sets `a i`.
The strict slack `d < c` allows one threshold `d` for all slots. -/
theorem prune [Fintype I] [IsFiniteMeasure ν] [∀ i, IsFiniteMeasure (μ i)] {E : Set Z}
    (hE : MeasurableSet E) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (F : Set Z) (a : (i : I) → Set (X i)),
      F = surviving (π := π) E a ∧ MeasurableSet F ∧
      ν.real E - c * ∑ i, (μ i).real univ ≤ ν.real F ∧
      (∀ i, MeasurableSet (a i) ∧ T i ⁻¹' a i = a i) ∧
      ∀ i (d : ℝ), d < c → ∀ᵐ x ∂(μ i), x ∈ a i → d ≤ C.freq i F x := by
  classical
  let A := C.rounds E c
  let H : ℕ → Set Z := fun n => surviving (π := π) E (A n)
  have a0 (i : I) : A 0 i = univ := rfl
  have aS (n : ℕ) (i : I) : A (n+1) i = A n i ∩ {x | c ≤ C.freq i (H n) x} := rfl
  have h0 : H 0 = E := by simp [H, surviving, a0]
  have am (n : ℕ) (i : I) : MeasurableSet (A n i) := by
    induction n with
    | zero => exact MeasurableSet.univ
    | succ n ih =>
      exact ih.inter (measurableSet_le measurable_const (C.measurable_freq ..))
  have ai (n : ℕ) (i : I) : T i ⁻¹' A n i = A n i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [aS, preimage_inter, ih]
      congr 1
      ext x
      exact iff_of_eq (congrArg (c ≤ ·) (C.freq_apply ..))
  have hm (n : ℕ) : MeasurableSet (H n) :=
    hE.inter (MeasurableSet.iInter (fun i => (am n i).preimage (C.proj_measurable i)))
  have hn (i : I) : Antitone (fun n => A n i) :=
    antitone_nat_of_succ_le (fun n => inter_subset_left)
  have Hn : Antitone H := by
    intro n m hnm x hx
    refine ⟨hx.1, mem_iInter.mpr fun i => hn i hnm (mem_iInter.mp hx.2 i)⟩
  let D (n : ℕ) (i : I) := A n i \ A (n+1) i
  have dm (n : ℕ) (i : I) : MeasurableSet (D n i) := (am ..).diff (am ..)
  have di (n : ℕ) (i : I) : T i ⁻¹' D n i = D n i := by simp only [D, preimage_sdiff, ai]
  have cost (n : ℕ) (i : I) : ν.real (H n ∩ π i ⁻¹' D n i) ≤ c * (μ i).real (D n i) := by
    rw [← C.setIntegral_freq i (hm n) (dm n i) (di n i)]
    have h := setIntegral_mono_on (μ := μ i) (s := D n i)
      (f := C.freq i (H n)) (g := fun _ => c)
      invCondexp_integrable.integrableOn (integrable_const c).integrableOn (dm n i) (by
        intro x hx
        have he : ¬ c ≤ C.freq i (H n) x := fun h => hx.2 ⟨hx.1,h⟩
        exact (lt_of_not_ge he).le)
    simpa only [setIntegral_const, smul_eq_mul, mul_comm c] using h
  have spread (n : ℕ) : H n \ H (n+1) ⊆ ⋃ i, H n ∩ π i ⁻¹' D n i := by
    intro x hx
    by_contra h
    apply hx.2
    refine ⟨hx.1.1, mem_iInter.mpr ?_⟩
    intro i
    by_contra hi
    exact h (mem_iUnion.mpr ⟨i, ⟨hx.1,⟨mem_iInter.mp hx.1.2 i,hi⟩⟩⟩)
  have drop (n : ℕ) : ν.real (H n) - ν.real (H (n+1)) ≤
      c * ((∑ i, (μ i).real (A n i)) - ∑ i, (μ i).real (A (n+1) i)) := calc
    _ = ν.real (H n \ H (n+1)) := (measureReal_sdiff (Hn (Nat.le_succ _)) (hm _)).symm
    _ ≤ ν.real (⋃ i, H n ∩ π i ⁻¹' D n i) := measureReal_mono (spread n)
    _ ≤ ∑ i, ν.real (H n ∩ π i ⁻¹' D n i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, c * (μ i).real (D n i) := Finset.sum_le_sum fun i _ => cost n i
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => measureReal_sdiff (hn i (Nat.le_succ n)) (am _ _) (measure_ne_top (μ i) _)
  have budget (n : ℕ) : ν.real E - c * ((∑ i, (μ i).real univ) - ∑ i, (μ i).real (A n i)) ≤ ν.real (H n) := by
    induction n with
    | zero => simp [a0,h0]
    | succ n ih => linarith [drop n]
  let F := ⋂ n, H n
  let A' (i : I) := ⋂ n, A n i
  have Fm : MeasurableSet F := MeasurableSet.iInter hm
  have A'm (i : I) : MeasurableSet (A' i) := MeasurableSet.iInter (fun n => am n i)
  have A'i (i : I) : T i ⁻¹' A' i = A' i := by simp only [A', preimage_iInter, ai]
  refine ⟨F,A',?_,Fm,?_,fun i => ⟨A'm i, A'i i⟩,?_⟩
  · ext x
    constructor
    · intro hx
      exact ⟨(mem_iInter.mp hx 0).1,mem_iInter.mpr fun i => mem_iInter.mpr fun n =>
        mem_iInter.mp (mem_iInter.mp hx n).2 i⟩
    · intro hx
      exact mem_iInter.mpr fun n => ⟨hx.1,mem_iInter.mpr fun i =>
        mem_iInter.mp (mem_iInter.mp hx.2 i) n⟩
  · refine ge_of_tendsto' (antitone_limit H hm Hn) fun n => ?_
    apply le_trans _ (budget n)
    have hsum : 0 ≤ ∑ i, (μ i).real (A n i) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
    nlinarith [mul_nonneg hc hsum]
  · intro i d hd
    let B := A' i ∩ {x | C.freq i F x < d}
    have bm : MeasurableSet B := (A'm i).inter
      (measurableSet_lt (C.measurable_freq ..) measurable_const)
    have bi : T i ⁻¹' B = B := by
      simp only [B, preimage_inter, A'i]
      congr 1
      ext x
      exact iff_of_eq (congrArg (· < d) (C.freq_apply ..))
    have small : ν.real (F ∩ π i ⁻¹' B) ≤ d * (μ i).real B := by
      rw [← C.setIntegral_freq i Fm bm bi]
      simpa only [setIntegral_const, smul_eq_mul, mul_comm d] using
        setIntegral_mono_on (μ := μ i) (s := B) (f := C.freq i F) (g := fun _ => d)
          invCondexp_integrable.integrableOn (integrable_const d).integrableOn bm (fun x hx => hx.2.le)
    have big (n : ℕ) : c * (μ i).real B ≤ ν.real (H n ∩ π i ⁻¹' B) := by
      rw [← C.setIntegral_freq i (hm n) bm bi]
      simpa only [setIntegral_const, smul_eq_mul, mul_comm c] using
        setIntegral_mono_on (μ := μ i) (s := B) (f := fun _ => c) (g := C.freq i (H n))
          (integrable_const c).integrableOn invCondexp_integrable.integrableOn bm
          (fun x hx => (show x ∈ A (n+1) i from mem_iInter.mp hx.1 (n+1)).2)
    have eq : F ∩ π i ⁻¹' B = ⋂ n, H n ∩ π i ⁻¹' B := by
      ext x
      simp only [F, mem_inter_iff, mem_iInter]
      exact ⟨fun h n => ⟨h.1 n,h.2⟩, fun h => ⟨fun n => (h n).1, (h 0).2⟩⟩
    have lower : c * (μ i).real B ≤ ν.real (F ∩ π i ⁻¹' B) := by
      rw [eq]
      exact ge_of_tendsto' (antitone_limit _ (fun n => (hm n).inter (bm.preimage (C.proj_measurable i)))
        (fun n m h => inter_subset_inter_left _ (Hn h))) big
    have bz : μ i B = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top (μ i) B)).mp
      apply le_antisymm _ measureReal_nonneg
      by_contra! hp
      linarith [mul_pos (sub_pos.mpr hd) hp]
    rw [ae_iff]
    apply measure_mono_null _ bz
    intro x hx
    simp only [mem_ofPred_eq, Classical.not_imp, not_le] at hx
    exact hx

end IntensityLink

/-- Two-sided Birkhoff for unnormalized finite Palm measures, including the zero
measure. The conditional mean representative uses the original measure. -/
theorem finite_two_sided {Y : Type*} [sY : MeasurableSpace Y] {ξ : Measure Y}
    [IsFiniteMeasure ξ] (e : Y ≃ᵐ Y) (he : MeasurePreserving e ξ ξ) {f : Y → ℝ}
    (hf : Integrable f ξ) :
    ∀ᵐ x ∂ξ, Tendsto (fun n => birkhoffAverage ℝ e f n x) atTop (𝓝 (invCondexp ξ e f x)) ∧
      Tendsto (fun n => birkhoffAverage ℝ e.symm f n x) atTop (𝓝 (invCondexp ξ e f x)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  open scoped ENNReal in
  let c : ℝ≥0∞ := (ξ univ)⁻¹
  have hz : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top ξ _)
  have ht : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr hξ)
  let ξ' := c • ξ
  have : IsProbabilityMeasure ξ' := ⟨ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hξ) (measure_ne_top ξ _)⟩
  have he' : MeasurePreserving e ξ' ξ' := ⟨he.measurable, by simp only [ξ', Measure.map_smul, he.map_eq]⟩
  have hf' : Integrable f ξ' := (integrable_smul_measure hz ht).mpr hf
  have h' : ∀ᵐ x ∂ξ, Tendsto (fun n => birkhoffAverage ℝ e f n x) atTop (𝓝 (invCondexp ξ' e f x)) ∧
      Tendsto (fun n => birkhoffAverage ℝ e.symm f n x) atTop (𝓝 (invCondexp ξ' e f x)) :=
    (Measure.ae_ennreal_smul_measure_iff hz).mp (birkhoff_two_sided e he' hf')
  have heq : invCondexp ξ' e f =ᵐ[ξ] invCondexp ξ e f := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le _) hf
    · intro s _ _
      exact ((integrable_smul_measure hz ht).mp (invCondexp_integrable (μ := ξ') (T := e) (f := f))).integrableOn
    · intro s hs _
      have hk := setIntegral_invCondexp hf' hs.1 hs.2
      rw [show ξ' = c • ξ from rfl, Measure.restrict_smul, integral_smul_measure,
        integral_smul_measure] at hk
      exact mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hz,ht⟩) hk
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  filter_upwards [h',heq] with x hx h
  rwa [←h]

/-- Final unnormalized finite-measure core, with uniform positive rate for
a.e. retained line label in all four (or finitely many) fibers. -/
theorem positive_core [Fintype I] [IsFiniteMeasure ν] [∀ i, IsFiniteMeasure (μ i)]
    (e : (i : I) → X i ≃ᵐ X i) (he : ∀ i, MeasurePreserving (e i) (μ i) (μ i))
    (C : IntensityLink ν μ (fun i => (e i : X i → X i)) π)
    {E : Set Z} (hE : MeasurableSet E) (hpos : 0 < ν.real E) :
    ∃ (F : Set Z) (a : (i : I) → Set (X i)) (c : ℝ),
      0 < c ∧ F = IntensityLink.surviving (π := π) E a ∧ MeasurableSet F ∧
      ν.real E / 2 ≤ ν.real F ∧
      (∀ i, MeasurableSet (a i) ∧ (e i) ⁻¹' a i = a i) ∧
      ∀ i, ∀ᵐ x ∂(μ i), x ∈ a i →
        c ≤ C.freq i F x ∧
        Tendsto (fun n => birkhoffAverage ℝ (e i) (C.count i F) n x) atTop (𝓝 (C.freq i F x)) ∧
        Tendsto (fun n => birkhoffAverage ℝ (e i).symm (C.count i F) n x) atTop (𝓝 (C.freq i F x)) := by
  let M := ∑ i, (μ i).real univ
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  let c := ν.real E / (2 * (M + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have cq : c * (2 * (M + 1)) = ν.real E := by dsimp [c]; field_simp
  obtain ⟨F, a, eq, fm, hm, am, hr⟩ := C.prune hE c hc.le
  change ν.real E - c * M ≤ ν.real F at hm
  refine ⟨F,a,c/2,half_pos hc,eq,fm,by linarith,am,?_⟩
  intro i
  filter_upwards [hr i (c/2) (half_lt_self hc), finite_two_sided (e i) (he i) (C.integrable_count i fm)] with x hx hy ha
  exact ⟨hx ha,hy⟩

end Erdos101.FiberRate
