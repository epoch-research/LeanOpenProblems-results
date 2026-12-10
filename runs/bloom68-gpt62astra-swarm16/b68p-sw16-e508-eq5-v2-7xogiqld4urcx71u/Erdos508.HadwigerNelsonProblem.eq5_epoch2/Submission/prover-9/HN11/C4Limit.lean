import Submission.HN.P6Aux.C4Weak
import Submission.HN.R16ExactMask

/-! # C4 at the limiting physical center

The two doublet coordinates are independent. Their weak product may therefore be tested
against the *joint*, moving plane-color mask. In contrast, the singleton rotation bound
is linear: it does not use weak product convergence along the graph of a rotation.
The color function, including its physical hue labels, is unchanged throughout.
-/

noncomputable section
namespace HN11.C4
open MeasureTheory Measure Filter Set HNProfile
open R16Mask (bit)
open HNC4Shape (Qs)
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem integrable_mass {g : X → ℝ} (hg : UnitMass μ g) : Integrable g μ :=
  .of_bound hg.meas 1 hg.bdd

omit [IsFiniteMeasure μ] in
private theorem pair_qmp {u : X → ℂ} (hu : Measurable u)
    (hac : (μ.prod μ).map (fun p : X × X => u p.1 + u p.2) ≪ volume) :
    QuasiMeasurePreserving (fun p : X × X => u p.1 + u p.2) (μ.prod μ) volume :=
  ⟨(hu.comp measurable_fst).add (hu.comp measurable_snd), hac⟩

variable {u : X → ℂ} {xn : ℕ → ℂ} {x : ℂ} {c : ℂ → Fin 5} {fifth : Fin 5}
  {a b : ℕ → X → ℝ} {α β : X → ℝ}

/-- Strong `L¹` stability of a moving physical color event sampled at the two-sum.
Only the law of the *sum* must be absolutely continuous; neither rim law needs to be. -/
theorem tendsto_sum_bit (hu : Measurable u)
    (hac : (μ.prod μ).map (fun p : X × X => u p.1 + u p.2) ≪ volume)
    (hx : Tendsto xn atTop (𝓝 x)) {s : Set ℂ} (hs : NullMeasurableSet s volume) :
    Tendsto (fun n => ∫ p, |bit s (xn n + u p.1 + u p.2) - bit s (x + u p.1 + u p.2)|
      ∂μ.prod μ) atTop (𝓝 0) := by
  simpa only [add_assoc] using R16Mask.tendsto_translated_bit (pair_qmp hu hac) hs hx

/-- The tensor weight may also vary: the right side uses the actual, fixed plane event
at the limiting center, not a limit coloring. -/
theorem tendsto_weighted_sum_bit (hu : Measurable u)
    (hac : (μ.prod μ).map (fun p : X × X => u p.1 + u p.2) ≪ volume)
    (hx : Tendsto xn atTop (𝓝 x)) {s : Set ℂ} (hs : NullMeasurableSet s volume)
    (ha : ∀ n, UnitMass μ (a n)) (hb : ∀ n, UnitMass μ (b n))
    (hα : UnitMass μ α) (hβ : UnitMass μ β) (ta : Tests μ a α) (tb : Tests μ b β) :
    Tendsto (fun n => ∫ p, (a n p.1 * b n p.2) * bit s (xn n + u p.1 + u p.2) ∂μ.prod μ)
      atTop (𝓝 (∫ p, (α p.1 * β p.2) * bit s (x + u p.1 + u p.2) ∂μ.prod μ)) := by
  have hi (z : ℂ) : Integrable (fun p : X × X => bit s (z + u p.1 + u p.2)) (μ.prod μ) := by
    have hq := R16Mask.addDisp_qmp (pair_qmp hu hac) z
    have hm : AEStronglyMeasurable (bit s) volume := aestronglyMeasurable_const.indicator₀ hs
    rw [show (fun p : X × X => bit s (z + u p.1 + u p.2)) =
      bit s ∘ (fun p => z + (u p.1 + u p.2)) by ext; simp [add_assoc]]
    exact integrable_mass ⟨hm.comp_quasiMeasurePreserving hq,
      .of_forall fun p => R16Mask.bit_bounds s _⟩
  exact (ta.prod tb ha hb hα hβ).varying (fun n => (ha n).prod (hb n)) (hi x)
    (fun n => hi (xn n)) (tendsto_sum_bit hu hac hx hs)

/-- Forced physical hue on the product of the two positive limiting profiles. In particular
`fifth` can be `σ 4` for a permutation into the actual `Fin 5` labels. No norm bound on `u`
and no pointwise convergence, even after extraction, is required. -/
theorem ae_force_sum_of_tests (hu : Measurable u)
    (hac : (μ.prod μ).map (fun p : X × X => u p.1 + u p.2) ≪ volume)
    (hx : Tendsto xn atTop (𝓝 x)) (hc : AEMeasurable c volume)
    (ha : ∀ n, UnitMass μ (a n)) (hb : ∀ n, UnitMass μ (b n))
    (hα : UnitMass μ α) (hβ : UnitMass μ β) (ta : Tests μ a α) (tb : Tests μ b β)
    (hforce : ∀ n, ∀ᵐ p ∂μ.prod μ, 0 < a n p.1 → 0 < b n p.2 →
      c (xn n + u p.1 + u p.2) = fifth) :
    ∀ᵐ p ∂μ.prod μ, 0 < α p.1 → 0 < β p.2 → c (x + u p.1 + u p.2) = fifth := by
  let bad : Set ℂ := c ⁻¹' ({fifth} : Set (Fin 5))ᶜ
  have hm : NullMeasurableSet bad volume := hc.nullMeasurable (measurableSet_singleton _).compl
  have H := R16Mask.positive_exclusion (pair_qmp hu hac) hm hx (ta.prod tb ha hb hα hβ)
    (fun n => ⟨((ha n).prod (hb n)).meas, ((ha n).prod (hb n)).range⟩)
    ⟨(hα.prod hβ).meas, (hα.prod hβ).range⟩ (fun n => ?_)
  · filter_upwards [H] with p hp
    simpa only [bad, mem_preimage, mem_compl_iff, mem_singleton_iff, not_not, add_assoc] using
      fun (h : 0 < α p.1) (k : 0 < β p.2) => hp (mul_pos h k)
  · filter_upwards [hforce n, (ha n).comp_fst.range, (hb n).comp_snd.range] with p hp A B
    intro h
    have h₀ := pos_of_mul_pos_right h A.1
    have h₁ := pos_of_mul_pos_left h B.1
    simpa only [bad, mem_preimage, mem_compl_iff, mem_singleton_iff, not_not, ← add_assoc] using
      hp h₁ h₀

/-- Concrete C4 shape adapter. Only *first-endpoint* exclusions of the original palettes
are input; the exact finite shape and tensor bridge force the fifth physical hue. -/
theorem quad_force_sum_of_tests {P : ℕ → X → Finset (Fin 5)} {σ : Equiv.Perm (Fin 5)}
    (hP : ∀ n, AEMeasurable (P n) μ) (hu : Measurable u)
    (hac : (μ.prod μ).map (fun p : X × X => u p.1 + u p.2) ≪ volume)
    (hx : Tendsto xn atTop (𝓝 x)) (hc : AEMeasurable c volume)
    (hα : UnitMass μ α) (hβ : UnitMass μ β)
    (ta : Tests μ (fun n => bit (Qs σ P 0 n)) α) (tb : Tests μ (fun n => bit (Qs σ P 1 n)) β)
    (havoid : ∀ n, ∀ᵐ p ∂μ.prod μ, c (xn n + u p.1 + u p.2) ∉ P n p.1) :
    ∀ᵐ p ∂μ.prod μ, 0 < α p.1 → 0 < β p.2 → c (x + u p.1 + u p.2) = σ 4 := by
  apply ae_force_sum_of_tests hu hac hx hc
    (fun n => HNC4Weak.unit_bit (HNC4Shape.state_null (hP n)))
    (fun n => HNC4Weak.unit_bit (HNC4Shape.state_null (hP n))) hα hβ ta tb
  intro n
  let F (p : X × X) := c (xn n + u p.1 + u p.2)
  have h : ∀ᵐ p ∂μ.prod μ, F p ∉ P n p.1 := havoid n
  have hs (p : X × X) : F p.swap = F p := by simp [F, add_right_comm]
  filter_upwards [HNC4Shape.Qs_force_fifth (σ := σ) h (HNC4Shape.avoid_snd_of_swap hs h)] with p hp
  change 0 < bit (Qs σ P 0 n) p.1 → 0 < bit (Qs σ P 1 n) p.2 → _
  intro h₁ h₂
  apply hp
  · by_contra h; simp [R16Mask.bit, h] at h₁
  · by_contra h; simp [R16Mask.bit, h] at h₂

section Linear

variable {f : ℕ → X → ℝ} {g : X → ℝ}

/-- Test against a finite absolutely continuous law using its `L¹` density. -/
theorem tendsto_integral_of_tests_ac (h : Tests μ f g) {ν : Measure X} [IsFiniteMeasure ν]
    (hac : ν ≪ μ) : Tendsto (fun n => ∫ t, f n t ∂ν) atTop (𝓝 (∫ t, g t ∂ν)) := by
  have eqn (v : X → ℝ) : (∫ t, v t * (ν.rnDeriv μ t).toReal ∂μ) = ∫ t, v t ∂ν := by
    rw [← integral_toReal_rnDeriv_mul hac]; apply integral_congr_ae
    exact ae_of_all _ fun t => mul_comm ..
  simpa only [eqn] using h _ (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ))

/-- The nonoverlap inequality survives for *any* invariant measurable map `R`, including
noninvertible maps. On every test set `s`, the rotated summand is tested against
`(μ.restrict s).map R ≪ μ`. No limiting product on the graph of `R` is used. -/
theorem ae_nonoverlap_of_tests {R : X → X} (hR : MeasurePreserving R μ μ)
    (hf : ∀ n, UnitMass μ (f n)) (hg : UnitMass μ g) (ht : Tests μ f g)
    (hd : ∀ n, ∀ᵐ t ∂μ, f n t + f n (R t) ≤ 1) : ∀ᵐ t ∂μ, g t + g (R t) ≤ 1 := by
  have hi := integrable_mass hg
  have hj := hR.integrable_comp_of_integrable hi
  apply ae_le_of_forall_setIntegral_le (hi.add hj) (integrable_const (1 : ℝ))
  intro s hs hfin
  let ν := (μ.restrict s).map R
  have ac : ν ≪ μ := (hR.quasiMeasurePreserving.mono_left absolutelyContinuous_restrict).absolutelyContinuous
  have eqn (v : X → ℝ) (hv : AEStronglyMeasurable v μ) :
      (∫ t, v t ∂ν) = ∫ t in s, v (R t) ∂μ := integral_map hR.measurable.aemeasurable (hv.mono_ac ac)
  have rot := tendsto_integral_of_tests_ac ht ac
  simp only [eqn _ (hf _).meas, eqn _ hg.meas] at rot
  erw [integral_add hi.integrableOn hj.integrableOn]
  apply le_of_tendsto ((ht.setIntegral hs hfin.ne).add rot) (.of_forall fun n => ?_)
  have h₁ := integrable_mass (hf n)
  have h₂ := hR.integrable_comp_of_integrable h₁
  erw [← integral_add h₁.integrableOn h₂.integrableOn]
  exact integral_mono_ae (h₁.add h₂).integrableOn (integrable_const 1) (ae_restrict_of_ae (hd n))

/-- A vanished profile means strong `L¹` vanishing for its original nonnegative weights,
along the entire tested sequence. Weak convergence need not be strong for a nonzero profile. -/
theorem tendsto_L1_of_zero_profile (hf : ∀ n, UnitMass μ (f n)) (ht : Tests μ f g)
    (hz : g =ᵐ[μ] 0) : Tendsto (fun n => ∫ t, |f n t| ∂μ) atTop (𝓝 0) := by
  have h := ht (fun _ => 1) (integrable_const 1)
  simp only [mul_one, integral_congr_ae hz, Pi.zero_apply, integral_zero] at h
  exact h.congr fun n => integral_congr_ae ((hf n).range.mono fun _ hp => (abs_of_nonneg hp.1).symm)

end Linear

section Holes

omit [IsFiniteMeasure μ] in
/-- Quantitative three-mask coverage, including positive hole mass at finite stages.
All three disjointness statements are only almost everywhere. -/
theorem integral_three_mask_deficit {A B C : Set X} (hM : NullMeasurableSet (A ∪ B ∪ C) μ)
    (hd : ∀ᵐ t ∂μ, (t ∈ A → t ∉ B ∪ C) ∧ (t ∈ B → t ∉ C)) :
    (∫ t, |1 - (bit A t + bit B t + bit C t)| ∂μ) = μ.real (A ∪ B ∪ C)ᶜ := by
  calc
    _ = ∫ t, bit (A ∪ B ∪ C)ᶜ t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hd] with t ht
      by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> by_cases hc : t ∈ C <;>
        simp_all [R16Mask.bit]
    _ = _ := HNC4Weak.int_bit hM.compl

/-- Approximate partition of unity for already supplied weak tests: the deficit need
only vanish in total mass. This formulation also works for fractional approximants. -/
theorem ae_total_of_vanishing_deficit {ι : Type*} [Fintype ι] {f : ι → ℕ → X → ℝ} {g : ι → X → ℝ}
    (hf : ∀ i n, UnitMass μ (f i n)) (hg : ∀ i, UnitMass μ (g i)) (ht : ∀ i, Tests μ (f i) (g i))
    (hcap : ∀ n, ∀ᵐ t ∂μ, ∑ i, f i n t ≤ 1)
    (he : Tendsto (fun n => ∫ t, 1 - ∑ i, f i n t ∂μ) atTop (𝓝 0)) :
    ∀ᵐ t ∂μ, ∑ i, g i t = 1 := by
  classical
  have hi i : Integrable (g i) μ := integrable_mass (hg i)
  have hin i n : Integrable (f i n) μ := integrable_mass (hf i n)
  have hs (s : Set X) (hsm : MeasurableSet s) :
      Tendsto (fun n => ∫ t in s, ∑ i, f i n t ∂μ) atTop (𝓝 (∫ t in s, ∑ i, g i t ∂μ)) := by
    simp only [integral_finsetSum _ (fun i _ => (hi i).integrableOn),
      integral_finsetSum _ (fun i _ => (hin i _).integrableOn)]
    exact tendsto_finsetSum Finset.univ (fun i _ => (ht i).setIntegral hsm (measure_ne_top μ s))
  have hfi n := integrable_finsetSum Finset.univ (fun i _ => hin i n)
  have hgi := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hle : (fun t => ∑ i, g i t) ≤ᵐ[μ] fun _ => (1 : ℝ) :=
    ae_le_of_forall_setIntegral_le hgi (integrable_const 1) fun s hsm _ => le_of_tendsto (hs s hsm)
      (.of_forall fun n => integral_mono_ae (hfi n).integrableOn (integrable_const 1)
        (ae_restrict_of_ae (hcap n)))
  apply (integral_eq_iff_of_ae_le hgi (integrable_const 1) hle).mp
  have hm := hs univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hm
  simp only [integral_sub (integrable_const 1) (hfi _)] at he
  have h := tendsto_nhds_unique ((tendsto_const_nhds (x := ∫ _, (1 : ℝ) ∂μ)).sub hm) he
  exact (sub_eq_zero.mp h).symm

/-- Exact accounting at *each* scale. Uncovered after dropping `B` = uncovered before
plus the integral of the dropped mask. No rate or finite-stage coverage assumption. -/
theorem uncovered_eq_add_integral {A B C : Set X} (hB : NullMeasurableSet B μ)
    (hd : Disjoint B (A ∪ C)) :
    μ.real (A ∪ C)ᶜ = μ.real (A ∪ B ∪ C)ᶜ + ∫ t, bit B t ∂μ := by
  have eqn : (A ∪ C)ᶜ = (A ∪ B ∪ C)ᶜ ∪ B := by
    ext t
    have hb : t ∈ B → t ∉ A ∪ C := fun h => Set.disjoint_left.mp hd h
    simp only [mem_compl_iff, mem_union] at *
    tauto
  have hd' : Disjoint (A ∪ B ∪ C)ᶜ B :=
    Set.disjoint_left.mpr fun _ h h' => h (Or.inl (Or.inr h'))
  rw [eqn, measureReal_union₀ hB hd'.aedisjoint]
  exact congrArg (μ.real (A ∪ B ∪ C)ᶜ + ·) (HNC4Weak.int_bit hB).symm

/-- Thus the limiting *uncovered mass* of the two retained sets is exactly the dropped
profile's integral when the three-set holes vanish (not just an upper bound). -/
theorem tendsto_uncovered_pair {A B C : ℕ → Set X} {g : X → ℝ}
    (hB : ∀ n, NullMeasurableSet (B n) μ) (hd : ∀ n, Disjoint (B n) (A n ∪ C n))
    (he : Tendsto (fun n => μ.real (A n ∪ B n ∪ C n)ᶜ) atTop (𝓝 0))
    (ht : Tests μ (fun n => bit (B n)) g) :
    Tendsto (fun n => μ.real (A n ∪ C n)ᶜ) atTop (𝓝 (∫ t, g t ∂μ)) := by
  have h := ht (fun _ => 1) (integrable_const 1)
  simp only [mul_one] at h
  simpa only [zero_add, ← uncovered_eq_add_integral (hB _) (hd _)] using he.add h

end Holes

section Shape

variable {P : ℕ → X → Finset (Fin 5)} {σ : Equiv.Perm (Fin 5)} {R : X → X}

/-- One extraction from the physical quadruple shape. The resulting `L.total` is the
full three-weight partition, including when no approximant covers the entire parameter
space. Both further conclusions refer to exactly these weights and this center. -/
theorem exists_quad_limit [IsSeparable μ] (hP : ∀ n, AEMeasurable (P n) μ)
    (he : Tendsto (fun n => μ.real (HNShape.errors .quad σ (P n))) atTop (𝓝 0))
    (hu : Measurable u) (hac : (μ.prod μ).map (fun p : X × X => u p.1 + u p.2) ≪ volume)
    (hR : MeasurePreserving R μ μ) (hrot : ∀ n, ∀ᵐ t ∂μ, Disjoint (P n t) (P n (R t)))
    (hx : Tendsto xn atTop (𝓝 x)) (hc : AEMeasurable c volume)
    (havoid : ∀ n, ∀ᵐ p ∂μ.prod μ, c (xn n + u p.1 + u p.2) ∉ P n p.1) :
    ∃ φ w, HNC4Weak.Limit μ (Qs σ P) φ w ∧ (∀ᵐ t ∂μ, w 2 t + w 2 (R t) ≤ 1) ∧
      ∀ᵐ p ∂μ.prod μ, 0 < w 0 p.1 → 0 < w 1 p.2 → c (x + u p.1 + u p.2) = σ 4 := by
  have D := HNC4Shape.quad_partition hP he
  obtain ⟨φ, w, L⟩ := HNC4Weak.exists_limit D
  refine ⟨φ, w, L, ?_, quad_force_sum_of_tests (P := P ∘ φ) (fun n => hP _) hu hac
    (hx.comp L.strict.tendsto_atTop) hc (L.mass 0) (L.mass 1) (L.tests 0) (L.tests 1)
    (fun n => havoid _)⟩
  apply ae_nonoverlap_of_tests hR (fun n => HNC4Weak.unit_bit (D.nullMeasurable 2 (φ n)))
    (L.mass 2) (L.tests 2)
  intro n
  filter_upwards [HNC4Shape.Qs_rotate (σ := σ) 2 (hrot (φ n))] with t ht
  by_cases h : t ∈ Qs σ P 2 (φ n)
  · simp [HNC4Weak.bit, h, ht h]
  · simpa [HNC4Weak.bit, R16Mask.bit, h] using (R16Mask.bit_bounds (Qs σ P 2 (φ n)) (R t)).2

omit [IsFiniteMeasure μ] in
private theorem null_pos_of_zero {g : X → ℝ} (hz : g =ᵐ[μ] 0) : μ {t | 0 < g t} = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr (hz.mono fun _ h => by simp [h])

/-- One fixed pair of physical hues hits the *original*, not the trimmed, palettes along
the same tested subsequence. This is the hole premise of the radian `binary_of_hit` API. -/
theorem quad_binary_hits {φ w} (L : HNC4Weak.Limit μ (Qs σ P) φ w)
    (D : HNC4Shape.Partition μ (Qs σ P)) (hz : w 0 =ᵐ[μ] 0 ∨ w 1 =ᵐ[μ] 0) :
    ∃ j : Fin 2, Function.Injective (HNC4Shape.keepHue σ j) ∧
      Tendsto (fun n => μ.real (Qs σ P j.castSucc (φ n) ∪ Qs σ P 2 (φ n))ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => μ.real {t | HNC4Shape.keepHue σ j false ∉ P (φ n) t ∧
        HNC4Shape.keepHue σ j true ∉ P (φ n) t}) atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := L.keep D (hz.imp null_pos_of_zero null_pos_of_zero)
  exact ⟨j, HNC4Shape.keepHue_injective _ _, hj, HNC4Shape.keep_hits (P := P ∘ φ) j hj⟩

end Shape
end HN11.C4
