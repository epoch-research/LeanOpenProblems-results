import Submission.HN.P6Aux.ProfileProducts
import Submission.HN.P6Aux.C4Shape

/-! Limit of the three angular mask types for the quadrilateral branch. -/
noncomputable section
namespace HNC4Weak
open Set MeasureTheory Filter HNProfile
open scoped Topology ENNReal
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Indicator weight as a real function. -/
def bit (s : Set α) := s.indicator (fun _ : α ↦ (1:ℝ))

omit [IsFiniteMeasure μ] in
theorem unit_bit {s : Set α} (h : NullMeasurableSet s μ) : UnitMass μ (bit s) :=
  ⟨aestronglyMeasurable_const.indicator₀ h, .of_forall fun x ↦ by by_cases hx : x∈s <;> simp [bit,hx]⟩

omit [IsFiniteMeasure μ] in
theorem int_bit {s : Set α} (hs : NullMeasurableSet s μ) : ∫x, bit s x ∂μ = μ.real s := by
  simp [bit,integral_indicator₀ hs]

variable [Fintype ι] {A : ι → ℕ → Set α}

omit [MeasurableSpace α] in
private lemma sum_bits {B : ι → Set α} (hd : Pairwise fun i j ↦ Disjoint (B i) (B j)) (x : α) :
    ∑ i, bit (B i) x = bit (⋃ i, B i) x := by
  classical
  by_cases hx : x ∈ ⋃ i, B i
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [Finset.sum_eq_single j]; simp [bit,hj,hx]
    · intro i _ hij; simp [bit, Set.disjoint_left.mp (hd hij.symm) hj]
    · simp
  · have hy : ∀ i, x ∉ B i := fun i hi ↦ hx (mem_iUnion_of_mem i hi)
    simp [bit,hx,hy]

/-- Pointwise bounds and Borel measurability of the chosen representatives. -/
structure Limit (μ : Measure α) (A : ι → ℕ → Set α) (φ : ℕ → ℕ) (w : ι → α → ℝ) : Prop where
  strict : StrictMono φ
  meas : ∀ i, Measurable (w i)
  range : ∀ i x, w i x ∈ Icc 0 1
  tests : ∀ i, Tests μ (fun n ↦ bit (A i (φ n))) (w i)
  total : ∀ᵐ x ∂μ, ∑ i, w i x = 1

omit [IsFiniteMeasure μ] in
theorem Limit.mass {φ w} (h : Limit μ A φ w) (i : ι) : UnitMass μ (w i) :=
  ⟨(h.meas i).aestronglyMeasurable, .of_forall (h.range i)⟩

/-- Compactness with a vanishing uncovered set (not necessarily empty at finite stages). -/
theorem exists_limit [IsSeparable μ] (D : HNC4Shape.Partition μ A) : ∃ φ w, Limit μ A φ w := by
  have hfn (i n) := unit_bit (D.nullMeasurable i n)
  obtain ⟨φ,hφ,g,hg⟩ := exists_tests_subseq (fun _ : ι ↦ α) (fun _ ↦ μ) (fun i n ↦ bit (A i n)) hfn
  let m (i : ι) := (hg i).1.meas.mk (g i)
  let w (i : ι) (x : α) := max 0 (min 1 (m i x))
  have hme (i : ι) : Measurable (w i) := measurable_const.max (measurable_const.min (hg i).1.meas.measurable_mk)
  have hra (i x) : w i x ∈ Icc 0 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have hco (i : ι) : g i =ᵐ[μ] w i := by
    filter_upwards [(hg i).1.meas.ae_eq_mk, (hg i).1.range] with x hx hy
    dsimp [w,m]; rw [← hx, min_eq_right hy.2, max_eq_right hy.1]
  have htest (i : ι) : Tests μ (fun n ↦ bit (A i (φ n))) (w i) := by
    intro κ hκ; erw [← integral_congr_ae ((hco i).mul (Filter.EventuallyEq.rfl (f := κ)))]
    exact (hg i).2 _ hκ
  have hu (i : ι) : UnitMass μ (w i) := ⟨(hme i).aestronglyMeasurable, .of_forall (hra i)⟩
  have hint (i : ι) : Integrable (w i) μ := ((hu i).memLp 1).integrable le_rfl
  let B (n : ℕ) := ⋃ i, A i (φ n)
  have hB (n : ℕ) : NullMeasurableSet (B n) μ := .iUnion fun i ↦ D.nullMeasurable i (φ n)
  have herr (s : Set α) : Tendsto (fun n ↦ ∫x in s, bit (B n)ᶜ x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ integral_nonneg_of_ae (ae_restrict_of_ae ((unit_bit ((hB n).compl)).range.mono (fun _ hx ↦ hx.1)))) _ (D.holes.comp hφ.tendsto_atTop)
    · intro n; change _ ≤ μ.real (B n)ᶜ; rw [← int_bit ((hB n).compl)]
      exact setIntegral_le_integral (s := s) (((unit_bit ((hB n).compl)).memLp 1).integrable le_rfl)
        ((unit_bit ((hB n).compl)).range.mono fun _ hx ↦ hx.1)
  refine ⟨φ,w,hφ,hme,hra,htest,?_⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ ↦ 1)
    (integrable_finsetSum _ (fun i _ ↦ hint i)) (integrable_const 1)
  intro s hs hsμ
  have hg' := tendsto_finsetSum Finset.univ fun i _ ↦ (htest i).setIntegral hs hsμ.ne
  rw [← integral_finsetSum _ (fun i _ ↦ (hint i).integrableOn)] at hg'
  have htot := hg'.add (herr s)
  rw [add_zero] at htot
  apply tendsto_nhds_unique htot
  apply tendsto_const_nhds.congr
  intro n
  rw [← integral_finsetSum _ (fun i _ ↦ ((hfn i (φ n)).memLp 1 |>.integrable (le_refl _)).integrableOn)]
  simp_rw [sum_bits (D.pairwise (φ n))]
  change (∫ _ in s, (1 : ℝ) ∂μ) = (∫ x in s, bit (B n) x ∂μ) + ∫ x in s, bit (B n)ᶜ x ∂μ
  rw [← integral_add (((unit_bit (hB n)).memLp 1).integrable (le_refl _) |>.integrableOn)
    (((unit_bit (hB n).compl).memLp 1).integrable (le_refl _) |>.integrableOn)]
  exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x∈B n <;> simp [bit,hx])

/-- R can be an actual rotation on the circle or the wrapped rotation on one radian turn:
only a *measure-theoretic* left inverse, not a global equivalence of the ambient space, is used. -/
theorem Limit.rotate {φ w} (h : Limit μ A φ w) (D : HNC4Shape.Partition μ A) (i : ι)
    {r s : α → α} (hr : MeasurePreserving r μ μ) (hs : MeasurePreserving s μ μ)
    (hrs : ∀ᵐ x ∂μ, s (r x) = x) (he : ∀ n, ∀ᵐ x ∂μ, x ∈ A i n → r x ∉ A i n) :
    ∀ᵐ x ∂μ, w i x + w i (r x) ≤ 1 := by
  let f (n : ℕ) := bit (A i (φ n))
  have hu (n : ℕ) : UnitMass μ (f n) := unit_bit (D.nullMeasurable i _)
  have hv := h.mass i
  have ht : Tests μ f (w i) := h.tests i
  have rot (a : α → ℝ) (ha : UnitMass μ a) {v : α → ℝ} (vme : Integrable v μ) :
      (∫ x, a x * v (s x) ∂μ) = ∫ x, a (r x) * v x ∂μ := by
    have H := integral_map hr.measurable.aemeasurable ((ha.test_integrable
      (hs.integrable_comp_of_integrable vme)).1.mono_ac hr.quasiMeasurePreserving.absolutelyContinuous)
    rw [hr.map_eq] at H; refine H.trans (integral_congr_ae ?_)
    filter_upwards [hrs] with x hx; change a (r x) * v (s (r x)) = _; rw [hx]
  have ht' : Tests μ (fun n x ↦ f n (r x)) (fun x ↦ w i (r x)) := by
    intro v hv'; specialize ht (v ∘ s) (hs.integrable_comp_of_integrable hv')
    simpa only [Function.comp_apply, rot _ (hu _) hv', rot _ hv hv'] using ht
  have hi := (hv.memLp 1).integrable (le_refl _)
  have hj := hr.integrable_comp_of_integrable hi
  refine ae_le_of_forall_setIntegral_le (hi.add hj) (integrable_const (1:ℝ)) fun T hT hμ ↦ ?_
  erw [integral_add hi.integrableOn hj.integrableOn]
  apply le_of_tendsto (((h.tests i).setIntegral hT hμ.ne).add (ht'.setIntegral hT hμ.ne))
  refine .of_forall (fun n ↦ ?_)
  have hn := ((hu n).memLp 1).integrable (le_refl _)
  have hm := hr.integrable_comp_of_integrable hn
  erw [← integral_add hn.integrableOn hm.integrableOn]
  apply integral_mono_ae (hn.add hm).integrableOn (integrable_const 1)
  apply ae_restrict_of_ae
  filter_upwards [he (φ n)] with x hx
  change bit (A i (φ n)) x + bit (A i (φ n)) (r x) ≤ 1
  by_cases hy : x∈A i (φ n) <;> by_cases hz : r x∈A i (φ n) <;> simp_all [bit]

/-- Passing an exclusion against a varying test to a constraint on *actual positive* mass
sets. Use the indicator of the forbidden color at the moving sums as the test. -/
theorem Limit.test_zero_on_pair {φ w} (h : Limit μ A φ w) (D : HNC4Shape.Partition μ A) (i j : ι)
    (T : ℕ → α × α → ℝ) (S : α × α → ℝ) (hk : Integrable S (μ.prod μ))
    (hk₀ : ∀ p, 0 ≤ S p) (hn : ∀ n, Integrable (T n) (μ.prod μ))
    (hc : Tendsto (fun n ↦ ∫ p, |T n p - S p| ∂μ.prod μ) atTop (𝓝 0))
    (hex : ∀ n, ∀ᵐ p ∂μ.prod μ, p.1∈A i n → p.2∈A j n → T n p = 0) :
    ∀ᵐ p ∂(μ.restrict {x | 0 < w i x}).prod (μ.restrict {x | 0 < w j x}), S p = 0 := by
  have hu (l n) := unit_bit (D.nullMeasurable l (φ n))
  have ht := (h.tests i).prod (h.tests j) (hu i) (hu j) (h.mass i) (h.mass j)
  have hm := (ht.varying (fun n ↦ (hu i n).prod (hu j n)) hk (fun n ↦ hn (φ n)) (hc.comp h.strict.tendsto_atTop))
  have heq (n : ℕ) : (∫ p, (bit (A i (φ n)) p.1 * bit (A j (φ n)) p.2) * T (φ n) p ∂μ.prod μ) = 0 := by
    rw [← integral_zero (μ := μ.prod μ) (G := ℝ)]; apply integral_congr_ae
    filter_upwards [hex (φ n)] with p hp
    by_cases h₁ : p.1∈A i (φ n) <;> by_cases h₂ : p.2∈A j (φ n) <;> simp_all [bit]
  have h0 := tendsto_nhds_unique hm (tendsto_const_nhds.congr (fun n ↦ (heq n).symm))
  have hpos : ∀ᵐ p ∂μ.prod μ, w i p.1 * w j p.2 * S p = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (f := fun p : α × α ↦ w i p.1 * w j p.2 * S p) (.of_forall fun p ↦ mul_nonneg (mul_nonneg (h.range i p.1).1 (h.range j p.2).1) (hk₀ p))
      (((h.mass i).prod (h.mass j)).test_integrable hk)).mp h0
  rw [Measure.prod_restrict, ae_restrict_iff' ((measurableSet_lt measurable_const (h.meas i)).prod
    (measurableSet_lt measurable_const (h.meas j)))]
  filter_upwards [hpos] with p hp hq
  exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (ne_of_gt hq.1) (ne_of_gt hq.2))

/-- If a given mask has a null positive support, its untrimmed measure tends to zero. -/
theorem Limit.vanishing {φ w} (h : Limit μ A φ w) (D : HNC4Shape.Partition μ A) (i : ι)
    (hz : μ {x | 0 < w i x} = 0) : Tendsto (fun n ↦ μ.real (A i (φ n))) atTop (𝓝 0) := by
  have hwi : w i =ᵐ[μ] 0 := by
    have h0 : ∀ᵐ x ∂μ, ¬0 < w i x := ae_iff.mpr (by simpa only [not_not] using hz)
    filter_upwards [h0] with x hx
    exact le_antisymm (le_of_not_gt hx) (h.range i x).1
  have ht := h.tests i (fun _ ↦ 1) (integrable_const 1)
  simpa only [mul_one, int_bit (D.nullMeasurable i _), integral_congr_ae hwi, Pi.zero_apply, integral_zero] using ht

/-- Collapse to the surviving doublet and the singleton without changing the selected masks. -/
theorem Limit.keep {A : Fin 3 → ℕ → Set α} {φ w} (h : Limit μ A φ w) (D : HNC4Shape.Partition μ A)
    (hz : μ {x | 0 < w 0 x} = 0 ∨ μ {x | 0 < w 1 x} = 0) :
    ∃ j : Fin 2, Tendsto (fun n ↦ μ.real (A j.castSucc (φ n) ∪ A 2 (φ n))ᶜ) atTop (𝓝 0) := by
  have aux (j k : Fin 2) (hn : j ≠ k) (hk : μ {x | 0 < w k.castSucc x} = 0) :
      Tendsto (fun n ↦ μ.real (A j.castSucc (φ n) ∪ A 2 (φ n))ᶜ) atTop (𝓝 0) := by
    have H := (D.holes.comp h.strict.tendsto_atTop).add (h.vanishing D k.castSucc hk)
    rw [add_zero] at H; apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ H; intro n
    apply le_trans _ (measureReal_union_le _ _); apply measureReal_mono _ (measure_ne_top μ _)
    intro t ht; by_cases hx : t∈⋃ i, A i (φ n)
    · apply Or.inr; obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hs : i = j.castSucc ∨ i = k.castSucc ∨ i = 2 := (by decide : ∀ (i : Fin 3) (j k : Fin 2), j ≠ k → i = j.castSucc ∨ i = k.castSucc ∨ i = 2) i j k hn
      rcases hs with hj | hk | hi' <;> subst i; exacts [(ht (Or.inl hi)).elim,hi,(ht (Or.inr hi)).elim]
    · exact Or.inl hx
  rcases hz with h₀ | h₁
  · exact ⟨1, aux 1 0 (by decide) h₀⟩
  · exact ⟨0, aux 0 1 (by decide) h₁⟩

end HNC4Weak
