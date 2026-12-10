import Mathlib

/-!
# Invariant mass probes

For a measurable set `s` we construct a measurable, jointly a.e.-invariant
real observable. On a single conull Borel set it reads the mass of `s` for
**any** finite invariant measure carried there (not necessarily absolutely
continuous with respect to the original law). This last quantifier is what
makes it possible to use the observable after disintegration.

The construction uses Hilbert projection, not a pointwise ergodic theorem.
Start with the indicator and consider bounded measurable tests having the
correct integral for every finite stationary law. They form a convex set
stable under both pullbacks. Its `L²(μ)` closure has a unique minimum-norm
point; isometry of each pullback fixes this point. Bounded tests approach it
along a pointwise a.e. convergent subsequence. Dominated convergence now
reads masses, including for restrictions of component laws.
-/

namespace E101.Stationary

open MeasureTheory Set Filter Function
open scoped Topology ENNReal InnerProductSpace

variable {X : Type*} [MeasurableSpace X]

/-- Invariance is required for both generators, not ergodicity for either one. -/
structure PairInvariant (t y : X → X) (μ : Measure X) : Prop where
  time : MeasurePreserving t μ μ
  space : MeasurePreserving y μ μ

/-- Joint ergodicity, testing measurable sets invariant **modulo null sets**
under both generators. For commuting bimeasurable automorphisms this is the
invariant-event criterion for their `ℤ²` action. -/
structure PairErgodic (t y : X → X) (μ : Measure X) : Prop extends PairInvariant t y μ where
  trivial : ∀ s : Set X, MeasurableSet s → t ⁻¹' s =ᵐ[μ] s → y ⁻¹' s =ᵐ[μ] s →
    μ s = 0 ∨ μ sᶜ = 0

/-- The law of the integral of a probe holds on its conull good set, even
under a different finite stationary law. -/
structure MassProbe (t y : X → X) (μ : Measure X) (s : Set X) where
  value : X → ℝ
  measurable : Measurable value
  time_eq : value ∘ t =ᵐ[μ] value
  space_eq : value ∘ y =ᵐ[μ] value
  good : Set X
  measurable_good : MeasurableSet good
  ae_good : ∀ᵐ x ∂μ, x ∈ good
  read : ∀ (ν : Measure X) [IsFiniteMeasure ν], PairInvariant t y ν →
    (∀ᵐ x ∂ν, x ∈ good) → ∫ x, value x ∂ν = ν.real s

private structure Test (t y : X → X) (s : Set X) (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, ‖f x‖ ≤ 1
  mass : ∀ (ν : Measure X) [IsFiniteMeasure ν], PairInvariant t y ν → ∫ x, f x ∂ν = ν.real s

variable {t y : X → X} {s : Set X} {f g : X → ℝ} {μ : Measure X}

private theorem Test.integrable (h : Test t y s f) (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable f ν :=
  memLp_one_iff_integrable.mp (MemLp.of_bound h.meas.aestronglyMeasurable 1 (ae_of_all _ h.bound))

private theorem Test.mix (hf : Test t y s f) (hg : Test t y s g) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : Test t y s (a • f + b • g) where
  meas := (measurable_const.mul hf.meas).add (measurable_const.mul hg.meas)
  bound x := calc
    ‖a • f x + b • g x‖ ≤ ‖a • f x‖ + ‖b • g x‖ := norm_add_le _ _
    _ = a * ‖f x‖ + b * ‖g x‖ := by simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr <;> first | exact hf.bound x | exact hg.bound x
    _ = 1 := by simpa using hab
  mass ν _ h := by
    change (∫ x, a * f x + b * g x ∂ν) = _
    rw [integral_add ((hf.integrable ν).const_mul a) ((hg.integrable ν).const_mul b),
      integral_const_mul, integral_const_mul, hf.mass ν h, hg.mass ν h, ← add_mul, hab, one_mul]

private theorem Test.precomp (hf : Test t y s f) {T : X → X} (hm : Measurable T)
    (hT : ∀ (ν : Measure X) [IsFiniteMeasure ν], PairInvariant t y ν → MeasurePreserving T ν ν) :
    Test t y s (f ∘ T) where
  meas := hf.meas.comp hm
  bound x := hf.bound (T x)
  mass ν _ h := calc
    ∫ x, f (T x) ∂ν = ∫ x, f x ∂ν.map T :=
      (integral_map hm.aemeasurable hf.meas.aestronglyMeasurable).symm
    _ = ν.real s := by rw [(hT ν h).map_eq, hf.mass ν h]

/-- Equal-distance minimizers in the real Hilbert projection theorem coincide. -/
private theorem minimizer_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : Convex ℝ K) {v w : H} (hv : v ∈ K) (hw : w ∈ K)
    (hvmin : ‖(0 : H) - v‖ = ⨅ z : K, ‖(0 : H) - z‖) (hn : ‖w‖ = ‖v‖) : w = v := by
  have hwmin : ‖(0 : H) - w‖ = ⨅ z : K, ‖(0 : H) - z‖ := by simpa [hn] using hvmin
  have hvw := (norm_eq_iInf_iff_real_inner_le_zero hK hv).mp hvmin w hw
  have hwv := (norm_eq_iInf_iff_real_inner_le_zero hK hw).mp hwmin v hv
  rw [← neg_sub (w : H) v] at hwv
  simp only [zero_sub, inner_neg_left, inner_neg_right, neg_neg] at hvw hwv
  have hle : ‖w - v‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - v)]))

/-- Existence of a mass probe requires only a finite invariant measure,
not invertibility, commutation, a topology on `X`, or a convergence assumption. -/
theorem exists_massProbe [IsFiniteMeasure μ] (hμ : PairInvariant t y μ) (hs : MeasurableSet s) :
    Nonempty (MassProbe t y μ s) := by
  classical
  let C : Set (Lp ℝ 2 μ) := {u | ∃ f : X → ℝ, Test t y s f ∧ ⇑u =ᵐ[μ] f}
  have hi : Test t y s (s.indicator 1) :=
    ⟨measurable_const.indicator hs, fun x => by by_cases hx : x ∈ s <;> simp [hx],
      fun _ _ _ => integral_indicator_one hs⟩
  have hL : MemLp (s.indicator (1 : X → ℝ)) 2 μ :=
    MemLp.of_bound hi.meas.aestronglyMeasurable 1 (ae_of_all _ hi.bound)
  have hne : C.Nonempty := ⟨hL.toLp _, _, hi, hL.coeFn_toLp⟩
  have hcv : Convex ℝ C := by
    rintro u ⟨f, hf, hu⟩ v ⟨g, hg, hv⟩ a b ha hb hab
    refine ⟨_, hf.mix hg ha hb hab, ?_⟩
    exact (Lp.coeFn_add _ _).trans (((Lp.coeFn_smul a u).trans (hu.const_smul a)).add
      ((Lp.coeFn_smul b v).trans (hv.const_smul b)))
  obtain ⟨v, hv, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hne.closure
    isClosed_closure.isComplete hcv.closure (0 : Lp ℝ 2 μ)
  have fix {T : X → X} (hT : ∀ (ν : Measure X) [IsFiniteMeasure ν],
      PairInvariant t y ν → MeasurePreserving T ν ν) : ⇑v ∘ T =ᵐ[μ] v := by
    let U := Lp.compMeasurePreserving (E := ℝ) (p := 2) T (hT μ hμ)
    have hUC : MapsTo U C C := by
      rintro u ⟨f, hf, hu⟩
      exact ⟨_, hf.precomp (hT μ hμ).measurable hT, (Lp.coeFn_compMeasurePreserving u _).trans
        ((hT μ hμ).quasiMeasurePreserving.tendsto_ae hu)⟩
    have hc : Continuous U := (Lp.isometry_compMeasurePreserving (hT μ hμ)).continuous
    have he : U v = v := minimizer_unique hcv.closure hv (hUC.closure hc hv) hvmin
      (Lp.norm_compMeasurePreserving v _)
    have hvU : ⇑(U v) =ᵐ[μ] v := by rw [he]
    exact (Lp.coeFn_compMeasurePreserving v (hT μ hμ)).symm.trans hvU
  obtain ⟨u, hu, huv⟩ := mem_closure_iff_seq_limit.mp hv
  choose F hF heq using hu
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => F (k n) x) atTop (𝓝 (v x)) := by
    filter_upwards [hk, ae_all_iff.2 heq] with x hx hxe
    simpa only [← hxe] using hx
  obtain ⟨G, hG, hGm, hGl⟩ := hconv.exists_measurable_mem
  refine ⟨⟨v, (Lp.stronglyMeasurable v).measurable, fix (fun _ _ h => h.time),
    fix (fun _ _ h => h.space), G, hGm, hG, ?_⟩⟩
  intro ν _ hν hg
  have htend := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (fun n => (hF (k n)).meas.aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ (hF (k n)).bound) (hg.mono hGl)
  symm
  simpa only [fun n => (hF (k n)).mass ν hν, tendsto_const_nhds_iff] using htend

end E101.Stationary
