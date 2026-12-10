import Submission.E101.Stationary.StableMeasurable

/-!
# Transport of a stable limit

`StableLimit.map` permits a merely measurable change of base and a measurable
family of continuous fiber maps. In particular the fiber map can *depend* on
the old base point; neither joint continuity nor invertibility is required.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Filter Function

variable {X Y K L ι : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-- Reroot `x` by `b` and transport the mark by `T x`. -/
def skewMap (b : X → Y) (T : X → C(K, L)) (z : X × K) : Y × L :=
  (b z.1, T z.1 z.2)

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K] [MeasurableSpace L]
  [MetrizableSpace K] [CompactSpace K] [BorelSpace K] [MetrizableSpace L] [BorelSpace L]
  {b : X → Y} {T : X → C(K, L)}

/-- Separate base measurability and fiber continuity give a jointly measurable map. -/
theorem measurable_skewMap (hb : Measurable b) (hT : ∀ c, Measurable fun x ↦ T x c) :
    Measurable (skewMap b T) := by
  apply (hb.comp measurable_fst).prodMk
  exact (measurable_uncurry_of_continuous_of_measurable (fun x ↦ (T x).continuous) hT).comp
    measurable_swap

/-- Exact marginal of a transported joint measure. -/
theorem fst_map_skewMap (r : Measure (X × K)) (hb : Measurable b)
    (hT : ∀ c, Measurable fun x ↦ T x c) : (r.map (skewMap b T)).fst = r.fst.map b := by
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_skewMap hb hT), Measure.fst,
    Measure.map_map hb measurable_fst]
  rfl

/-- Push forward the whole converging family and its limit along the same skew map.
The first marginal changes by `Measure.map b`; for a `μ`-preserving base rerooting
this is `μ` again. -/
theorem StableLimit.map [Nonempty K] [CompactSpace L] {μ : Measure X}
    {p : ι → Measure (X × K)} {q : Measure (X × K)} {l : Filter ι}
    (h : StableLimit μ p l q) (hb : Measurable b) (hT : ∀ c, Measurable fun x ↦ T x c) :
    StableLimit (μ.map b) (fun i ↦ (p i).map (skewMap b T)) l (q.map (skewMap b T)) := by
  have hfst (r : Measure (X × K)) (hr : r.fst = μ) : (r.map (skewMap b T)).fst = μ.map b := by
    rw [fst_map_skewMap r hb hT, hr]
  refine ⟨fun i ↦ hfst _ (h.fst_eq i), hfst _ h.fst_limit, fun F hF ↦ ?_⟩
  let G : X → C(K, ℝ) := fun x ↦ (F (b x)).comp (T x)
  have hbase : MeasurePreserving b μ (μ.map b) := ⟨hb, rfl⟩
  have hT' : StronglyMeasurable T := by
    let := metrizableSpaceMetric L
    exact stronglyMeasurable_fiberMap hT
  have hG : Integrable G μ := by
    apply (hbase.integrable_comp_of_integrable hF.norm).mono'
    · exact ContinuousMap.continuous_comp'.comp_aestronglyMeasurable
        (hT'.aestronglyMeasurable.prodMk (hF.aestronglyMeasurable.comp_measurePreserving hbase))
    · exact ae_of_all _ fun x ↦ ((G x).norm_le (norm_nonneg (F (b x)))).mpr
        fun c ↦ (F (b x)).norm_coe_le_norm (T x c)
  have heq (r : Measure (X × K)) (hr : r.fst = μ) :
      stableIntegral (r.map (skewMap b T)) F = stableIntegral r G :=
    integral_map (measurable_skewMap hb hT).aemeasurable
      (integrable_eval_of_fst hF (hfst r hr)).aestronglyMeasurable
  have hei (i : ι) := heq (p i) (h.fst_eq i)
  simpa only [hei, heq q h.fst_limit] using h.tendsto_integral G hG

end E101.Stationary
