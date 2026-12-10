import Submission.Scratch.PairAperture20
/-!
# Actual counted law of a local state/site/spectator distribution
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos101.PairAperture
open SitePalm PairCross FrozenPair
variable {Ω A B U V H : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace H]
  {s : Ω → Names A U} {t : Ω → Names B V} {m : A → ℝ} {k : B → ℝ}
theorem measurableSet_hit (hs : BorelNames s) (ht : BorelNames t) (hm : Measurable m) (hk : Measurable k) (p : NamePair) :
    MeasurableSet {ω | p ∈ hits (s ω) (t ω) m k 0} :=
  (hs.active _).inter ((ht.active _).inter (measurableSet_unitWindow.preimage ((measurable_cross.comp
    (((hm.comp (hs.label _)).prodMk (hs.intercept _)).prodMk ((hk.comp (ht.label _)).prodMk (ht.intercept _)))).sub measurable_const)))
theorem measurable_tag (hs : BorelNames s) (ht : BorelNames t) (p : NamePair) :
    Measurable fun ω ↦ tag (s ω) (t ω) p :=
  ((hs.label _).prodMk (ht.label _)).prodMk ((hs.mark _).prodMk (ht.mark _))
def actual (p : Measure Ω) (h : Ω → H) (x : Ω → Plane) (s : Ω → Names A U) (t : Ω → Names B V)
    (m : A → ℝ) (k : B → ℝ) : Measure (H × (Plane × Tag A B U V)) :=
  Measure.sum fun q : NamePair ↦ (p.restrict {ω | q ∈ hits (s ω) (t ω) m k 0}).map
    (fun ω ↦ (h ω,x ω,tag (s ω) (t ω) q))
theorem lintegral_actual (p : Measure Ω) {h : Ω → H} {x : Ω → Plane} (hh : Measurable h) (hx : Measurable x)
    (hs : BorelNames s) (ht : BorelNames t) (hm : Measurable m) (hk : Measurable k)
    {f : H × (Plane × Tag A B U V) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂actual p h x s t m k = ∫⁻ ω, localRead (s ω) (t ω) m k (fun u ↦ f (h ω,x ω,u)) ∂p := by
  classical
  have hv (q : NamePair) : Measurable (fun ω ↦ (h ω,x ω,tag (s ω) (t ω) q)) := hh.prodMk (hx.prodMk (measurable_tag hs ht q))
  have he := measurableSet_hit hs ht hm hk
  unfold localRead
  rw [actual,lintegral_sum_measure]; simp_rw [lintegral_map hf (hv _),← lintegral_indicator (he _)]
  exact (lintegral_tsum (fun q ↦ ((hf.comp (hv q)).indicator (he q)).aemeasurable)).symm
theorem actual_univ (p : Measure Ω) {h : Ω → H} {x : Ω → Plane} (hh : Measurable h) (hx : Measurable x)
    (hs : BorelNames s) (ht : BorelNames t) (hm : Measurable m) (hk : Measurable k) :
    actual p h x s t m k univ = ∫⁻ ω, localRead (s ω) (t ω) m k (fun _ ↦ (1:ℝ≥0∞)) ∂p := by
  simpa using lintegral_actual p hh hx hs ht hm hk (f := fun _ ↦ 1) measurable_const
end Erdos101.PairAperture
