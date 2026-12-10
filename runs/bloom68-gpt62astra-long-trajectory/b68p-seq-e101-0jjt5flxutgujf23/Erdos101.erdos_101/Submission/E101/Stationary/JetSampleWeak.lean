import Submission.E101.Stationary.JetSampleGeometry
import Submission.E101.Stationary.CrossWeak

/-! # Passage from the actual two lists on any bounded area continuity window

Clipping a pair of whole lists in offset is legitimate only *after* bounding
the preimage of the observation window. No product of designated rows occurs.
-/
namespace E101.Stationary.JetSample
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal ProbabilityTheory BoundedContinuousFunction
noncomputable section

/-- Weak convergence of finite measures, including the local finiteness facts
needed to use the result with unbundled pushforwards. -/
structure WeakFinite {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (M : ℕ → Measure X) (m : Measure X) : Prop where
  finite (n) : IsFiniteMeasure (M n)
  limitFinite : IsFiniteMeasure m
  tests (f : X →ᵇ ℝ) : Tendsto (fun n => ∫ x, f x ∂M n) atTop (𝓝 (∫ x, f x ∂m))

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

private theorem weakFinite_of_bundled (P : ℕ → FiniteMeasure X) (p : FiniteMeasure X) (h : Tendsto P atTop (𝓝 p))
    {M : ℕ → Measure X} {m : Measure X} (hP : ∀ n, (P n : Measure X) = M n) (hp : (p : Measure X) = m) : WeakFinite M m := by
  obtain rfl := funext hP; subst m; exact ⟨fun _ => inferInstance, inferInstance,FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h⟩

theorem WeakFinite.tendsto {M : ℕ → Measure X} {m : Measure X} (h : WeakFinite M m) :
    Tendsto (β := FiniteMeasure X) (fun n => ⟨M n,h.finite n⟩) atTop (𝓝 ⟨m,h.limitFinite⟩) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr h.tests

theorem WeakFinite.unique [BorelSpace X] [PseudoMetrizableSpace X] {M : ℕ → Measure X} {m m' : Measure X}
    (h : WeakFinite M m) (h' : WeakFinite M m') : m = m' := by
  have := h.limitFinite; have := h'.limitFinite
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure; intro f
  exact tendsto_nhds_unique (h.tests f) (h'.tests f)

theorem WeakFinite.map [HasOuterApproxClosed X] [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {M : ℕ → Measure X} {m : Measure X} (h : WeakFinite M m) {g : X → Y} (hg : Measurable g)
    (hc : ∀ᵐ x ∂m, ContinuousAt g x) : WeakFinite (fun n => (M n).map g) (m.map g) := by
  apply weakFinite_of_bundled _ _ (tendsto_map_of_ae_continuousAt h.tendsto hg hc) <;> intros <;> rfl

variable {A B K T : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace K] [MeasurableSpace T]
  {v : A → ℝ} {w : B → ℝ}

def region (U : Set CrossPlane) : Set (Observation A B K T) := fun x => x.1.1 ∈ U

theorem measurableSet_region {U : Set CrossPlane} (hu : MeasurableSet U) :
    MeasurableSet (region (A := A) (B := B) (K := K) (T := T) U) := measurable_fst.fst hu

/-- All ordered pairs, with the masses already supplied by the two lists. -/
def meetLaw (v : A → ℝ) (w : B → ℝ) (M : Measure (Wire A K)) (N : Measure (Wire B T)) :=
  (M.prod N).map (meet v w)

private theorem localize_meet (hv : Measurable v) (hw : Measurable w)
    (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1) (sep : Transverse v w)
    (M : Measure (Wire A K)) (N : Measure (Wire B T)) [SFinite M] [SFinite N]
    {U : Set CrossPlane} (hu : MeasurableSet U) {D : ℝ} (hD : ∀ q ∈ U, |q.1| + |q.2| < D) :
    (meetLaw v w (M.restrict (slab (-D) D)) (N.restrict (slab (-D) D))).restrict (region U) =
      (meetLaw v w M N).restrict (region U) := by
  have hsub : meet v w ⁻¹' region U ⊆ slab (K := K) (-D) D ×ˢ slab (K := T) (-D) D :=
    fun p hp => cross_preimage_subset cv cw sep hD (a := (p.1.1,p.2.1)) hp
  simp only [meetLaw, Measure.restrict_map (measurable_meet hv hw) (measurableSet_region hu),
    Measure.prod_restrict, Measure.restrict_restrict_of_subset hsub]

variable [TopologicalSpace A] [TopologicalSpace B] [PolishSpace A] [PolishSpace B] [BorelSpace A] [BorelSpace B]
  [TopologicalSpace K] [TopologicalSpace T] [MetrizableSpace K] [MetrizableSpace T]
  [SecondCountableTopology K] [SecondCountableTopology T] [BorelSpace K] [BorelSpace T]

/-- The coefficient-and-code observation on `U` converges as a finite measure;
`U` is a window in the plane, not a truncation of the mark or its size. -/
theorem weak_meet (hv : Continuous v) (hw : Continuous w) (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1)
    (sep : Transverse v w) (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (L : Kernel (ℝ × A) K) (G : Kernel (ℝ × B) T) [IsMarkovKernel L] [IsMarkovKernel G]
    (M : ℕ → Measure (Wire A K)) (N : ℕ → Measure (Wire B T))
    (hm : ∀ n a b, M n (slab a b) < ∞) (hn : ∀ n a b, N n (slab a b) < ∞)
    (hM : LocalWeak M (wireLaw ρ L)) (hN : LocalWeak N (wireLaw σ G)) {U : Set CrossPlane} (hu : CrossWindow U) :
    WeakFinite (fun n => (meetLaw v w (M n) (N n)).restrict (region U))
      ((baseLaw v w ρ σ ⊗ₘ coeffKernel hv.measurable hw.measurable L G).restrict (region U)) := by
  obtain ⟨D,hD⟩ := hu.bounded
  let P n := windowMeasure (M n) _ (hm n (-D) D)
  let Q n := windowMeasure (N n) _ (hn n (-D) D)
  let p := windowMeasure (wireLaw ρ L) _ (finite_wireLaw_slab _ _ (-D) D)
  let q := windowMeasure (wireLaw σ G) _ (finite_wireLaw_slab _ _ (-D) D)
  have hP : Tendsto P atTop (𝓝 p) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr (hM (-D) D)
  have hQ : Tendsto Q atTop (𝓝 q) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr (hN (-D) D)
  have hm' := measurable_meet (K := K) (T := T) hv.measurable hw.measurable
  have hmap := CrossWeakTools.tendsto_map (CrossWeakTools.tendsto_prod hP hQ) (continuous_meet hv hw sep) hm'
  have hj := map_meet_wireLaw hv.measurable hw.measurable sep ρ σ L G
  have hle : (((p.prod q).map (meet v w)) : Measure (Observation A B K T)) ≤
      baseLaw v w ρ σ ⊗ₘ coeffKernel hv.measurable hw.measurable L G := by
    rw [← hj]; apply Measure.map_mono _ hm'
    change ((wireLaw ρ L).restrict _).prod ((wireLaw σ G).restrict _) ≤ _
    rw [Measure.prod_restrict]; exact Measure.restrict_le_self
  have := finite_crossIntensity cv cw ρ σ
  have : SFinite (baseLaw v w ρ σ) := inferInstanceAs (SFinite (volume.prod (crossIntensity v w ρ σ)))
  have hbd : (((p.prod q).map (meet v w)) : Measure (Observation A B K T)) (frontier (region U)) = 0 := by
    apply hle.absolutelyContinuous
    have e : region (A := A) (B := B) (K := K) (T := T) U = (U ×ˢ univ) ×ˢ univ := by rw [prod_univ, prod_univ]; rfl
    rw [e, frontier_prod_univ_eq, prod_univ, ← Measure.fst_apply isClosed_frontier.measurableSet,
      Measure.fst_compProd, baseLaw, frontier_prod_univ_eq, Measure.prod_prod, hu.null_frontier, zero_mul]
  have hcut := CrossWeakTools.tendsto_cut hmap (measurableSet_region hu.measurableSet) hbd
  have (n : ℕ) := sigmaFinite_of_slab _ (hm n)
  have (n : ℕ) := sigmaFinite_of_slab _ (hn n)
  apply weakFinite_of_bundled _ _ hcut
  · intro n; exact localize_meet hv.measurable hw.measurable cv cw sep (M n) (N n) hu.measurableSet hD
  · rw [← hj]; exact localize_meet hv.measurable hw.measurable cv cw sep _ _ hu.measurableSet hD

end
end E101.Stationary.JetSample
