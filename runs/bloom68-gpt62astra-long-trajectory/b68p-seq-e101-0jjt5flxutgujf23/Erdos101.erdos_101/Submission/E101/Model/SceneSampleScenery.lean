import Submission.E101.Model.SceneSampleTest
import Submission.E101.Model.SceneSampleIdentify

/-! # Stable extraction with the actual crossing tags

The index sets of all tests (including a caller's majority-fit tests) are
fixed before the base sample. The one sequence of finite frame coefficients
is supplied only *after* the good base has been fixed.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial Filter Set TopologicalSpace
open scoped ENNReal Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Code} {gap : ℝ} {r : ℕ}
  {J B : Type*} [Countable J] [TopologicalSpace B] [MetrizableSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

def cornerSum (W : Window) (R : ℝ) (u : Cell → ℝ) := (mass R : ℝ) *
  ∑ l ∈ Finset.range (W.width R), ∑ m ∈ Finset.range (W.height R), u (W.site R l m)

/-- Site-sum form for micro tests, together with compact macro-tagged tests
in the full `Scenery.Passes` form. -/
theorem exists_pass_scenery {I : Type*} [Countable I] (D : IsDrawing μ gap X) (F : ProfileFrame Ω r)
    (P : I → SceneProbe μ r) (tag : C(Plane,B)) (E : J → Ω → C(B × Probed r,ℝ)) (hE : ∀ j, Integrable (E j) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) : ∀ᵐ z ∂μ, ∀ c : ℕ → Coeff r, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ κ : Kernel Plane (Ω × Probed r), IsMarkovKernel κ ∧ StationaryOver κ μ (probedCocycle F) ∧
      Passes R (fun n => frozenAt F X z (c n)) s κ tag E ∧ ∀ W k,
      Tendsto (fun n => cornerSum W (R (s n)) (fun g => Function.uncurry (P k).obs (frozenAt F X z (c (s n)) g))) atTop
        (𝓝 (∫ q in W.region, ∫ u, (P k).obs u.1 u.2 ∂κ q)) := by
  let := (pairErgodic_iff_z2 μ).mp D.erg
  have : Nonempty (Probed r) := ⟨(finite 0,fun _ => (finite 0,finite 0))⟩
  have : Nonempty B := ⟨tag 0⟩
  let Q k (z : Ω) : C(B × Probed r,ℝ) := ⟨fun a => (P k).obs z a.2,((P k).cont z).comp continuous_snd⟩
  have hi k : Integrable (Q k) μ := integrable_test_of_envelope _ (fun a => (P k).borel a.2)
    (P k).intEnv ((P k).bound.mono fun _ h a => h a.2)
  let G := Sum.elim E Q
  have hG k : Integrable (G k) μ := by cases k with | inl j => exact hE j | inr k => exact hi k
  filter_upwards [exists_frozen_scenery μ (probedCocycle F) tag G hG hR] with z hz c
  obtain ⟨s,hs,κ,hκ,hinv,H⟩ := hz (fun n => actualSeed F X z (c n))
  refine ⟨s,hs,κ,hκ,hinv,fun W j => H W (.inl j),fun W k => ?_⟩
  have hi' := integrable_local_reading κ μ (hinv.mono fun _ h => h.1) W (f := fun v : Plane × (Ω × Probed r) => (P k).obs v.2.1 v.2.2) ((P k).measurable.comp measurable_snd)
    (P k).intEnv ((P k).bound.mono fun _ h _ a => h a)
  have h := H W (.inr k)
  change Tendsto _ atTop (𝓝 (∫ v, (P k).obs v.2.1 v.2.2 ∂localLaw κ W)) at h
  change Tendsto (fun n => ∫ v, (P k).obs v.2.1 v.2.2 ∂jointLaw W (R (s n)) 0 (frozenAt F X z (c (s n)))) atTop _ at h
  simp only [jointLaw,zero_add,localLaw] at h
  rw [Measure.integral_compProd hi'] at h
  have : MeasurableSingletonClass (Ω × Probed r) := inferInstance
  have : MeasurableSingletonClass Plane := inferInstance
  exact h.congr fun n => integral_areaLaw W _ _ (fun v : Plane × (Ω × Probed r) => (P k).obs v.2.1 v.2.2)

/-- Support relation requested of the enlarged law. It holds at all
transverse flags, even without first testing which ones are representatives. -/
def ActualReads (F : ProfileFrame Ω r) (X : Ω → Code) (κ : Kernel Plane (Ω × Probed r)) : Prop :=
  ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, ∀ i j, (X u.1).vel i ≠ (X u.1).vel j → FlagReads F X u.1 u.2 i j

omit [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] in
private theorem actualReads_of_penalties (D : IsDrawing μ gap X) (F : ProfileFrame Ω r)
    (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ]
    (h : ∀ W : Window, ∀ i j, (∫ q in W.region, ∫ u, readPenalty F X i j u.1 u.2 ∂κ q) = 0) : ActualReads F X κ := by
  have hc (i j : Flag) : ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, (X u.1).vel i ≠ (X u.1).vel j → FlagReads F X u.1 u.2 i j := by
    let f (u : Ω × Probed r) := readPenalty F X i j u.1 u.2
    have mf : Measurable f := (penaltyProbe D F i j).measurable
    have b u : ‖f u‖ ≤ 1 := by rw [Real.norm_of_nonneg (readPenalty_mem ..).1]; exact (readPenalty_mem ..).2
    have mf' := mf.stronglyMeasurable.integral_kernel (κ := κ)
    have b' q : ‖∫ u, f u ∂κ q‖ ≤ 1 := by simpa using norm_integral_le_of_norm_le_const (μ := κ q) (ae_of_all _ b)
    have e := ae_eq_of_window_tests (f := fun q => ∫ u, f u ∂κ q) (g := fun _ => 0) mf'.measurable measurable_const
      (fun _ => integral_nonneg fun _ => (readPenalty_mem ..).1) (fun _ => le_rfl)
      (fun W => (integrable_const (1:ℝ)).mono' mf'.aestronglyMeasurable (ae_of_all _ b'))
      (fun _ => integrable_zero ..) (fun W => by simpa only [integral_zero] using h W i j)
    filter_upwards [e] with q hq
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => (readPenalty_mem ..).1)
      ((integrable_const (μ := κ q) (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ b))).mp hq
    exact hz.mono fun u hu => (readPenalty_zero ..).mp hu
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hc i))] with q hq
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (hq i))

variable {A : Role → Type*} [∀ i, MeasurableSpace (A i)] [∀ i, TopologicalSpace (A i)]
  [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]

def unitReading (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) (f : PairOutput (A i) (A j) →ᵇ ℝ)
    (u : Ω × Probed r) := ∫ y, f y ∂unitCrossKernel D M i j u

/-- `i,j` can be interchanged; the ordered pairs and their tags are not symmetrized. -/
theorem exists_probed_scenery (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (d : ∀ i j, Option ℕ → PairOutput (A i) (A j) →ᵇ ℝ) (tag : C(Plane,B))
    (E : J → Ω → C(B × Probed r,ℝ)) (hE : ∀ j, Integrable (E j) μ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᵐ z ∂μ, ∀ c : ℕ → Coeff r, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (Ω × Probed r),
      IsMarkovKernel κ ∧ StationaryOver κ μ (probedCocycle F) ∧ ActualReads F X κ ∧
      Passes R (fun n => frozenAt F X z (c n)) s κ tag E ∧ ∀ i j, i ≠ j → ∀ W k,
      Tendsto (fun n => cornerSum W (R (s n)) (unitReading D M i j (d i j k) ∘ frozenAt F X z (c (s n)))) atTop
        (𝓝 (∫ q in W.region, ∫ u, unitReading D M i j (d i j k) u ∂κ q)) := by
  let I := {ij : Role × Role // ij.1 ≠ ij.2}
  let p (ij : Flag × Flag) := penaltyProbe D F ij.1 ij.2
  let t (k : I × Option ℕ) := crossingProbe (r := r) D M k.1.1.1 k.1.1.2 k.1.2 (d k.1.1.1 k.1.1.2 k.2)
  have H := exists_pass_scenery D F (Sum.elim p t) tag E hE hR
  have fin (i j : Role) (ne : i ≠ j) : ∀ᵐ z ∂μ, unitCount (X z) i j < ∞ := ae_lt_top (measurable_unitCount D i j) (unitCount_moment D M i j ne).ne
  let := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  have allfin (g : Cell) (ij : I) := (measurePreserving_vadd g μ).quasiMeasurePreserving.ae (fin _ _ ij.2)
  filter_upwards [H, ae_frozen_reads D F,ae_all_iff.mpr (fun g => ae_all_iff.mpr (allfin g))] with z hz hr hf c
  obtain ⟨s,hs,κ,hκ,hinv,extra,pass⟩ := hz c
  refine ⟨s,hs,κ,hκ,hinv,actualReads_of_penalties D F κ (fun W i j => ?_),extra,fun i j ne W k => ?_⟩
  · have h := pass W (.inl (i,j))
    have e (v : Coeff r) (g : Cell) : (p (i,j)).obs (g +ᵥ z) (frozenAt F X z v g).2 = 0 := (readPenalty_zero ..).mpr (hr g v i j)
    apply tendsto_nhds_unique h
    apply (tendsto_const_nhds (x := (0:ℝ))).congr; intro n; symm; unfold cornerSum
    have he (g : Cell) : Function.uncurry ((Sum.elim p t (.inl (i,j))).obs) (frozenAt F X z (c (s n)) g) = 0 := e _ _
    simp only [he,Finset.sum_const_zero,mul_zero]
  · let ij : I := ⟨(i,j),ne⟩
    have h := pass W (.inr (ij,k))
    have eq (u : Ω × Probed r) (hu : unitCount (X u.1) i j < ∞) : (t (ij,k)).obs u.1 u.2 = unitReading D M i j (d i j k) u := if_pos hu
    have ee (q : Plane) (hq : (κ q).fst = μ) : ∫ u, (t (ij,k)).obs u.1 u.2 ∂κ q = ∫ u, unitReading D M i j (d i j k) u ∂κ q := by
      apply integral_congr_ae
      exact ((show MeasurePreserving Prod.fst (κ q) μ from ⟨measurable_fst,hq⟩).quasiMeasurePreserving.ae (fin i j ne)).mono eq
    have e' := integral_congr_ae (μ := volume.restrict W.region) (ae_restrict_of_ae (hinv.mono fun q hq => ee q hq.1))
    rw [← e']; apply h.congr; intro n
    unfold cornerSum; congr 1; apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro m _
    exact eq _ (hf _ ij)

end
end E101.Model
