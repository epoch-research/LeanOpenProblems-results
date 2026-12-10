import Submission.E101.Stationary.SceneryBase
import Submission.E101.Stationary.SceneryExtract
import Submission.E101.Stationary.SceneryTest

/-! # Specified stable tests of the pathwise joint laws

The auxiliary compact `A` permits macroscopic weights: insert `a (p/R)` in
a compact test slot. On each bounded window, clipped spatial coordinates
recover the actual coordinates there. The base errors are still functions of
the microscopic base alone, not of the selected marks or the sample.
-/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Function Set
open scoped ProbabilityTheory ENNReal BoundedContinuousFunction
noncomputable section

variable {X Y A K J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace K] [MeasurableSpace K] [TopologicalSpace A] [MeasurableSpace A]

/-- All the finite windows come from restricting the spatial base of one
Markov kernel on the plane. -/
def localLaw (κ : Kernel Plane Y) (W : Window) : Measure (Plane × Y) := volume.restrict W.region ⊗ₘ κ
instance (κ : Kernel Plane Y) [IsFiniteKernel κ] (W : Window) : IsFiniteMeasure (localLaw κ W) := by unfold localLaw; infer_instance

/-- Genuine weak convergence including the spatial coordinate, for a chosen
topology on the microscopic state. -/
def JointConverges [TopologicalSpace Y] (R : ℕ → ℝ) (z : ℕ → Site → Y) (s : ℕ → ℕ) (κ : Kernel Plane Y) : Prop :=
  ∀ (W : Window) (g : Site) (f : (Plane × Y) →ᵇ ℝ),
    Tendsto (fun n => ∫ v, f v ∂jointLaw W (R (s n)) g (z (s n))) atTop (𝓝 (∫ v, f v ∂localLaw κ W))

/-- Forget `q` after restricting. The *same* kernel mixture works after each fixed micro shift. -/
theorem JointConverges.micro [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [CompactSpace Y]
    {R : ℕ → ℝ} {s : ℕ → ℕ} {z : ℕ → Site → Y} {κ : Kernel Plane Y} [IsMarkovKernel κ] (h : JointConverges R z s κ)
    (W : Window) (g : Site) (f : C(Y,ℝ)) : Tendsto (fun n => ∫ y, f y ∂areaLaw W (R (s n)) (fun p => z (s n) (g+p))) atTop
      (𝓝 (∫ y, f y ∂mixture κ W)) := by
  let b := BoundedContinuousFunction.mkOfCompact f
  have ht := h W g (b.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have eq : ∫ v, f v.2 ∂localLaw κ W = ∫ y, f y ∂mixture κ W := by
    rw [mixture, ← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable f.measurable.aestronglyMeasurable]
    rfl
  simpa only [jointLaw, integral_areaLaw, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, b,
    BoundedContinuousFunction.mkOfCompact_apply, eq] using ht

/-- Scalar test with a compact macro tag and a compact transported mark. -/
def reading (a : Plane → A) (F : X → C(A × K,ℝ)) (v : Plane × (X × K)) : ℝ := F v.2.1 (a v.1, v.2.2)

def Passes (R : ℕ → ℝ) (z : ℕ → Site → X × K) (s : ℕ → ℕ) (κ : Kernel Plane (X × K)) (a : Plane → A)
    (F : J → X → C(A × K,ℝ)) : Prop := ∀ (W : Window) i,
      Tendsto (fun n => ∫ v, reading a (F i) v ∂jointLaw W (R (s n)) 0 (z (s n))) atTop
        (𝓝 (∫ v, reading a (F i) v ∂localLaw κ W))

variable [CompactSpace K] [MetrizableSpace K] [BorelSpace K] [Nonempty K]
  [CompactSpace A] [MetrizableSpace A] [BorelSpace A]
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]
  [AddAction Site X] [MeasurableConstVAdd Site X]

/-- Before using covariance: marks may be an entirely arbitrary array chosen
*after* seeing the good base sample. -/
theorem exists_marked_array [Countable J] (μ : Measure X) [IsProbabilityMeasure μ]
    (h : PairErgodic (((1,0):Site) +ᵥ ·) (((0,1):Site) +ᵥ ·) μ)
    (a : C(Plane,A)) (F : J → X → C(A × K,ℝ)) (hF : ∀ i, Integrable (F i) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᵐ x ∂μ, ∀ u : ℕ → Site → K, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (X × K), IsMarkovKernel κ ∧
      (∀ᵐ q ∂volume, (κ q).fst = μ) ∧ JointConverges R (fun n p => (p +ᵥ x, u n p)) s κ ∧
      Passes R (fun n p => (p +ᵥ x, u n p)) s κ a F := by
  let := metrizableSpaceMetric X
  obtain ⟨D,hD,pass⟩ := exists_goodBaseErrors μ F hF
  let d := denseSeq C(X,ℝ)
  let L : ℕ ⊕ (J × ℕ) → X → ℝ := Sum.elim (fun i => d i) (fun j => D j.1 j.2)
  have hL (j) : Integrable (L j) μ := by
    cases j with
    | inl i => exact (BoundedContinuousFunction.mkOfCompact (d i)).integrable μ
    | inr j => exact hD j.1 j.2
  obtain ⟨k,hk,he⟩ := exists_good_base h L hL hR
  filter_upwards [he] with x hx u
  have : Nonempty X := ⟨x⟩
  let z n (p : Site) : X × K := (p +ᵥ x, u n p)
  obtain ⟨l,hl,κ,hκ,H⟩ := exists_joint_lattice_kernel (hR.comp hk.tendsto_atTop) (z ∘ k)
  let s := k ∘ l
  have H' : JointConverges R z s κ := H
  have base (W : Window) (j) := (hx W j).comp hl.tendsto_atTop
  have emp (W : Window) n : (areaLaw W (R (s n)) (z (s n))).fst = areaLaw W (R (s n)) (· +ᵥ x) :=
    map_areaLaw _ _ _ measurable_fst
  have fst (W : Window) : (mixture κ W).fst = volume W.region • μ := by
    have hv : volume W.region ≠ ∞ := (finite_rect ..).ne
    have : IsFiniteMeasure (volume W.region • μ) := ⟨by simp [hv.lt_top]⟩
    apply ext_dense_tests; intro i
    have hm := H'.micro W 0 (⟨fun z : X × K => d i z.1, (d i).continuous.comp continuous_fst⟩)
    simp only [zero_add, ContinuousMap.coe_mk] at hm
    have eq (n) : ∫ v, d i v.1 ∂areaLaw W (R (s n)) (z (s n)) = ∫ y, d i y ∂areaLaw W (R (s n)) (· +ᵥ x) := by
      rw [← emp, Measure.fst, integral_map measurable_fst.aemeasurable (d i).measurable.aestronglyMeasurable]
    simp_rw [eq] at hm
    rw [Measure.fst, integral_map measurable_fst.aemeasurable (d i).measurable.aestronglyMeasurable, integral_smul_measure, smul_eq_mul]
    exact tendsto_nhds_unique hm (base W (.inl i))
  have := Kernel.IsMarkovKernel.map κ measurable_fst
  have hbase : κ.map Prod.fst =ᵐ[volume] Kernel.const Plane μ := ae_kernel_eq_of_mixtures fun W => by
    rw [mixture_map _ measurable_fst, mixture_const]; exact fst W
  refine ⟨s,hk.comp hl,κ,hκ,?_,H',?_⟩
  · simpa only [Kernel.map_apply _ measurable_fst, Kernel.const_apply, Measure.fst, Filter.EventuallyEq] using hbase
  intro W
  let tag (v : Plane × (X × K)) := (v.2.1,a v.1,v.2.2)
  have hc : Continuous tag := by unfold tag; fun_prop
  let p n := (jointLaw W (R (s n)) 0 (z (s n))).map tag
  let r := (localLaw κ W).map tag
  have ep n : (p n).fst = areaLaw W (R (s n)) (· +ᵥ x) := by
    dsimp only [p,jointLaw]; rw [map_areaLaw _ _ _ hc.measurable, Measure.fst, map_areaLaw _ _ _ measurable_fst]
    simp only [comp_def, zero_add, tag, z]
  have er : r.fst = volume W.region • μ := by
    change ((localLaw κ W).map tag).map Prod.fst = _
    rw [Measure.map_map measurable_fst hc.measurable]
    change ((localLaw κ W).map (Prod.fst ∘ Prod.snd)) = _
    rw [← Measure.map_map measurable_fst measurable_snd]
    exact (congrArg (fun m : Measure (X × K) => m.fst) (Measure.snd_compProd _ κ)).trans (fst W)
  have hv : volume W.region ≠ ∞ := (finite_rect ..).ne
  have hp i n : Integrable (F i) (p n).fst := by rw [ep]; apply integrable_areaLaw
  have hr i : Integrable (F i) r.fst := by rw [er]; exact (hF i).smul_measure (ε := C(A × K,ℝ)) hv
  have hw (f : (X × (A × K)) →ᵇ ℝ) := H' W 0 (f.compContinuous ⟨tag,hc⟩)
  have ht := pass p r (volume W.region) hv er (fun f => by
      have em (m : Measure (Plane × (X × K))) : (∫ y, f y ∂m.map tag) = ∫ y, f (tag y) ∂m :=
        integral_map hc.measurable.aemeasurable f.measurable.aestronglyMeasurable
      simpa only [p,r,em,
        BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk] using hw f) hp
    (fun i m => by simp_rw [ep]; exact base W (.inr (i,m)))
  intro i; specialize ht i
  have heval n := (integrable_eval_of_fst (hp i n) (p := p n) rfl).aestronglyMeasurable
  have heval' := (integrable_eval_of_fst (hr i) (p := r) rfl).aestronglyMeasurable
  simpa only [stableIntegral, p, r, integral_map hc.measurable.aemeasurable (heval _),
    integral_map hc.measurable.aemeasurable heval', tag, reading] using ht

end
end E101.Stationary.Scenery
