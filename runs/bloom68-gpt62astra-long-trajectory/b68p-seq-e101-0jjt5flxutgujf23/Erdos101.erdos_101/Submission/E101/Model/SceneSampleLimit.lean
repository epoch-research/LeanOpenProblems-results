import Submission.E101.Model.SceneSampleLaw
import Submission.E101.Model.SceneSampleStatic

/-! # Joint pathwise limit of both actual samplers -/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Filter Set TopologicalSpace
open scoped ENNReal Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ} {r : ℕ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
  {J B : Type*} [TopologicalSpace B]

/-- All conclusions use the same extraction `s` of the same one-coefficient-per-scale experiment. -/
structure SceneSampleLimit (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (R : ℕ → ℝ) (z : Ω) (c : ℕ → Coeff r) (s : ℕ → ℕ) (κ : Kernel Plane (Ω × Probed r))
    (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) (tag : C(Plane,B)) (E : J → Ω → C(B × Probed r,ℝ)) : Prop where
  spatial : IsMarkovKernel κ
  jets : ∀ i, IsMarkovKernel (L i)
  stationary : StationaryOver κ μ (probedCocycle F)
  reads : ActualReads F X κ
  extra : Passes R (fun n => frozenAt F X z (c n)) s κ tag E
  lists : ∀ i, JetSample.LocalWeak (fun n => labList M F z (c (s n)) (R (s n)) i) (JetSample.wireLaw (M.rho D i) (L i))
  pairs : ∀ i j, i ≠ j → ∀ U, CrossWindow U → JetSample.WeakFinite
    (fun n => (labSample M F z (c (s n)) (R (s n)) i j).restrict (JetSample.region U))
    ((JetSample.baseLaw (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) ⊗ₘ roleScalars M L i j).restrict (JetSample.region U))
  same : SameCrossings D M κ L

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
  [Countable J] [MetrizableSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- Continuous speed-coordinate version. `t` is deterministic and common to
all four strip limits. Neither `s` nor the kernels are required to be chosen
measurably as functions of the sample and its frozen coefficients. -/
theorem exists_sceneSample_of_continuous (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (phys : F.Physical μ X) (hv : ∀ i, Continuous (M.speed i))
    (tag : C(Plane,B)) (E : J → Ω → C(B × Probed r,ℝ)) (hE : ∀ k, Integrable (E k) μ) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂μ, (∀ i, StaticOffsets D M (factorialScale ∘ t) z i) ∧
      ∀ c : ℕ → Coeff r, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ L,
        SceneSampleLimit D M F (factorialScale ∘ t) z c s κ L tag E := by
  obtain ⟨t,ht,Ht⟩ := exists_static_preliminary D M tendsto_factorialScale
  let R := factorialScale ∘ t
  have hR : Tendsto R atTop atTop := tendsto_factorialScale.comp ht.tendsto_atTop
  choose d dn det using fun i j => exists_crossing_tests (PairOutput (A i) (A j))
  have H := exists_probed_scenery D M F d tag E hE hR
  refine ⟨t,ht,?_⟩
  filter_upwards [Ht,H,ae_tile_integral D M F phys]
    with z hcell hscene htile
  refine ⟨hcell,fun c => ?_⟩
  obtain ⟨s,hs,κ,hκ,hstation,hread,hextra,hpass⟩ := hscene c
  let N (i : Role) (n : ℕ) := labList M F z (c (s n)) (R (s n)) i
  have base i : JetSample.StaticLimit (N i) (M.rho D i) := staticLimit_labList D M F R z i (hcell i).cells (hcell i).finite c s hs
  obtain ⟨u,hu,L,hL,hlist,hweak⟩ := JetSample.exists_wholeWire_sampler N (M.rho D) base M.speed hv M.speed_bound
  let v := s ∘ u
  have weak i j (ne : i ≠ j) (U) (hU : CrossWindow U) : JetSample.WeakFinite
      (fun n => (labSample M F z (c (v n)) (R (v n)) i j).restrict (JetSample.region U))
      ((JetSample.baseLaw (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) ⊗ₘ roleScalars M L i j).restrict (JetSample.region U)) :=
    hweak i j (M.transverse_of_ne i j ne) U hU
  refine ⟨v,hs.comp hu,κ,L,hκ,hL,hstation,hread,fun W j => (hextra W j).comp hu.tendsto_atTop,hlist,weak,?_⟩
  have heq i j (ne : i ≠ j) : ∀ᵐ q ∂volume, unitCrossKernel D M i j ∘ₘ κ q = wholeCrossKernel D M L i j q := by
    apply eq_crossKernel_of_tests D M κ (hstation.mono fun _ h => h.1) i j ne _ (d i j) (dn i j) (det i j)
    intro W k
    have h₁ := (hpass i j ne W k).comp hu.tendsto_atTop
    have w := weak i j ne W.region (crossWindow_region W)
    have h₂ := (w.map measurable_forgetSite (ae_of_all _ fun _ => continuous_forgetSite.continuousAt)).tests (d i j k)
    rw [macro_window_mixture D M L,integral_mixture _ _ ((d i j k).integrable _)] at h₂
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    filter_upwards [((ht.comp (hs.comp hu)).tendsto_atTop.eventually (eventually_floorWindow W))] with n hn
    exact (htile (c (v n)) i j ne _ (factorialScale_pos _) W hn (d i j k)).symm
  filter_upwards [ae_all_iff.mpr (fun ij : {ij : Role × Role // ij.1 ≠ ij.2} => heq _ _ ij.2)] with q hq i j ne
  exact hq ⟨(i,j),ne⟩

end
end E101.Model
