import Submission.E101.Model.SceneSampleTile

/-! # Identification of the entire local crossing measure

`wholeCrossKernel` has the unnormalized Jacobian-weighted static product
as its first marginal, then the two evaluated jet kernels at the offsets at
`q`. Its mass need not be one. No coefficient marginal or constant chart is
specified in this identification.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Filter Set TopologicalSpace
open scoped ENNReal Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ} {r : ℕ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

abbrev roleProduct (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) :=
  crossIntensity (M.speed i) (M.speed j) (M.rho D i) (M.rho D j)

instance (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : IsFiniteMeasure (roleProduct D M i j) :=
  finite_crossIntensity (M.speed_bound i) (M.speed_bound j) _ _

abbrev roleScalars (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) (i j : Role) :=
  JetSample.scalarKernel (M.measurable_speed i) (M.measurable_speed j) (L i) (L j)

def wholeCrossKernel (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) (i j : Role) :
    Kernel Plane (PairOutput (A i) (A j)) := Kernel.const Plane (roleProduct D M i j) ⊗ₖ roleScalars M L i j

instance (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) [∀ i, IsMarkovKernel (L i)]
    (i j : Role) : IsFiniteKernel (wholeCrossKernel D M L i j) := by unfold wholeCrossKernel; infer_instance

theorem wholeCrossKernel_apply (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet)
    [∀ i, IsMarkovKernel (L i)] (i j : Role) (q : Plane) : wholeCrossKernel D M L i j q =
    roleProduct D M i j ⊗ₘ (roleScalars M L i j).comap (Prod.mk q) measurable_prodMk_left :=
  Kernel.compProd_apply_eq_compProd_sectR ..

theorem macro_window_mixture (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet)
    [∀ i, IsMarkovKernel (L i)] (i j : Role) (W : Window) :
    (((JetSample.baseLaw (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) ⊗ₘ roleScalars M L i j).restrict
      (JetSample.region W.region)).map forgetSite) = mixture (wholeCrossKernel D M L i j) W := by
  let m := roleProduct D M i j
  have : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure (roleProduct D M i j))
  have hw : MeasurableSet W.region := measurableSet_rect ..
  change (((volume.prod m ⊗ₘ roleScalars M L i j).restrict (Prod.fst ⁻¹' (Prod.fst ⁻¹' W.region))).map forgetSite) = _
  rw [JetSample.restrict_compProd_base _ _ (measurable_fst hw),← prod_univ,← Measure.restrict_prod_eq_prod_univ,
    ← Measure.compProd_const,← Measure.compProd_assoc,Measure.map_map measurable_forgetSite MeasurableEquiv.prodAssoc.symm.measurable]
  exact Measure.snd_compProd _ _

/-- Equality of measures, hence one spatial exceptional set for **all**
measurable mark/scalar events. Even the two static mark spaces may differ. -/
def SameCrossings (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (κ : Kernel Plane (Ω × Probed r))
    (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) : Prop :=
  ∀ᵐ q ∂volume, ∀ i j, i ≠ j → unitCrossKernel D M i j ∘ₘ κ q = wholeCrossKernel D M L i j q

theorem unitCrossKernel_comp_mass (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role)
    (P : Measure (Ω × Probed r)) (hP : P.fst = μ) : (unitCrossKernel D M i j ∘ₘ P) univ = ∫⁻ z, unitCount (X z) i j ∂μ := by
  rw [Measure.bind_apply MeasurableSet.univ (unitCrossKernel D M i j).aemeasurable]
  calc _ = ∫⁻ u, unitCount (X u.1) i j ∂P := lintegral_congr fun u => unitTaggedKernel_mass ..
       _ = _ := by rw [← hP,Measure.fst,lintegral_map (measurable_unitCount D i j) measurable_fst]

variable [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
  [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem ae_tile_integral (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ c i j, i ≠ j → ∀ R, 0 < R → ∀ W, FloorWindow W R → ∀ f : PairOutput (A i) (A j) →ᵇ ℝ,
      cornerSum W R (unitReading D M i j f ∘ frozenAt F X z c) =
        ∫ y, f y ∂((labSample M F z c R i j).restrict (JetSample.region W.region)).map forgetSite := by
  let := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  have H (g : Cell) (ij : {ij : Role × Role // ij.1 ≠ ij.2}) := (measurePreserving_vadd g μ).quasiMeasurePreserving.ae
    (ae_lt_top (measurable_unitCount D ij.1.1 ij.1.2) (unitCount_moment D M _ _ ij.2).ne)
  filter_upwards [ae_tile_wholeList D M F phys,ae_all_iff.mpr (fun g => ae_all_iff.mpr (H g))] with z he hf c i j ne R hR W hW f
  have fin (g : Cell) : IsFiniteMeasure (unitCrossKernel D M i j (frozenAt F X z c g)) :=
    ⟨(unitTaggedKernel_mass ..).trans_lt (hf g ⟨(i,j),ne⟩)⟩
  rw [he c i j ne R hR W hW,integral_smul_measure,integral_finsetSum_measure (fun _ _ => f.integrable _)]
  simp only [integral_finsetSum_measure (fun _ _ => f.integrable _),cornerSum,ENNReal.coe_toReal,smul_eq_mul,unitReading,Function.comp_apply]

/-- Identify the conditional local measure from all window tests. The
scenery-weighted kernel need only be finite a.e.; no uniform pathwise
crossing bound is used. -/
theorem eq_crossKernel_of_tests (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (κ : Kernel Plane (Ω × Probed r))
    (hκ : ∀ᵐ q ∂volume, (κ q).fst = μ) (i j : Role) (ne : i ≠ j)
    (η : Kernel Plane (PairOutput (A i) (A j))) [IsFiniteKernel η]
    (d : Option ℕ → PairOutput (A i) (A j) →ᵇ ℝ) (hn : ∀ k y, 0 ≤ d k y)
    (det : ∀ (m n : Measure (PairOutput (A i) (A j))) [IsFiniteMeasure m] [IsFiniteMeasure n], (∀ k, ∫ y, d k y ∂m = ∫ y, d k y ∂n) → m = n)
    (h : ∀ W : Window, ∀ k, ∫ q in W.region, ∫ u, unitReading D M i j (d k) u ∂κ q = ∫ q in W.region, ∫ y, d k y ∂η q) :
    ∀ᵐ q ∂volume, unitCrossKernel D M i j ∘ₘ κ q = η q := by
  let m q := unitCrossKernel D M i j ∘ₘ κ q
  let C := ∫⁻ z, unitCount (X z) i j ∂μ
  have hC : C < ∞ := unitCount_moment D M i j ne
  have mass (q : Plane) (hq : (κ q).fst = μ) : m q univ = C := unitCrossKernel_comp_mass D M i j _ hq
  have eq k q (hq : (κ q).fst = μ) : ∫ u, unitReading D M i j (d k) u ∂κ q = ∫ y, d k y ∂m q := by
    have : IsFiniteMeasure (m q) := ⟨(mass q hq).trans_lt hC⟩
    have hi := (d k).integrable (m q)
    rw [show m q = _ from Measure.comp_eq_comp_const_apply (μ := κ q) (κ := unitCrossKernel D M i j)] at hi ⊢
    exact (Kernel.integral_comp hi).symm
  have eqTest k : ∀ᵐ q ∂volume, ∫ u, unitReading D M i j (d k) u ∂κ q = ∫ y, d k y ∂η q := by
    have mf := ((d k).continuous.measurable.stronglyMeasurable.integral_kernel (κ := unitCrossKernel (r := r) D M i j)).integral_kernel (κ := κ)
    have mg := (d k).continuous.measurable.stronglyMeasurable.integral_kernel (κ := η)
    apply ae_eq_of_window_tests mf.measurable mg.measurable (fun _ => integral_nonneg fun _ => integral_nonneg (hn k)) (fun _ => integral_nonneg (hn k)) _ _ (fun W => h W k)
    · intro W; apply (integrable_const (‖d k‖*C.toReal)).mono' mf.aestronglyMeasurable
      filter_upwards [ae_restrict_of_ae hκ] with q hq
      change ‖∫ u, unitReading D M i j (d k) u ∂κ q‖ ≤ _
      rw [eq _ _ hq]; have : IsFiniteMeasure (m q) := ⟨(mass q hq).trans_lt hC⟩
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ (d k).norm_coe_le_norm)).trans_eq (by rw [measureReal_def,mass q hq])
    · intro W; apply (integrable_const (‖d k‖ * η.bound.toReal)).mono' mg.aestronglyMeasurable
      exact ae_of_all _ fun q => (norm_integral_le_of_norm_le_const (ae_of_all _ (d k).norm_coe_le_norm)).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono η.bound_lt_top.ne (η.measure_le_bound q univ)) (norm_nonneg _))
  filter_upwards [hκ,ae_all_iff.mpr eqTest] with q hq he
  have : IsFiniteMeasure (m q) := ⟨(mass q hq).trans_lt hC⟩
  exact det (m q) (η q) (fun k => (eq _ _ hq).symm.trans (he k))

end
end E101.Model
