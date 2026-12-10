import Submission.E101.Model.CompareJoint
import Submission.E101.Model.CompareDisintegrate

/-! # Conditional comparison at one pair of roles

The mixed mark+tag identity can be supplied with any identified tag kernel
`G`. It will ultimately be the product of evaluated whole-list jet kernels.
-/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory E101.Bundle Radial Set
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {r b : ℕ} {M : StaticMarks μ X A}
  {φ : ∀ i, A i → Coeff b} {F : ProfileFrame Ω r} (D : IsDrawing μ gap X) (C : ConstantChart M φ F)

/-- Remove the strictly positive Jacobian; no uniform lower bound on the
speed gap is needed. This is the direction needed for support transfer. -/
theorem product_ac_roleProduct (i j : Role) (ne : i ≠ j) :
    (M.rho D i).prod (M.rho D j) ≪ roleProduct D M i j :=
  withDensity_absolutelyContinuous' (measurable_crossJac (M.measurable_speed i) (M.measurable_speed j)).aemeasurable
    (ae_of_all _ fun ab => (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (M.transverse_of_ne i j ne ab.1 ab.2)))).ne')

variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- **Fixed-site interface.** Disintegrate the literal count over all ordered
unit-cell hits in `P`. The equality with `G` concerns the *joint* law, not
two separate one-coordinate marginals. The conditional identities use the
unweighted product-a.e. filter, while the exact reconstruction retains the
Jacobian. No stationarity of an array or continuity of the features is
required here. -/
theorem exists_unitPairKernel_at (mφ : ∀ i, Measurable (φ i)) (i j : Role) (ne : i ≠ j)
    {P : Measure (Ω × Probed r)} {k : Measure (Fiber (Coeff b))}
    (G : Kernel (A i × A j) (JetSample.Scalar × JetSample.Scalar)) [IsFiniteKernel G]
    (base : P.fst = μ) (constantMarginal : ConstantMarginalAt C P k)
    (localReads : ∀ᵐ u ∂P, ∀ p ∈ unitHits (X u.1) i j, FlagReads F X u.1 u.2 (p.1,i) (p.2,j))
    (mixed : unitCrossKernel D M i j ∘ₘ P = roleProduct D M i j ⊗ₘ G) :
    ∃ ξ : Kernel (A i × A j) (PairState (Coeff b)), IsMarkovKernel ξ ∧
      roleProduct D M i j ⊗ₘ ξ = crossArrayMeasure C i j (fun z => unitHits (X z) i j) P ∧
      ∀ᵐ ab ∂(M.rho D i).prod (M.rho D j), (ξ ab).fst = k ∧ (ξ ab).snd = G ab ∧
        ∀ᵐ t ∂ξ ab, PairReads (linearRead (φ i ab.1)) (linearRead (φ j ab.2)) t := by
  have := constantMarginal.coeff_probability C base
  obtain ⟨ξ,hξ,he,h⟩ := exists_conditional_pair (roleProduct D M i j) (unitArrayKernel D C i j ∘ₘ P)
    (Kernel.const (A i × A j) k) G ((unitArray_coeff D C i j ne constantMarginal).trans Measure.compProd_const.symm)
    ((unitArray_tags D C i j P).trans mixed) (unitArray_reads D C mφ i j base constantMarginal localReads)
  exact ⟨ξ,hξ,he.trans (unitArrayKernel_comp ..),(product_ac_roleProduct D i j ne).ae_le h⟩

/-- One kernel on **site and static pair together**; the conclusion is in
the product a.e. filter, not merely a nested a.e. existence statement. As
in the fixed-site lemma only the two tags on the actual hit set are used.
`κ` and `K` may even have exceptional non-probability values. -/
theorem exists_unitPairKernel (mφ : ∀ i, Measurable (φ i)) (i j : Role) (ne : i ≠ j)
    {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))}
    (G : Kernel (Plane × (A i × A j)) (JetSample.Scalar × JetSample.Scalar)) [IsFiniteKernel G]
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) (constantMarginal : HasConstantMarginal C κ K)
    (localReads : ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, ∀ p ∈ unitHits (X u.1) i j, FlagReads F X u.1 u.2 (p.1,i) (p.2,j))
    (mixed : ∀ᵐ q ∂volume, unitCrossKernel D M i j ∘ₘ κ q = roleProduct D M i j ⊗ₘ G.sectR q) :
    ∃ ξ : Kernel (Plane × (A i × A j)) (PairState (Coeff b)), IsMarkovKernel ξ ∧
      ∀ᵐ x ∂(volume : Measure Plane).prod ((M.rho D i).prod (M.rho D j)),
        (ξ x).fst = K x.1 ∧ (ξ x).snd = G x ∧
        ∀ᵐ t ∂ξ x, PairReads (linearRead (φ i x.2.1)) (linearRead (φ j x.2.2)) t := by
  -- Use Markov versions solely to form the global joint measure. The result
  -- below is about the original kernels on the original product-a.e. base.
  obtain ⟨κ',hκ',eκ⟩ := exists_markov_version volume κ (μ.prod (Measure.dirac (finite 0,fun _ => (finite 0,finite 0))))
    (base.mono fun q hq => ⟨by rw [← Measure.fst_univ,hq,measure_univ]⟩)
  have hk : ∀ᵐ q ∂volume, IsProbabilityMeasure (K q) := by
    filter_upwards [base,constantMarginal] with q hb hc using ConstantMarginalAt.coeff_probability C hb hc
  obtain ⟨K',hK',eK⟩ := exists_markov_version volume K (Measure.dirac (finite 0)) hk
  let J := unitArrayKernel D C i j ∘ₖ κ'
  let H := K'.prodMkRight (A i × A j)
  have hc : ∀ᵐ q ∂volume, (J q).map (Prod.map id Prod.fst) = roleProduct D M i j ⊗ₘ H.sectR q := by
    filter_upwards [constantMarginal,eκ,eK] with q hm hq hq'
    have hm' : ConstantMarginalAt C (κ' q) (K' q) := by rw [hq,hq']; exact hm
    rw [show J q = _ from Kernel.comp_apply ..,unitArray_coeff D C i j ne hm',← Measure.compProd_const]
    exact Measure.compProd_congr (ae_of_all _ fun _ => rfl)
  have ht : ∀ᵐ q ∂volume, (J q).map (Prod.map id Prod.snd) = roleProduct D M i j ⊗ₘ G.sectR q := by
    filter_upwards [mixed,eκ] with q hm hq
    rw [show J q = _ from Kernel.comp_apply ..,unitArray_tags,hq,hm]
  let ok (t : (Plane × (A i × A j)) × PairState (Coeff b)) :=
    PairReads (linearRead (φ i t.1.2.1)) (linearRead (φ j t.1.2.2)) t.2
  have mok : MeasurableSet {t | ok t} := measurableSet_staticPairReads ((mφ i).comp measurable_snd.fst) ((mφ j).comp measurable_snd.snd)
  have hs : ∀ᵐ q ∂volume, ∀ᵐ t ∂J q, ok ((q,t.1),t.2) := by
    filter_upwards [base,constantMarginal,localReads,eκ] with q hb hm hr hq
    rw [show J q = _ from Kernel.comp_apply ..,hq]
    exact unitArray_reads D C mφ i j hb hm hr
  obtain ⟨ξ,hξ,h⟩ := exists_spatial_pairKernel volume (roleProduct D M i j) J H G hc ht mok hs
  have ac := Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure Plane)) |>.prod (product_ac_roleProduct (M := M) D i j ne)
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [ac.ae_le h,Measure.quasiMeasurePreserving_fst (ν := (M.rho D i).prod (M.rho D j)) |>.ae eK]
    with x hx he using ⟨hx.1.trans he,hx.2⟩

end
end E101.Model
