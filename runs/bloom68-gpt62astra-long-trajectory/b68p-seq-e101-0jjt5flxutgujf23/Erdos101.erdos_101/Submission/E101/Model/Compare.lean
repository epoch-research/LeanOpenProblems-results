import Submission.E101.Model.ComparePair
import Submission.E101.Model.SceneSample

/-! # Comparing the scenery and whole-list samplers

* `exists_unitPairKernel_at` retains an arbitrary identified tag kernel at a
  fixed site, with exact reconstruction of the unit-cell `crossArrayMeasure`.
* `exists_unitPairKernel` gives a measurable conditional law on `(q,(a,b))`
  and cancels the transverse Jacobian. Neither construction evaluates the
  coefficient at a blind direction to manufacture a tag.
* `pairCouplings_of_unitHits` needs only the six local validity and mixed
  measure identities. `pairCouplings_of_stationary` uses `StationaryOver`,
  `ActualReads` and `SameCrossings`. `SceneSampleLimit.pairCouplings` is the
  direct bridge from the first sampler plus `HasConstantMarginal`.

`span` and `aff` are used only to *name* the static `M.rowLaw`. In particular
no independence of the designated marks on a true row is needed or asserted.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial
open scoped ProbabilityTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Code} {gap : ℝ} {r b : ℕ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {M : StaticMarks μ X A} {F : ProfileFrame Ω r}
  {φ : ∀ i, A i → Coeff b} (D : IsDrawing μ gap X) (C : ConstantChart M φ F)
  {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))}
  {L : ∀ i, Kernel (ℝ × A i) JetSample.Jet}

/-- Pointwise-in-`q` consequence for the evaluated whole-list product. The
witness disintegrates the actual crossing experiment, not a new product
between the coefficient and the two tags. -/
theorem coupledReadings_at [∀ i, IsMarkovKernel (L i)] (mφ : ∀ i, Measurable (φ i))
    (i j : Role) (ne : i ≠ j) (q : Plane) (P : Measure (Ω × Probed r)) (k : Measure (Fiber (Coeff b)))
    (base : P.fst = μ) (constantMarginal : ConstantMarginalAt C P k)
    (localReads : ∀ᵐ u ∂P, ∀ p ∈ unitHits (X u.1) i j, FlagReads F X u.1 u.2 (p.1,i) (p.2,j))
    (mixed : unitCrossKernel D M i j ∘ₘ P = wholeCrossKernel D M L i j q) :
    ∀ᵐ ab ∂(M.rho D i).prod (M.rho D j), CoupledReadings (φ i ab.1) (φ j ab.2) k
      (JetSample.scalarAt (M.measurable_speed i) (L i) (q,ab.1)) (JetSample.scalarAt (M.measurable_speed j) (L j) (q,ab.2)) := by
  obtain ⟨ξ,_,_,h⟩ := exists_unitPairKernel_at D C mφ i j ne ((roleScalars M L i j).sectR q)
    base constantMarginal localReads (mixed.trans (wholeCrossKernel_apply ..))
  filter_upwards [h] with ab hx using ⟨ξ ab,hx.1,hx.2.1.trans (JetSample.scalarKernel_apply ..),hx.2.2⟩

/-- The six-pair conclusion from validity **only on counted indices**, and
one mixed measure identity per pair. The exceptional sites may depend on the
pair. There are no topology or standard Borel assumptions on the marks. -/
theorem pairCouplings_of_unitHits [∀ i, IsMarkovKernel (L i)] (mφ : ∀ i, Measurable (φ i))
    (span : FitLaw.EssentiallySpans (M.rho D) φ) (aff : M.AffineOnRows φ)
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) (constantMarginal : HasConstantMarginal C κ K)
    (localReads : ∀ i j, i < j → ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, ∀ p ∈ unitHits (X u.1) i j,
      FlagReads F X u.1 u.2 (p.1,i) (p.2,j))
    (mixed : ∀ i j, i < j → ∀ᵐ q ∂volume, unitCrossKernel D M i j ∘ₘ κ q =
      roleProduct D M i j ⊗ₘ (roleScalars M L i j).sectR q) :
    PairCouplings (M.rowLaw D φ mφ span aff) M.measurable_speed K L := by
  intro i j hij
  obtain ⟨ξ,_,h⟩ := exists_unitPairKernel D C mφ i j hij.ne (roleScalars M L i j) base constantMarginal
    (localReads i j hij) (mixed i j hij)
  filter_upwards [h] with x hx using ⟨ξ x,hx.1,hx.2.1.trans (JetSample.scalarKernel_apply ..),hx.2.2⟩

/-- Comparison stated in the vocabulary of the joint scenery extraction. -/
theorem pairCouplings_of_stationary [∀ i, IsMarkovKernel (L i)] (mφ : ∀ i, Measurable (φ i))
    (span : FitLaw.EssentiallySpans (M.rho D) φ) (aff : M.AffineOnRows φ)
    (stationary : StationaryOver κ μ (probedCocycle F)) (reads : ActualReads F X κ)
    (mixed : SameCrossings D M κ L) (constantMarginal : HasConstantMarginal C κ K) :
    PairCouplings (M.rowLaw D φ mφ span aff) M.measurable_speed K L := by
  have base := stationary.mono fun _ h => h.1
  exact pairCouplings_of_unitHits D C mφ span aff base constantMarginal
    (fun i j hij => (reads.unitHits M base).mono fun _ h => h.mono fun _ hu => hu i j hij.ne)
    (fun i j hij => mixed.mono fun q h => (h i j hij.ne).trans (wholeCrossKernel_apply D M L i j q))

variable [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
  {B J : Type*} [TopologicalSpace B] {R : ℕ → ℝ} {z : Ω} {c : ℕ → Coeff r} {s : ℕ → ℕ}
  {tag : C(Plane,B)} {E : J → Ω → C(B × Probed r,ℝ)}
  {D}

/-- For the **same** `κ,L` extracted by `exists_sceneSample`. The constant
marginal concerns only the coefficient; it need not extend to the probes. -/
theorem SceneSampleLimit.pairCouplings (h : SceneSampleLimit D M F R z c s κ L tag E)
    (constantMarginal : HasConstantMarginal C κ K) (mφ : ∀ i, Measurable (φ i))
    (span : FitLaw.EssentiallySpans (M.rho D) φ) (aff : M.AffineOnRows φ) :
    PairCouplings (M.rowLaw D φ mφ span aff) M.measurable_speed K L := by
  have := h.jets
  exact pairCouplings_of_stationary D C mφ span aff h.stationary h.reads h.same constantMarginal

end
end E101.Model
