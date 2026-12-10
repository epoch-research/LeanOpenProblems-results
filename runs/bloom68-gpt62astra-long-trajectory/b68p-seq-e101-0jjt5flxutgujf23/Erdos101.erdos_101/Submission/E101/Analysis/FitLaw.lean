import Submission.E101.Analysis.FitLawMass
import Submission.E101.Analysis.FitLawDirac

/-! # Probabilistic identification in the majority-fit argument

Public entry point (`E101.FitLaw`), independent of sampler and Spec code.

* `ae_one_of_pair_laws` / `ae_one_of_offset_laws`: four nonzero role measures,
  six product identities, disjoint boundary budget, and the unit-square fit.
* `conull_of_pair_strips` / `conull_of_three_covectors`: whole-plane rigidity
  for three transverse strips, including a chart-free interface.
* `aeConstant_of_three_independent`: moment-free real projection rigidity.
* `RowLaw.fixed_indep`, `RowLaw.fixed_spanning_tests`, `RowLaw.ae_dirac`:
  transfer to fixed true rows, spanning selection, measurable Dirac field.
* `RowLaw.identify_fit`: both identifications for the **original** kernel,
  allowing a boundary and decoding into coefficient coordinates only on its
  finite part. Nothing is asserted about the sampler construction.

The boundary budget is `∑ blind ≤ 1-m`; see `blind_budget` and the formal
`counterexample_total_budget` for the distinction from `∑ blind ≤ 1`.

Build from `kernel/` (after `RidgeFourSlopes`):
```
./build.sh E101/Analysis/FitLaw{Strips,Transfer,Mass,Scalar,Span,Kernel,Dirac,,Audit}
```
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory Set
noncomputable section

/-- Independence of fixed readings under a pushforward is independence of
their compositions under the original law. -/
theorem indepFun_map_iff_comp {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] {μ : Measure X} {f : X → Y} {u : Y → U} {v : Y → V}
    (mf : Measurable f) (mu : Measurable u) (mv : Measurable v) :
    IndepFun u v (μ.map f) ↔ IndepFun (u ∘ f) (v ∘ f) μ := by
  simp only [indepFun_iff_measure_inter_preimage_eq_mul]
  apply forall_congr' fun s ↦ forall_congr' fun t ↦ forall_congr' fun ms ↦ forall_congr' fun mt ↦ ?_
  rw [Measure.map_apply mf ((mu ms).inter (mv mt)),Measure.map_apply mf (mu ms),Measure.map_apply mf (mv mt)]
  rfl

/-- Restore the ambient fiber after identifying a decoded law. The decoding
can have arbitrary junk values off the finite event. -/
theorem recover_dirac {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {ν : Measure X}
    [IsProbabilityMeasure ν] {finite : Set X} (ms : MeasurableSet finite) (mass : ν.real finite = 1)
    {encode : C → X} {decode : X → C} (me : Measurable encode) (md : Measurable decode)
    (inverseOn : ∀ x ∈ finite, encode (decode x) = x) {c : C} (h : ν.map decode = dirac c) :
    ν = dirac (encode c) := by
  have H : ∀ᵐ x ∂ν, x ∈ finite := (mem_ae_iff_prob_eq_one ms).mpr ((ENNReal.toReal_eq_one_iff _).mp mass)
  calc ν = ν.map id := Measure.map_id.symm
       _ = ν.map (encode ∘ decode) := Measure.map_congr (H.mono fun x hx ↦ (inverseOn x hx).symm)
       _ = (ν.map decode).map encode := (Measure.map_map me md).symm
       _ = dirac (encode c) := by rw [h,Measure.map_dirac' me]

/-- **Fit-law identification on the macro plane.** The finite and blind masses
are read from one probability kernel. The scalar pair identities and bounds
are product-a.e.; the offset representatives need only exist at typical
marks. Only after the finite event is known to have full mass is independence
of the decoded evaluations requested. `inverseOn` is only on the finite part;
neither non-escape nor concentration is built into the model. -/
theorem RowLaw.identify_fit {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]
    {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ} (S : RowLaw R A b)
    [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)] (K : Kernel Plane X) [IsMarkovKernel K]
    {finite : Set X} (mF : MeasurableSet finite) {D : Fin 4 → Set X} (mD : ∀ i, MeasurableSet (D i))
    (outside : ∀ i, D i ⊆ finiteᶜ) (disj : ∀ᵐ q, Pairwise fun i j ↦ AEDisjoint (K q) (D i) (D j))
    {encode : Coeff b → X} {decode : X → Coeff b} (me : Measurable encode) (md : Measurable decode)
    (inverseOn : ∀ x ∈ finite, encode (decode x) = x)
    {p : ∀ i, Plane → A i → ℝ}
    (line : ∀ i, ∀ᵐ a ∂S.μ i, ∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, p i q a = f (Ridge.normal (S.speed i a) q))
    (pairs : ∀ i j, i < j → ∀ᵐ u ∂volume.prod ((S.μ i).prod (S.μ j)),
      p i u.1 u.2.1 * p j u.1 u.2.2 = eventMass K finite u.1)
    (bounds : ∀ i, ∀ᵐ u ∂volume.prod (S.μ i), p i u.1 u.2 ∈ Icc 0 1 ∧
      p i u.1 u.2 - eventMass K finite u.1 ≤ eventMass K (D i) u.1)
    (fit : 3/4 ≤ ∫ q in unitSquare, eventMass K finite q)
    (ind : ∀ i j, i < j → ∀ᵐ q, eventMass K finite q = 1 → ∀ᵐ ab ∂(S.μ i).prod (S.μ j),
      S.speed i ab.1 ≠ S.speed j ab.2 → IndepFun (S.read i ab.1 ∘ decode) (S.read j ab.2 ∘ decode) (K q)) :
    (∀ᵐ q, eventMass K finite q = 1) ∧
      ∃ F : Plane → Coeff b, Measurable F ∧ ∀ᵐ q, K q = dirac (encode (F q)) := by
  have mass := ae_one_of_pair_laws (blind := fun q i ↦ eventMass K (D i) q) line S.transverse pairs bounds
    (disj.mono fun q hq ↦ blind_budget (K q) mF mD hq outside) fit
  have := Kernel.IsMarkovKernel.map K md
  have hi : S.PairIndep (K.map decode) volume := by
    intro i j hij
    filter_upwards [mass,ind i j hij] with q hq h
    filter_upwards [h hq] with ab hab hne
    rw [Kernel.map_apply K md]
    apply (indepFun_map_iff_comp md _ _).mpr (hab hne)
    all_goals unfold RowLaw.read dotProduct; fun_prop
  obtain ⟨F,mField,hF⟩ := S.ae_dirac hi
  refine ⟨mass,F,mField,?_⟩
  filter_upwards [mass,hF] with q hq hd
  rw [Kernel.map_apply K md] at hd
  exact recover_dirac mF hq me md inverseOn hd

end
end E101.FitLaw
