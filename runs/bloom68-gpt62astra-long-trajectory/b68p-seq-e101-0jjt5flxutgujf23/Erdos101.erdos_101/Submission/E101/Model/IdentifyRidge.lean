import Submission.E101.Model.IdentifyDirac
import Submission.E101.Model.IdentifyJet
import Submission.E101.Field.Gauge

/-! # From a Dirac coefficient field to its typical-code ridge identities -/
namespace E101.Model
open MeasureTheory Measure ProbabilityTheory Radial Stationary
noncomputable section
variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}
  {S : FitLaw.RowLaw R A b} [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)]
  {hs : ∀ i, Measurable (S.speed i)} {K : Kernel Plane (Fiber (Coeff b))}
  {L : ∀ i, Kernel (ℝ × A i) JetSample.Jet} [∀ i, IsMarkovKernel (L i)]
  {F : Plane → Coeff b}

/-- In mark-first order, the *given* scalar kernel is the prescribed Dirac
for a.e. plane point. We forget a partner under its original product law,
not by testing an arbitrary pair on a designated row. -/
theorem PairCouplings.ae_scalar_dirac (c : PairCouplings S hs K L) (mF : Measurable F)
    (field : ∀ᵐ q, K q = dirac (finite (F q))) : ∀ i, ∀ᵐ a ∂S.μ i, ∀ᵐ q,
    JetSample.scalarAt (hs i) (L i) (q,a) = dirac (finite (S.read i a (F q))) := by
  let P i (q : Plane) (a : A i) := JetSample.scalarAt (hs i) (L i) (q,a) = dirac (finite (S.read i a (F q)))
  have unary := ae_unary_of_pair_tests (μ := S.μ) (P := P) (by
    intro i j hij
    filter_upwards [field,ae_ae_of_ae_prod (c i j hij)] with q hF hq
    exact hq.mono fun ab h => h.scalars_of_dirac hF)
  intro i
  apply (ae_ae_comm (p := fun q a => P i q a) ?_).mp (unary i)
  apply measurableSet_scalarAt_dirac (hs i) (L i) measurable_id
  exact (continuous_fst.dotProduct continuous_snd).measurable.comp
    (((S.mFeature i).comp measurable_snd).prodMk (mF.comp measurable_fst))

/-- The jet law is itself a finite point mass for a.e. offset of a typical
mark. All times use its two coefficients in intercept/slope order. -/
theorem PairCouplings.ae_jetCenter (c : PairCouplings S hs K L) (mF : Measurable F)
    (field : ∀ᵐ q, K q = dirac (finite (F q))) : ∀ i, ∀ᵐ a ∂S.μ i, ∀ᵐ H : ℝ,
    L i (H,a) = dirac (finite (jetCenter (L i) (H,a))) ∧ ∀ᵐ t : ℝ,
      S.read i a (F (t,H+S.speed i a*t)) = jetCenter (L i) (H,a) 0 + t*jetCenter (L i) (H,a) 1 := by
  intro i
  filter_upwards [c.ae_scalar_dirac mF field i] with a ha
  exact jetCenter_on_offsets (hs i) (L i) a ((linearRead (S.feature i a)).continuous_of_finiteDimensional.measurable.comp mF) ha

/-- On the original joint offset/mark base, the given jet kernel itself
agrees a.e. with the finite Dirac kernel at its measurable center. -/
theorem PairCouplings.ae_dirac_jet (c : PairCouplings S hs K L) (mF : Measurable F)
    (field : ∀ᵐ q, K q = dirac (finite (F q))) (i : Fin 4) :
    ∀ᵐ u ∂(volume : Measure ℝ).prod (S.μ i), L i u = dirac (finite (jetCenter (L i) u)) := by
  have hm := FitLaw.measurableSet_eq_finiteKernel (L i)
    (Kernel.deterministic _ (continuous_finite.measurable.comp (measurable_jetCenter (L i))))
  apply (ae_prod_iff_ae_ae hm).mpr
  apply (ae_ae_comm (p := fun H a => L i (H,a) = dirac (finite (jetCenter (L i) (H,a)))) hm).mpr
  exact (c.ae_jetCenter mF field i).mono fun _ ha => ha.mono fun _ h => h.1

/-- Measurable slope and intercept representatives for the original `F`.
No claim is made about restricting a plane-a.e. identity to a specified line. -/
theorem PairCouplings.ridge_of_dirac (c : PairCouplings S hs K L) (mF : Measurable F)
    (field : ∀ᵐ q, K q = dirac (finite (F q))) : ∀ i, ∀ᵐ a ∂S.μ i, Gauge.HasRidge F (S.speed i a) (S.feature i a) := by
  intro i
  filter_upwards [c.ae_jetCenter mF field i] with a ha
  have m (j : Fin 2) : Measurable (fun H : ℝ => jetCenter (L i) (H,a) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp ((measurable_jetCenter _).comp measurable_prodMk_right)
  exact Gauge.hasRidge_of_linewise mF (m 0).aemeasurable (m 1).aemeasurable (ha.mono fun _ h => h.2)

end
end E101.Model
