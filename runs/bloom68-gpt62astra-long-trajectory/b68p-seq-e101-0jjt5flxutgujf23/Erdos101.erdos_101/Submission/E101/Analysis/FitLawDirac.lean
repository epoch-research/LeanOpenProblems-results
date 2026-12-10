import Submission.E101.Analysis.FitLawTransfer
import Submission.E101.Analysis.FitLawKernel
import Submission.E101.Analysis.FitLawSpan

/-! # From typical unmarked pair laws to a Dirac coefficient kernel

A `RowLaw` bundles static data only. Its pair projections need not *equal* the
unmarked product. Singleton domination in the reverse direction is used for
spanning; normal affinity is only on true rows. There is no covariance matrix.
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory Filter Set
noncomputable section

abbrev Coeff (b : ℕ) := Fin b → ℝ

/-- Static input after compression to the joint essential span. The four mark
spaces can differ; `R` can carry extra row variables. The direction of each
absolute-continuity hypothesis matters. -/
structure RowLaw (R : Type*) (A : Fin 4 → Type*) [MeasurableSpace R] [∀ i, MeasurableSpace (A i)] (b : ℕ) where
  σ : Measure R
  μ : ∀ i, Measure (A i)
  code : ∀ i, R → A i
  speed : ∀ i, A i → ℝ
  feature : ∀ i, A i → Coeff b
  mCode : ∀ i, Measurable (code i)
  mFeature : ∀ i, Measurable (feature i)
  pair_ac : ∀ i j, i < j → σ.map (fun r ↦ (code i r, code j r)) ≪ (μ i).prod (μ j)
  single_ac : ∀ i, μ i ≪ σ.map (code i)
  spans : EssentiallySpans μ feature
  transverse : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), speed i ab.1 ≠ speed j ab.2
  affine : ∀ᵐ r ∂σ, ∃ X Y : Coeff b, ∀ i, feature i (code i r) = Y - speed i (code i r) • X

variable {R Q : Type*} {A : Fin 4 → Type*} {b : ℕ} [MeasurableSpace R] [MeasurableSpace Q]
  [∀ i, MeasurableSpace (A i)]

/-- The random scalar for a **fixed** mark and random coefficient `c`. -/
def RowLaw.read (S : RowLaw R A b) (i : Fin 4) (a : A i) (c : Coeff b) : ℝ := dotProduct (S.feature i a) c

/-- Independence test only under the unmarked pair product, in the
conditional order of the sampler (`q` first). A guard permits cancellation of
a strictly positive transverse Jacobian. -/
def RowLaw.PairIndep (S : RowLaw R A b) (K : Kernel Q (Coeff b)) (ρ : Measure Q) : Prop :=
  ∀ i j, i < j → ∀ᵐ q ∂ρ, ∀ᵐ ab ∂(S.μ i).prod (S.μ j), S.speed i ab.1 ≠ S.speed j ab.2 →
    IndepFun (S.read i ab.1) (S.read j ab.2) (K q)

/-- All six independence tests hold for a.e. *fixed* designated tuple and
then at a.e. root. This is a transfer of pair null sets, not a product law
conditional on having made a true row. -/
theorem RowLaw.fixed_indep (S : RowLaw R A b) [∀ i, SFinite (S.μ i)] {K : Kernel Q (Coeff b)}
    [IsMarkovKernel K] {ρ : Measure Q} [SFinite ρ] (h : S.PairIndep K ρ) :
    ∀ᵐ r ∂S.σ, ∀ᵐ q ∂ρ, ∀ i j, i < j → IndepFun (S.read i (S.code i r)) (S.read j (S.code j r)) (K q) := by
  apply ae_fixed_rows S.mCode S.pair_ac (P := fun i j q ab ↦ IndepFun (S.read i ab.1) (S.read j ab.2) (K q))
  intro i j hij
  apply (ae_prod_iff_ae_ae _).mpr
  · filter_upwards [h i j hij] with q hq
    filter_upwards [hq,S.transverse i j hij] with ab hab hs using hab hs
  · let T := Q × A i × A j
    let f (u : T × Coeff b) := S.read i u.1.2.1 u.2
    let g (u : T × Coeff b) := S.read j u.1.2.2 u.2
    apply measurableSet_indepFun_kernel (K.comap (Prod.fst : T → Q) measurable_fst) (f := f) (g := g)
    all_goals have mz := S.mFeature; dsimp only [T,f,g,RowLaw.read,dotProduct]; fun_prop

/-- A finite set of true rows, *independent of the macro root*, whose
features span and whose projections are deterministic at a.e. root. -/
theorem RowLaw.fixed_spanning_tests (S : RowLaw R A b) [∀ i, SFinite (S.μ i)] {K : Kernel Q (Coeff b)}
    [IsMarkovKernel K] {ρ : Measure Q} [SFinite ρ] (h : S.PairIndep K ρ) :
    ∃ rows : Finset R, Submodule.span ℝ {z | ∃ r ∈ rows, ∃ i, z = S.feature i (S.code i r)} = ⊤ ∧
      ∀ᵐ q ∂ρ, ∀ r ∈ rows, ∀ i, AEConstant (S.read i (S.code i r)) (K q) := by
  have transRows := ae_pairs_of_domination S.mCode S.pair_ac (P := fun i j ab ↦ S.speed i ab.1 ≠ S.speed j ab.2) S.transverse
  have fixed : ∀ᵐ r ∂S.σ, ∀ᵐ q ∂ρ, ∀ i, AEConstant (S.read i (S.code i r)) (K q) := by
    filter_upwards [transRows,S.affine,S.fixed_indep h] with r hs ⟨X,Y,aff⟩ hr
    filter_upwards [hr] with q hq
    apply aeConstant_of_row (v := fun i ↦ S.speed i (S.code i r)) _ _ (X := dotProduct X) (Y := dotProduct Y) _ hq
    · intro i j e; rcases lt_trichotomy i j with hl|he|hg
      · exact (hs i j hl e).elim
      · exact he
      · exact (hs j i hg e.symm).elim
    · intro i; apply Measurable.aemeasurable; unfold RowLaw.read dotProduct; fun_prop
    · intro i; apply ae_of_all; intro c; simp only [RowLaw.read,aff i,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  obtain ⟨rows,hr,hspan⟩ := exists_spanning_rows S.mCode S.mFeature S.single_ac S.spans fixed
  exact ⟨rows,hspan,(Finset.eventually_all rows).mpr hr⟩

/-- **Dirac identification.** The coefficient law is a point mass on the
graph of one measurable field. No moments and no same-role sampler. -/
theorem RowLaw.ae_dirac (S : RowLaw R A b) [∀ i, SFinite (S.μ i)] {K : Kernel Q (Coeff b)}
    [IsMarkovKernel K] {ρ : Measure Q} [SFinite ρ] (h : S.PairIndep K ρ) :
    ∃ F : Q → Coeff b, Measurable F ∧ ∀ᵐ q ∂ρ, K q = dirac (F q) := by
  apply measurable_dirac_center
  obtain ⟨rows,hspan,hfixed⟩ := S.fixed_spanning_tests h
  filter_upwards [hfixed] with q hq
  apply dirac_of_spanning hspan; rintro _ ⟨r,hr,i,rfl⟩; exact hq r hr i

end
end E101.FitLaw
