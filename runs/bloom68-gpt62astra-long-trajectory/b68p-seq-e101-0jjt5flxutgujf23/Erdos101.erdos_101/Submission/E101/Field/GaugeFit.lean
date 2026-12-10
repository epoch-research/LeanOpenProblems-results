import Submission.E101.Field.GaugeRidge
import Submission.E101.Analysis.FitLawDirac

/-! # The row-law handoff after the measurable field has been identified

Unary ridge tests live on the four offset marginals. Forward *pair*
domination transfers them to true tuples; the reverse *singleton*
domination in `exists_spanning_rows` is used in the other direction for
spanning. At no stage do we give a true tuple a product distribution.
-/
namespace E101.Gauge
open MeasureTheory Measure FitLaw Set
noncomputable section
variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {b : ℕ} (S : RowLaw R A b) {F : Plane → Vec b}

/-- A.e. fixed true tuple: **all four** scalar readings are polynomial. -/
theorem ae_polynomialReadings (ridge : ∀ i, ∀ᵐ a ∂S.μ i, HasRidge F (S.speed i a) (S.feature i a)) :
    ∀ᵐ r ∂S.σ, ∀ i, S.feature i (S.code i r) ∈ polynomialReadings F := by
  let G (i : Fin 4) (a : A i) := HasRidge F (S.speed i a) (S.feature i a)
  have h := FitLaw.ae_pairs_of_domination S.mCode S.pair_ac (P := fun i j ab =>
    G i ab.1 ∧ G j ab.2 ∧ S.speed i ab.1 ≠ S.speed j ab.2) (fun i j hij =>
      (quasiMeasurePreserving_fst.ae (ridge i)).and ((quasiMeasurePreserving_snd.ae (ridge j)).and (S.transverse i j hij)))
  filter_upwards [h,S.affine] with r hr ⟨U,V,aff⟩
  refine polynomialReadings_of_row ?_ aff ?_
  · intro i j eqn; by_contra ne; rcases lt_or_gt_of_ne ne with hij|hji
    · exact (hr i j hij).2.2 eqn
    · exact (hr j i hji).2.2 eqn.symm
  · intro i
    by_cases e : i = 0
    · subst i; exact (hr 0 1 (by decide)).1
    · exact (hr 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm e))).2.1

/-- The spanning tuples are chosen in the row *law*. The symbol is then
recovered at typical codes from the original ridge identity, not inferred
merely from the finite spanning tests. -/
theorem exists_qpoly_of_rowLaw (ridge : ∀ i, ∀ᵐ a ∂S.μ i, HasRidge F (S.speed i a) (S.feature i a)) :
    ∃ P : QPoly b, F =ᵐ[volume] P.eval ∧ ∀ i, ∀ᵐ a ∂S.μ i, P.symbol (S.speed i a) (S.feature i a) = 0 := by
  obtain ⟨rows,good,span⟩ := FitLaw.exists_spanning_rows S.mCode S.mFeature S.single_ac S.spans
    (ae_polynomialReadings S ridge)
  obtain ⟨P,rep⟩ := exists_qpoly_of_spanning span (by rintro _ ⟨r,hr,i,rfl⟩; exact good r hr i)
  exact ⟨P,rep,fun i => (ridge i).mono fun _ h => h.symbol_eq_zero rep⟩

/-- The physical code support, not the support of the feature alone. -/
def codeSupport : Set (ℝ × Vec b) := ⋃ i, ((S.μ i).map fun a => (S.speed i a,S.feature i a)).support

/-- **Universal symbol on the code supports.** No measurability or continuity
of a choice of polynomial in a varying field/tuple is assumed. `RowLaw` does
not include measurability of `speed`, so we request it for this pushforward. -/
theorem exists_qpoly_on_support (ms : ∀ i, Measurable (S.speed i))
    (ridge : ∀ i, ∀ᵐ a ∂S.μ i, HasRidge F (S.speed i a) (S.feature i a)) :
    ∃ P ∈ QPoly.symbolSpace (codeSupport S), F =ᵐ[volume] P.eval := by
  obtain ⟨P,rep,sym⟩ := exists_qpoly_of_rowLaw S ridge
  refine ⟨P,fun c hc => ?_,rep⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  apply (P.symbol_support_iff _).mpr _ c hi
  exact (ae_map_iff ((ms i).prodMk (S.mFeature i)).aemeasurable P.isClosed_symbol.measurableSet).mpr (sym i)

end
end E101.Gauge
