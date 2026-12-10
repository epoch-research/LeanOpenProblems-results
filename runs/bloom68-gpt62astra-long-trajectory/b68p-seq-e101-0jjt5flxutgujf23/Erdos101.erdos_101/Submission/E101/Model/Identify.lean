import Submission.E101.Model.IdentifyRidge

/-! # Polynomial-field identification from pair couplings

`PairCouplings.exists_qpoly` starts from the compact coefficient kernel and
the six conditional pair experiments. The only fit input is the integrated
finite mass on the unit square. The conclusion is for the **original**
kernel, on the **whole** macro plane, with symbol on the physical code supports.

The role measures use the s-finite product/Fubini convention of `FitLaw`.
They need not be probabilities. Even a zero role is allowed: row domination
then makes all roles null, and essential spanning makes the chart trivial.

Build from `kernel/`, with the existing prerequisites compiled:
```
./build.sh E101/Model/Identify{Blind,Mass,Dirac,Jet,Ridge,,Audit}
```
-/
namespace E101.Model
open MeasureTheory Measure ProbabilityTheory Radial Stationary Gauge
noncomputable section
variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}
  {S : FitLaw.RowLaw R A b}

private theorem trivial_chart_of_zero_role {i : Fin 4} (hi : S.μ i = 0) : Subsingleton (Coeff b) := by
  have rows (j k : Fin 4) (lt : j < k) (h : (S.μ j).prod (S.μ k) = 0) : S.σ = 0 :=
    (map_eq_zero_iff ((S.mCode j).prodMk (S.mCode k)).aemeasurable).mp
      (absolutelyContinuous_zero_iff.mp (h ▸ S.pair_ac j k lt))
  have emptyRows : S.σ = 0 := by
    by_cases e : i = 0
    · subst i; exact rows 0 1 (by decide) (by simp [hi])
    · exact rows 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm e)) (by simp [hi])
  have bot := S.spans ⊥ (fun j => by
    have hj : S.μ j = 0 := absolutelyContinuous_zero_iff.mp (by simpa [emptyRows] using S.single_ac j)
    simp [hj])
  have zero (z : Coeff b) : z = 0 := (Submodule.mem_bot ℝ).mp (bot.symm ▸ Submodule.mem_top)
  exact ⟨fun z w => (zero z).trans (zero w).symm⟩

/-- **End-to-end identification.** There is one vector polynomial of total
degree at most two. Its directional symbol vanishes everywhere on the code
supports, not just on the finitely many spanning tests. No moments of
`K`, the wire jets, or their centers are required. -/
theorem PairCouplings.exists_qpoly [∀ i, SFinite (S.μ i)] {hs : ∀ i, Measurable (S.speed i)}
    {K : Kernel Plane (Fiber (Coeff b))} [IsMarkovKernel K]
    {L : ∀ i, Kernel (ℝ × A i) JetSample.Jet} [∀ i, IsMarkovKernel (L i)]
    (c : PairCouplings S hs K L) (C : PureCarriers S)
    (fit : 3/4 ≤ ∫ q in FitLaw.unitSquare, FitLaw.eventMass K JetSample.finitePart q) :
    ∃ P ∈ QPoly.symbolSpace (codeSupport S), ∀ᵐ q, K q = dirac (finite (P.eval q)) := by
  by_cases nz : ∀ i, S.μ i ≠ 0
  · let : ∀ i, NeZero (S.μ i) := fun i => ⟨nz i⟩
    obtain ⟨F,mF,field⟩ := c.exists_dirac_field C fit
    obtain ⟨P,symbol,rep⟩ := exists_qpoly_on_support S hs (c.ridge_of_dirac mF field)
    exact ⟨P,symbol,field.mp (rep.mono fun _ h e => h ▸ e)⟩
  · obtain ⟨i,hi⟩ := not_forall.mp nz
    let := trivial_chart_of_zero_role (not_ne_iff.mp hi)
    refine ⟨0,(QPoly.symbolSpace _).zero_mem,ae_of_all _ fun q => ?_⟩
    have h : id =ᵐ[K q] fun _ => finite ((0 : QPoly b).eval q) := ae_of_all _ fun _ => Subsingleton.elim ..
    simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using Measure.map_congr h

end
end E101.Model
