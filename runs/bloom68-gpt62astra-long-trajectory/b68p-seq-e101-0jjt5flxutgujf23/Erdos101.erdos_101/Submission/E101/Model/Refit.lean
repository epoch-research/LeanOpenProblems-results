import Submission.E101.Model.RefitFinish
import Submission.E101.Model.GaugeChart
import Submission.E101.Model.Compare
import Submission.E101.Model.Identify

/-!
# Majority choice and final refit

* `Refit.exists_choice` chooses the least fitting integer exponent and one
  lab polynomial. `Refit.area_cells` gives the literal finite-list formula;
  `Choice.coeff` is the input to `actualSeed`.
* `Refit.tag`, `Refit.tests J` and `Refit.integrable_tests J μ` can be
  supplied directly to `exists_sceneSample`. On its original extraction,
  `Refit.finite_mass` gives the fit hypothesis of `PairCouplings.exists_qpoly`.
* `GaugeField.onGraph_of_dirac` and `Refit.graph_inMeasure` give the local
  full-norm comparison for the identified (possibly adaptive) polynomial.
  `Refit.lab_tracks_constant`, `Refit.eventually_refits` and `Refit.not_onGraph`
  use **one** translated dilation to contradict minimality at half the radius.
* `GaugeField.outside_of_ne_gauge` is the composed physical-frame endpoint.

With the sampler, gauge chart, comparison and identification prerequisites built:
```
./build.sh E101/Model/Refit{Grid,Choice,Mass,Poly,Probe,Graph,Lab,Finish,,Audit}
```
-/
namespace E101.Model.GaugeField
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Filter
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] [∀ k, TopologicalSpace (A k)] [∀ k, PolishSpace (A k)] [∀ k, BorelSpace (A k)]
  {b r : ℕ} {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
  {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

include G

/-- If no outside direction exists, the *entire* framed space consists of actual
padded polynomial substitutions, almost surely. Seeds are chosen after the preliminary
sampler's good event; the polynomial from identification only after its further extraction. -/
theorem outside_or_gauge (phys : F.Physical μ X) (pure : PureCarriers S.law) :
    (∃ ν : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F ν) ∨
      ∀ᵐ z ∂μ, LinearMap.range (F.synth z) = S.gens.space z := by
  classical
  rcases G.before_sampler with out | clean
  · exact Or.inl out
  right
  let I := G.toLinearChart
  obtain ⟨t,ht,good⟩ := exists_sceneSample D M F phys Refit.tag (Refit.tests I) (Refit.integrable_tests I μ)
  let N (n : ℕ) := (t n).factorial
  have pos n : 0 < N n := Nat.factorial_pos _
  filter_upwards [good,ae_all_iff.mpr G.ae_shift,G.ae_range_iff,G.represents] with z hz cov range rep
  have allIn (u : Coeff r) : u ∈ LinearMap.range (I.map z) := by
    by_contra hu
    let c (n : ℕ) := Classical.choice (Refit.exists_choice F z u (I.map z) (pos n) hu)
    obtain ⟨s,hs,κ,L,lim⟩ := hz.2 (fun n => (c n).coeff)
    let _ := lim.spatial
    let _ := lim.jets
    have marg := clean κ lim.stationary
    have pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n).coeff) s κ Refit.tag (Refit.tests I) := lim.extra
    have fit := Refit.finite_mass G.constantChart marg pos c (fun W j => pass W (.inl j))
    have pairs := lim.pairCouplings G.constantChart marg S.meas S.spans S.affine
    obtain ⟨P,symbol,identified⟩ := pairs.exists_qpoly pure fit
    let B : S.E := ⟨P,symbol⟩
    have graph := G.onGraph_of_dirac marg B identified
    have grow : Tendsto (fun n => (N (s n) : ℝ)) atTop atTop := tendsto_factorialScale.comp (ht.comp hs).tendsto_atTop
    exact Refit.not_onGraph I pos grow c pass (lim.stationary.mono fun _ h => h.1) cov B graph
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩; exact (range u).mp (allIn u)
  · rw [S.gens_space]; rintro _ ⟨P,rfl⟩; exact ⟨_,rep P⟩

/-- One step of the outside-ray argument on a purified drawing. The extension is
an ergodic probability over the original base, and its vector line is in `W`, not
just the projectivization of a quotient by the gauge. -/
theorem outside_of_ne_gauge (phys : F.Physical μ X) (pure : PureCarriers S.law)
    {W : Ω → Submodule ℝ Profile} (frame : F.Frames μ W) (ne : ¬ W =ᵐ[μ] S.gens.space) :
    ∃ ν : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F ν ∧
      ∀ᵐ u ∂(ν : Measure (Ω × Directions r)), F.synth u.1 u.2.val ∈ W u.1 ∧ F.synth u.1 u.2.val ∉ S.gens.space u.1 := by
  obtain ⟨ν,out⟩ := (G.outside_or_gauge phys pure).resolve_right (fun equal => ne (by
    filter_upwards [frame,equal] with z h e using h.2.symm.trans e))
  exact ⟨ν,out,out.mem_notMem frame⟩

end
end E101.Model.GaugeField
