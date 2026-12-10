import Submission.HN.ArchProjectLimits
import Submission.HN.Arch

open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
namespace HNFormal

namespace ArchProject
open HNAudit

/-- The two branch inputs for the *same* (unnormalized) cyclic spectral measure. -/
def momentBranch (μ : Measure MomentDual) [IsFiniteMeasure μ]
    (hi : ∀ u : O0.K, ‖(u:ℂ)‖ = 1 → μ.map (MomentDual.rotate u) = μ) : BranchData μ where
  residual := momentZeroBranch MomentDual.toCharacter
  meas := measurableSet_momentZeroBranch _ MomentDual.measurable_eval
  phase z f := (AddCircle.toCircle (MomentDual.archExtension f z) : ℂ)
  measurable z := (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable.comp
    (MomentDual.measurable_archExtension.comp (measurable_id.prodMk measurable_const))
  bounded _ _ := (Circle.norm_coe _).le
  continuous f := (AddCircle.continuous_toCircle.comp (MomentDual.continuous_archExtension f)).subtype_val
  agree a := (MomentDual.ae_eq_archExtension_restrict_nonzeroBranch μ hi).mono fun f h ↦
    congrArg (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) (h a).symm
  gram a b := by
    refine (residual_pair_correlation μ MomentDual.toCharacter MomentDual.measurable_eval
      (MomentDual.rotationInvariant hi) b a).trans ?_
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]

/-- Representative of the spectral vector before applying the cyclic isometry. -/
lemma momentBranch_ordinary_ae (μ : Measure MomentDual) [IsFiniteMeasure μ]
    (hi : ∀ u : O0.K, ‖(u:ℂ)‖ = 1 → μ.map (MomentDual.rotate u) = μ) (z : ℂ) :
    ⇑((momentBranch μ hi).ordinary z) =ᵐ[μ] (momentZeroBranch MomentDual.toCharacter)ᶜ.indicator
      (fun f : MomentDual ↦ (AddCircle.toCircle (f.archExtension z) : ℂ)) :=
  cutLp_ae μ (momentBranch μ hi).meas.compl _ ((momentBranch μ hi).mem_phase z)

end ArchProject

namespace O0
open ArchProject
variable {k : ℕ} {ν : Measure (Coloring k)} [IsFiniteMeasure ν]

/-- O4b in the coloring Hilbert space. All labels use precisely the same rational
sampling array. The second endpoint in the edge assertion is still algebraic. -/
theorem exists_arch_field (h : InvariantProperLaw ν) :
    ∃ C : Fin k → ℂ → Lp ℂ 2 ν, (∀ i, Continuous (C i)) ∧
      (∀ i (x : K), Tendsto (avgSite ν i x) atTop (𝓝 (C i (x:ℂ)))) ∧
      (∀ i (x u : K), ‖u‖ = 1 → inner ℂ (C i (x:ℂ)) (C i ((x+u:K):ℂ)) = 0) := by
  have one (i : Fin k) : ∃ G : ℂ → Lp ℂ 2 ν, Continuous G ∧
      (∀ x : K, Tendsto (avgSite ν i x) atTop (𝓝 (G x))) ∧
      (∀ x u : K, ‖u‖ = 1 → inner ℂ (G x) (G ((x+u:K):ℂ)) = 0) := by
    obtain ⟨μ,hm,_,hi,V,hV⟩ := root_cyclic_spectralMeasure h i
    let : IsFiniteMeasure μ := hm
    exact ⟨fun z ↦ V ((momentBranch μ hi).ordinary z), (momentBranch μ hi).field_spec h i V hV⟩
  choose C hc hlim he using one
  exact ⟨C, hc, hlim, he⟩

end O0
end HNFormal
