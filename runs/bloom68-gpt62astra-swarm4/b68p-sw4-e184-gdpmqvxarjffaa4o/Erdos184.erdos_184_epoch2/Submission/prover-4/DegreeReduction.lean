import Submission.CFSSample
import Submission.CFSRouter
import Submission.CFSCuts
import Submission.CFSClosure
import Submission.CFSMixed
import Submission.CFSAvg

/-! The density-reduction theorem, in terms of average degree. -/
namespace EG

theorem degreeReduction {V : Type*} [DecidableEq V] :
    ∃ (C : ℕ) (a : ℝ), 0 < a ∧ a < 1 ∧
    ∀ (E : Finset (Sym2 V)) (n d : ℕ), simple E → (verts E).card ≤ n → E.card ≤ n*d →
      ∃ F ⊆ E, cost (E \ F) ≤ C*n ∧ (F.card : ℝ) ≤ (C : ℝ)*n*(1+(d : ℝ))^a := by
  apply degreeReduction_of_vertex
  obtain ⟨r₁, h₁⟩ := CFS.sampler_eventually (V := V)
  obtain ⟨r₂, h₂⟩ := CFS.routingInput_of_sampler (V := V)
  obtain ⟨K, r₃, h₃⟩ := CFS.closure_of_mixed 1 (CFS.mixed_one (V := V))
  exact CFS.vertexInput_of_robust K (max r₁ (max r₂ r₃)) fun r hr ↦
    h₃ r (by omega) (h₂ r (by omega) (h₁ r (by omega)))

end EG