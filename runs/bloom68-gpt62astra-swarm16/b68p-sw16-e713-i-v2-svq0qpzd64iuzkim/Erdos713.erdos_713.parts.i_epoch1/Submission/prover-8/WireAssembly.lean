import Submission.WireRouteLeg
import Submission.WireDetourRoles

/-! # Assembling the ordinary seven-wire graph from seven resilient connections -/

namespace Erdos713.WireAssembly

open WireGraph WireRouteConcat

variable {W : Type*} {G : SimpleGraph W}

/-- Full endpoint flags; internal injectivity is separate. -/
def EndSpokes (G : SimpleGraph W) (q : Ep → W) : Prop :=
  ∀ b, Spokes G (fun s => q (b,s))

/-- Glue seven independently reroutable four-track stars on the common endpoints.
`q` identifies *all* ordinary roles of the two eight-leaf stars, without reuse. -/
theorem copyL_of_private (q : Ep ↪ W) (sp : EndSpokes G q)
    (h : ∀ j, Private (Step G) (span j + 2) 239840008 (sub q false j) (sub q true j)) :
    Nonempty (L.Copy G) := by
  obtain ⟨F, he, hw⟩ := WireGlue.exists_glue (D := D) q
    (fun j f => Wing G (span j) (sub q false j) (sub q true j) f)
    (fun j B hB => private_wing (h j) B (WireDetourRoles.budget_ordinary ▸ hB))
  have he' (b s) : F (endpoint b s) = q (b,s) := he (b,s)
  refine ⟨copyL F ?_⟩
  rintro u v h
  cases h with
  | endSpoke b a => simpa only [he'] using sp b a
  | inSpoke j i a => exact (hw j).spoke i a
  | enter j a => rw [he']; exact (hw j).enter a
  | next j i a => exact (hw j).next i a
  | exit j a => rw [he']; exact (hw j).exit a

end Erdos713.WireAssembly
