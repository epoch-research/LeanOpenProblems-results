import Submission.StarWindowGap
import Submission.StarWindowBernoulli

/-!
# Actual survivor types and puncture events

All masks retain their full original label set. Degrees in `Good` are compared
with the original reference degrees; the gap is on the actual survivor subtype,
not on an ambient graph with artificial isolated vertices.
-/

open scoped BigOperators Classical
noncomputable section
namespace StarWindowPuncture
open StarWindow
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full selected mask in the original Bernoulli assignment. -/
def selected (x : V → Bool) : Finset V := Finset.univ.filter (fun v => x v = true)

@[simp] lemma mem_selected (x : V → Bool) (v : V) :
    v ∈ selected x ↔ x v = true := by simp [selected]

/-- The actual surviving labels. -/
abbrev Survivor (Z : Finset V) := {v : V // v ∉ Z}

/-- Vertex deletion as a graph on the surviving subtype. -/
abbrev survivorGraph (G : SimpleGraph V) (Z : Finset V) : SimpleGraph (Survivor Z) :=
  G.induce {v | v ∉ Z}

/-- Local full-mask data, without any probability or existence oracle. -/
structure MaskControl (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Finset V) (epsilon rho : ℝ) : Prop where
  spectral : ∀ f : V → ℝ, smoothedMask G Z f ≤ epsilon * energy G f
  row : ∀ v, maskDegree G Z v ≤ rho * (G.degree v : ℝ)

/-- The physical puncture event, measured on the actual surviving subtype. -/
structure Good (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Finset V) (gamma retention : ℝ) : Prop where
  nonempty : Nonempty (Survivor Z)
  degree : ∀ v : Survivor Z,
    retention * (G.degree (v : V) : ℝ) ≤ ((survivorGraph G Z).degree v : ℝ)
  gap : HasGap (survivorGraph G Z) gamma

end StarWindowPuncture
