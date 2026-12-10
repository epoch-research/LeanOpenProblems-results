import Submission.SplitApexRationalAssembly
import Submission.OrientedThetaAdmissible

/-!
# A precise interface for the split-apex bad-admissible path library

This file only defines the finite counting statement used to separate the
common-prefix forcing proof from the open-path upper proof. No inhabitant
of `EnvelopeBadPathLibrary` is asserted here. All thresholds and the degree
cutoff are fixed before the finite host is quantified.

The internal envelope parameter `n` counts middles: its connector length is
`n+1`. Paths and goodness are the existing literal, injective ordered paths
and original-host recursive predicates from `OrientedTheta`.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false

namespace Erdos571.SplitApex
open SimpleGraph Finset

/-- All bad admissible ordered paths, with an arbitrary fixed threshold list. -/
def badAdmissiblePaths {W : Type*} [Fintype W] (G : SimpleGraph W)
    (F : ℕ → ℕ) (j : ℕ) : Finset (OrientedTheta.Path G j) :=
  univ.filter (OrientedTheta.Bad G F j)

/-- Same-envelope finite path-count input. It is only a proposition definition,
not an axiom or a claimed proof. The target has an edge so both old color labels
are used; connected edgeless parents are handled separately by the upper proof.
The forbidden graph and the threshold list are the SAME at every index.
-/
def EnvelopeBadPathLibrary : Prop :=
  ∀ (V : Type) [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool),
    (∃ x y, B.Adj x y) → ∀ n K T : ℕ, 1 ≤ K → 1 ≤ T →
      ∃ F : ℕ → ℕ, ∃ D : ℕ, 1 ≤ D ∧ F 1 = 1 ∧ (∀ i, 0 < F i) ∧
        ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W)
          [DecidableRel G.Adj] (d : ℕ),
          D ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
          G.IsBipartite → (envelope σ n).Free G →
          ∀ j : ℕ, 2 ≤ j → j ≤ n+1 →
            T * (badAdmissiblePaths G F j).card < Fintype.card W * d^j

end Erdos571.SplitApex
