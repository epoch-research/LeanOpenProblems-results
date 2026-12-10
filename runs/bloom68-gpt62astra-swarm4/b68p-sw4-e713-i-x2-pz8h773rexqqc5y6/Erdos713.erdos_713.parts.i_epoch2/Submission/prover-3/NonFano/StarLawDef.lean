import Submission.NonFano.Star

/-! # Finite weights for iid star sampling

Zero-weight configurations can be left in the sample space. These definitions do not require a probability monad or default vertices.
-/
namespace NonFano.StarTest
open Fintype Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Z : ℝ := ∑ v : V, (G.degree v : ℝ)^2

noncomputable def rootWt (y : V) : ℝ := (G.degree y : ℝ)^2 / Z G
noncomputable def leafWt (y v : V) : ℝ := if G.Adj y v then (G.degree y : ℝ)⁻¹ else 0

noncomputable def starWt {b : ℕ} (s : Star b V) : ℝ :=
  rootWt G s.center * leafWt G s.center s.red * ∏ j, leafWt G s.center (s.blue j)
noncomputable def sampleWt {r b : ℕ} (a : Sample r b V) : ℝ := ∏ i, starWt G (a i)

open scoped Classical in
noncomputable def prob {r b : ℕ} (P : Sample r b V → Prop) : ℝ :=
  ∑ a : Sample r b V with P a, sampleWt G a
open scoped Classical in
noncomputable def probStar {b : ℕ} (P : Star b V → Prop) : ℝ :=
  ∑ s : Star b V with P s, starWt G s

end NonFano.StarTest
