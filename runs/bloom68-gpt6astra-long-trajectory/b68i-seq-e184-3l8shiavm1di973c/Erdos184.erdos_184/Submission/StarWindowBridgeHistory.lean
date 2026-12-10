import Submission.StarWindowTabooBridge

/-!
# Fixed finite physical-path alphabet for actual-history kernels

Although a realized taboo changes the bulk subtype, all physical outcomes map
to this SAME finite alphabet on the original ambient graph. The already proved
finite `historyLaw` and expectation tower can therefore be used without any
conditioning on eventual success or identifying virtual edges with real ones.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridge
open FiniteLaw StarWindowFiniteKernel
variable {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Fixed finite alphabet: actual endpoints and an actual simple ambient path. -/
abbrev PathAlphabet := Σ x : A, Σ y : A, G.Path x y

def alphabetEdges (p : PathAlphabet G) : List (Sym2 A) := p.2.2.val.edges

def alphabetInterior (p : PathAlphabet G) : Finset A := pathInterior p.2.2

namespace Request
variable {G} {B : SimpleGraph V} [DecidableRel B.Adj] {φ : B →g G} {x y : A}
variable (R : Request B φ x y)

/-- A changing survivor type has disappeared from the finite outcome alphabet. -/
def alphabetLaw (D : MixingData B) : Distribution (PathAlphabet G) :=
  (R.pathLaw D).map (fun p => ⟨x, y, p⟩)

lemma alphabetLaw_edges (D : MixingData B) (e : Sym2 A) :
    (R.alphabetLaw D).prob (fun p => e ∈ alphabetEdges G p) =
      (R.pathLaw D).prob (fun p => e ∈ p.val.edges) := by
  rw [alphabetLaw, prob_map]
  rfl

lemma alphabetLaw_support (D : MixingData B) (p : PathAlphabet G)
    (hp : 0 < (R.alphabetLaw D).weight p) :
    p.1 = x ∧ p.2.1 = y ∧ p.2.2.val.length ≤ D.length + 2 ∧
      (alphabetInterior G p).card ≤ D.length + 1 ∧
        ∀ z ∈ alphabetInterior G p, ∃ v : V, φ v = z := by
  obtain ⟨q, rfl, hq⟩ := (R.pathLaw D).map_pos_iff (fun q => (⟨x, y, q⟩ : PathAlphabet G)) p |>.mp hp
  exact ⟨rfl, rfl, R.pathLaw_supported D q hq⟩

end Request
end StarWindowBridge
