import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Submission.Upper.Admissible
import Submission.Upper.ApexPathSystem

/-! Quantitative interfaces shared by the upper-bound modules. -/
namespace Erdos571.Upper

open scoped BigOperators

noncomputable def heavyCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : ℕ → ℕ) (j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : FPath G j => FPath.Heavy C j p)).card

/-- Uniformly negligible heavy paths, with an integral reciprocal error parameter.
This is a property to be proved, not an additional axiom. -/
def PathNegligible {W : Type*} (H : SimpleGraph W) (ell : ℕ) : Prop :=
  ∀ K T : ℕ, 1 ≤ K → 1 ≤ T →
    ∃ (C : ℕ → ℕ) (d₀ : ℕ), 1 ≤ C 1 ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K * d) → H.Free G →
        ∀ j : ℕ, 2 ≤ j → j ≤ ell → T * heavyCount G C j ≤ n * d ^ j

/-- A uniform upper estimate on the actual extremal number. -/
def HasUpper {W : Type*} (H : SimpleGraph W) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (SimpleGraph.extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ r

/-- Fixed complete bipartite core, with its canonical Boolean colouring. -/
def bicliqueSide (m : ℕ) : Fin m ⊕ Fin m → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- The universal two-apex subdivided biclique; `ell` counts edge-path length. -/
def universalGraph (ell m : ℕ) :=
  ApexSubdivision.graph (completeBipartiteGraph (Fin m) (Fin m))
    (bicliqueSide m) (ell - 1)

end Erdos571.Upper
