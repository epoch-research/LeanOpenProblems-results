import Submission.PathBounds
import Submission.PathSlices

/-! Interfaces for bounded path multiplicity and for obstructions between two endpoint pools. -/
namespace Erdos571.PathCount
open Finset SimpleGraph
open scoped Classical

/-- An oriented length-`j` path can always be found off an arbitrary small interior blocking set. -/
def Clear {V : Type} [Fintype V] (G : SimpleGraph V) (j M : ℕ) (x y : V) : Prop :=
  ∀ Z : Finset V, Z.card ≤ M → ∃ p ∈ paths G j,
    endpoints p = (x,y) ∧ ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ Z

/-- Uniform exclusion of positive-density pools of robust path pairs in sparse forbidden-cone
hosts. All constants are independent of the number of vertices and the degree parameter. -/
def NoDense {U : Type} (H : SimpleGraph U) (k K : ℕ) : Prop :=
  ∀ (j : ℕ), 2 ≤ j → j ≤ k → ∀ C : ℕ, 1 ≤ C → ∃ M D0 : ℕ,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    D0 ≤ d → G.maxDegree ≤ K*d → H.Free G → ∀ (a : V) (A B : Finset V),
    (∀ x ∈ A, G.Adj a x) → d ≤ C*A.card → d^(j-1) ≤ C*B.card →
      ¬ (∀ b ∈ B, A.card ≤ C*(A.filter (fun x ↦ Clear G j M x b)).card)

/-- Bounded multiplicity of all slices up to length `b`. Length is measured in edges, and
positions matter (we do not sum multiplicities of slices seen at different offsets). -/
def Light {V : Type} {w : ℕ} (P : Finset (Tuple V w)) (b L : ℕ) : Prop :=
  ∀ (s l : ℕ) (h : s+l ≤ w), l ≤ b → ∀ e : V × V,
    ((P.image (fun p ↦ segment p s l h)).filter (fun q ↦ endpoints q = e)).card ≤ L

/-- Number of paths whose endpoint pair is robust to `M` forbidden vertices. -/
noncomputable def cleared {V : Type} [Fintype V] (G : SimpleGraph V) {j : ℕ}
    (P : Finset (Tuple V j)) (M : ℕ) : Finset (Tuple V j) :=
  P.filter (fun p ↦ Clear G j M (endpoints p).1 (endpoints p).2)

end Erdos571.PathCount
