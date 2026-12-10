import Submission.SpineStrip
import Submission.HostRefine

/-!
# Contracts for growing a uniformly decorated spine along dense refinements

`Delivers` is an estimate for a single transition (or a two-row macro) from a fan in the
smaller graph to a large fixed output fan in the earlier graph. `Stores` is the inductive
form in which the entire suffix has already been assembled at a specified input fan.
-/

namespace Erdos571.Spine

open Filter SimpleGraph

/-- At the input of a transition the graph is `F.out`; its outputs and its actual routed
paths live in `S`. The required input buffer `M` is independent of the forbidden size `Z`.
Both stars are ordered; only the leaves have a prescribed `Bool` shore. -/
def Delivers {S : HostSeq} (F : S.Step) (b b' : Bool) (k r c t : ℕ) : Prop :=
  ∀ m' ≥ t, ∃ M ≥ t, ∀ Z : ℕ, ∀ᶠ i : ℕ in atTop,
    ∀ (A : Fan (Fin (S.n (F.index i))) M) (W : Finset (Fin (S.n (F.index i)))),
      A.fits (F.G i) → A.onSide (S.color (F.index i)) b → Disjoint A.verts W → W.card ≤ Z →
      ∃ B : Fan (Fin (S.n (F.index i))) m', B.fits (S.G (F.index i)) ∧
        B.onSide (S.color (F.index i)) b' ∧ Disjoint B.verts W ∧
          Offers (S.G (F.index i)) k r c t A B W

/-- The whole suffix (including one unadorned last state) is ready to be grown at an
input star. -/
def Stores {S : HostSeq} (F : S.Step) (b : Bool) (k r c t : ℕ) : Prop :=
  ∃ M ≥ t, ∀ Z : ℕ, ∀ᶠ i : ℕ in atTop,
    ∀ (A : Fan (Fin (S.n (F.index i))) M) (W : Finset (Fin (S.n (F.index i)))),
      A.fits (F.G i) → A.onSide (S.color (F.index i)) b → Disjoint A.verts W → W.card ≤ Z →
      ∃ (g : Fin t ↪ Fin M) (P : Strip (S.G (F.index i)) k r c t),
        P.state 0 = A.pick g ∧ Disjoint P.verts W

end Erdos571.Spine
