import Submission.PolyCore

/-! # Quantitative interfaces for the polynomial construction -/
namespace E571.Poly
open Fintype MvPolynomial

/-- Polynomial dependence for a projection of the incidence relation.  `J` indexes
all vertex coordinates and `S` indexes distinguished coordinates to retain. -/
def Projection : Prop :=
  ∀ (A X Z J S : Type) [Fintype A] [Fintype X] [Fintype Z] [Fintype J] [Fintype S],
    card J < card A * card Z + card S → ∀ (pt : Z → X → J) (key : S → J),
    ∃ P : MvPolynomial (CF A X Z ⊕ S) (ZMod 2), P ≠ 0 ∧
    ∀ {L : Type} [Field L] [Algebra (ZMod 2) L] (c : CF A X Z → L) (y : J → L),
      Function.Injective (fun z i => y (pt z i)) →
      (∀ z a, test c a (fun i => y (pt z i)) = 0) →
      MvPolynomial.eval₂ (algebraMap (ZMod 2) L) (Sum.elim c (fun s => y (key s))) P = 0

abbrev Sample (F : Rooted) := Fin (card F.E * card F.Root + 1)
abbrev Labels (F : Rooted) := Sample F × F.E
abbrev Coeff (F : Rooted) := CF F.Inn (F.E ⊕ F.E) (Labels F)

def Exclusion (F : Rooted) : Prop :=
  ∃ t : ℕ, 0<t ∧ ∃ P : MvPolynomial (Coeff F) (ZMod 2), P ≠ 0 ∧
    ∀ {L : Type} [Field L] [Algebra (ZMod 2) L] (c : Coeff F → L),
      MvPolynomial.eval₂ (algebraMap (ZMod 2) L) c P ≠ 0 → (F.power t).graph.Free (host c)

open scoped Classical in
/-- Outside any fixed exceptional polynomial hypersurface there are tables
with at least half the naive expected number of edges. -/
def Dense : Prop :=
  ∀ (A B Z : Type) [Fintype A] [Fintype B] [Fintype Z],
    0 < card B → card A ≤ card B → 0 < card Z →
    ∀ P : MvPolynomial (CF A (B ⊕ B) Z) (ZMod 2), P ≠ 0 → ∃ q0 : ℕ,
    ∀ {L : Type} [Field L] [Algebra (ZMod 2) L] [Fintype L], q0 ≤ card L →
    ∃ c : CF A (B ⊕ B) Z → L, MvPolynomial.eval₂ (algebraMap (ZMod 2) L) c P ≠ 0 ∧
      card L ^ (2 * card B) ≤ 2 * (host c).edgeFinset.card * card L ^ card A

end E571.Poly
