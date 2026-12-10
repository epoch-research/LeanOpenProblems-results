import Submission.Proof.PolarActualPass

/-! # Outputs of a two-ended polynomial cut at a common child radius -/
namespace Polar24.Endpoint
open Actual Polar24.Graph Finset
noncomputable section
universe u

/-- Constants fixed before the instance (no dependence on endpoint sets/edges). -/
structure Limits where
  Rmin : ℕ
  M : ℕ
  fan : ℕ
  degree : ℕ

/-- The exact child sublists, in the original edge label type. -/
structure Leaf {A B L : Type u} (I : Instance A B L) (a b kid : ℕ) where
  X : Finset A
  Y : Finset B
  E : Finset L
  subX : X ⊆ I.X
  subY : Y ⊆ I.Y
  subE : E ⊆ I.E
  ends : ∀ e ∈ E, I.src e ∈ X ∧ I.dst e ∈ Y
  sizeX : X.card ≤ kid^a
  sizeY : Y.card ≤ kid^b

open scoped Classical in
/-- Use the same graph mask, enlarged only by ignoring the first sign in blue wall sets. -/
def wall {ν L : Type u} {d : ℕ} (E : Finset L) (z : L → ν) (p : ν → Pt d) (g : Poly d) :=
  E.filter fun e => MvPolynomial.eval (p (z e)) g = 0

/-- The two nonzero wall equations separate the *entire* same-scale residual. -/
structure Result {A B L : Type u} (I : Instance A B L) {h j : ℕ} (p : A → Pt h) (q : B → Pt j)
    (a b R : ℕ) (ε η : ℝ) (z : Limits) where
  rx : Poly h
  byPoly : Poly j
  rx_ne : rx ≠ 0
  by_ne : byPoly ≠ 0
  rx_deg : rx.totalDegree ≤ z.degree
  by_deg : byPoly.totalDegree ≤ z.degree
  kid : ℕ
  pos : 1 ≤ kid
  half : 2*kid ≤ R
  comparable : R ≤ z.M * kid
  ns : ℕ
  fan : ns ≤ z.fan
  strict : Fin ns → Leaf I a b kid
  cover : (3/4:ℝ)*I.E.card ≤ (wall I.E I.src p rx).card + (wall I.E I.dst q byPoly).card +
    ∑ n, ((strict n).E.card : ℝ)
  pack : (∑ _n : Fin ns, graphPrice a b ε kid) ≤ (3/4:ℝ)*η*graphPrice a b ε R

/-- Each opposite fiber has a common bounded polynomial on each prohibited projection,
not just a relation on each of its individual sites. -/
def Available (a b h j cx cy DX DY : ℕ) (ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ z : Limits, ∀ (R : ℕ), z.Rmin ≤ R →
    ∀ {A B L : Type u} (I : Instance A B L) (p : A → Pt h) (q : B → Pt j),
    I.X.card ≤ R^a → I.Y.card ≤ R^b →
    (∀ y ∈ I.Y, Erdos1083.Trace.WallDep (fiber I.E I.src I.dst p y) (h-cx) DX) →
    (∀ x ∈ I.X, Erdos1083.Trace.WallDep (fiber I.E I.dst I.src q x) (j-cy) DY) →
    Nonempty (Result I p q a b R ε η z)

end
end Polar24.Endpoint
