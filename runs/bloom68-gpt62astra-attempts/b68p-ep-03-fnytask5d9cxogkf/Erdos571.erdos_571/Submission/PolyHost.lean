import Submission.Interpol
import Submission.SeedStep

/-! Bipartite polynomial hosts with a prescribed number of neighbors on one side.
A right vertex has some auxiliary coordinates and some output coordinates; for
fixed left vertex and auxiliary coordinates the latter are polynomial functions.
-/
namespace E571.Lower
open MvPolynomial SimpleGraph

abbrev Dim (P : Seed) := Fin (Fintype.card P.E)
abbrev Out (P : Seed) := Fin (Fintype.card P.I)
abbrev Aux (P : Seed) := Fin (Fintype.card P.E - Fintype.card P.I)
abbrev Inp (P : Seed) := Dim P ⊕ Aux P
abbrev Pt (P : Seed) (K : Type) := Dim P → K
abbrev Node (P : Seed) (K : Type) := Bool × Pt P K
abbrev Coeff (P : Seed) (m : ℕ) := Out P × Mono (Inp P) m
abbrev SizeOK (P : Seed) := Fintype.card P.I ≤ Fintype.card P.E

def split (P : Seed) (h : SizeOK P) : Out P ⊕ Aux P ≃ Dim P :=
  finSumFinEquiv.trans (finCongr (by dsimp [SizeOK] at h; omega))

def input (P : Seed) (h : SizeOK P) {K : Type} (x y : Pt P K) : Inp P → K :=
  Sum.elim x (fun u => y (split P h (.inr u)))

def formula (P : Seed) (m : ℕ) {K : Type} [CommSemiring K]
    (c : Coeff P m → K) (x : Inp P → K) (o : Out P) : K :=
  ∑ a : Mono (Inp P) m, monVal x a * c (o, a)

def dir (P : Seed) (h : SizeOK P) (m : ℕ) {K : Type} [CommSemiring K] (c : Coeff P m → K)
    (v w : Node P K) : Prop :=
  v.1 = false ∧ w.1 = true ∧ ∀ o : Out P, formula P m c (input P h v.2 w.2) o = w.2 (split P h (.inl o))

def host (P : Seed) (h : SizeOK P) (m : ℕ) {K : Type} [CommSemiring K] (c : Coeff P m → K) : SimpleGraph (Node P K) :=
  SimpleGraph.fromRel (dir P h m c)

def Fits (P : Seed) (h : SizeOK P) (m t : ℕ) {K : Type} [Field K] (c : Coeff P m → K)
    (f : (P.power t).V ↪ Node P K) : Prop :=
  ∀ e : (P.power t).E, (host P h m c).Adj (f ((P.power t).l e)) (f ((P.power t).r e))

def small (P : Seed) := Fintype.card P.E * Fintype.card P.R + 2
def degBox (P : Seed) := small P * Fintype.card P.E

def RelationFor (P : Seed) (h : SizeOK P) (i₀ : P.I)
    (R : MvPolynomial (Coeff P (degBox P) ⊕ Fin (small P)) (ZMod 2)) : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (c : Coeff P (degBox P) → K)
    (f : (P.power (small P)).V ↪ Node P K), Fits P h (degBox P) (small P) c f →
    ∀ i : Dim P, aeval (Sum.elim c (fun j : Fin (small P) => (f (.inr (j,i₀))).2 i)) R = 0

end E571.Lower
