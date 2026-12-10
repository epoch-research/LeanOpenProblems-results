import FormalConjecturesUtil

/-! # Weighted tree homomorphisms and word enumerators

The exponent at a role counts its lists of skipped names. A free list has series
`allWords`, and a list restricted to nonneighbors has series `skipWords`.
-/

open Finset SimpleGraph

namespace ES548
noncomputable section
variable {W V R : Type*} [Fintype W] [Fintype V] [CommSemiring R]

/-- Monomial with one name and `b u` restricted lists at each role `u`. -/
def term (X B : V → R) (b : W → ℕ) (f : W → V) : R :=
  ∏ u, X (f u) * B (f u) ^ b u

/-- Sum over all homomorphisms; square-free extraction will enforce injectivity. -/
def homPoly (T : SimpleGraph W) (G : SimpleGraph V) (X B : V → R) (b : W → ℕ) : R := by
  classical exact ∑ f : T →g G, term X B b f

def expn (T : SimpleGraph W) (v : W) : ℕ := by classical exact T.degree v - 1

def rootExp (T : SimpleGraph W) (p v : W) : ℕ := by
  classical exact T.degree v - (if v = p then 0 else 1)

/-- Sum of names at the neighbors of `x`. -/
def nbr (G : SimpleGraph V) (X : V → R) (x : V) : R := by
  classical exact ∑ y : G.neighborSet x, X (y : V)

def edgePoly (G : SimpleGraph V) (X : V → R) : R := ∑ x, X x * nbr G X x

abbrev Series (V : Type*) := MvPowerSeries V ℕ

abbrev name (x : V) : Series V := MvPowerSeries.X x

/-- All words over an alphabet `s`, by multiplicities of their letters. Each
coefficient only uses the power of total degree equal to its own degree. -/
def words (s : Finset V) : Series V :=
  fun d => MvPowerSeries.coeff d ((∑ x ∈ s, name x) ^ (d.sum fun _ n => n))

def allWords (V : Type*) [Fintype V] : Series V := words (univ : Finset V)

def skipWords (G : SimpleGraph V) (x : V) : Series V := by
  classical exact words (univ.filter fun y => ¬ G.Adj x y)

/-- Extract the coefficient with one copy of every name. -/
def topCoeff (V : Type*) [Fintype V] : Series V →+ ℕ :=
  (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun _ : V => 1))).toAddMonoidHom

end
end ES548
