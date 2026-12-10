import Submission.FrameDefs713

/-! # Finite join tests for a generic ordered quadrangle -/
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.Stage
open FrameInter

variable {V : Type*} (G : SimpleGraph V)

def corner (q : Quad V) : Fin 4 → V := ![q.1, q.2.1, q.2.2.1, q.2.2.2]

def side (q : Quad V) : Fin 6 → V :=
  let B := labels G q
  ![B.ab, B.cd, B.ac, B.bd, B.ad, B.bc]

def diag (q : Quad V) : Fin 3 → V :=
  let B := labels G q
  ![B.X, B.Y, B.Z]

def good (x y : V) : Prop := x ≠ y ∧ ¬ G.Adj x y ∧ uc G x y

def cgood (q : Quad V) := ∀ i j : Fin 4, i ≠ j → good G (corner q i) (corner q j)

def sgood (q : Quad V) := ∀ i j : Fin 6, i ≠ j → good G (side G q i) (side G q j)

def dgood (q : Quad V) := ∀ i j : Fin 3, i ≠ j → good G (diag G q i) (diag G q j)

def cdgood (q : Quad V) := ∀ (i : Fin 4) (j : Fin 3), good G (corner q i) (diag G q j)

def mass [Fintype V] : ℕ := ∑ p : V × V, if good G p.1 p.2 then 0 else 1+(G.commonNeighbors p.1 p.2).ncard

def bad [Fintype V] (pred : Quad V → Prop) (f g : Quad V → V) :=
  univ.filter fun q => pred q ∧ ¬ good G (f q) (g q)

/-- Common coarse finite error budget for each of the finitely many failed tests. -/
def bound [Fintype V] (m : ℕ) := mass G * (Fintype.card V + m^2)^2

end Erdos713.Stage
