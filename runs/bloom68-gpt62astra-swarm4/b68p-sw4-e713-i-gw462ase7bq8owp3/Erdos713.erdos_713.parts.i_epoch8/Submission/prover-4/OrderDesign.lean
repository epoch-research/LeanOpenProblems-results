import Submission.OrderFrame

/-! # Label orders used for the square-free quadrangle count -/

namespace Cap713.OrderDesign
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

abbrev Quad (n : ℕ) := Fin 4 → Fin n

variable {n : ℕ} (X : SimpleGraph (Fin n))

def Joins (x y : Fin n) : Prop := ∃ L, X.Adj x L ∧ X.Adj y L

def join (x y : Fin n) : Fin n := if h : Joins X x y then h.choose else x

theorem join_spec {x y : Fin n} (h : Joins X x y) : X.Adj x (join X x y) ∧ X.Adj y (join X x y) := by
  simpa [join, h] using h.choose_spec

def missing : Finset (Fin n × Fin n) := univ.filter (fun p ↦ ¬ Joins X p.1 p.2)

def ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]

def opposite : Fin 3 → Fin 6 × Fin 6 := ![(0,1),(2,3),(4,5)]

def side (q : Quad n) (i : Fin 6) : Fin n := join X (q (ends i).1) (q (ends i).2)

def diagonal (q : Quad n) (i : Fin 3) : Fin n :=
  join X (side X q (opposite i).1) (side X q (opposite i).2)

def point (q : Quad n) : Fin 7 → Fin n := ![q 0, q 1, q 2, q 3,
  diagonal X q 0, diagonal X q 1, diagonal X q 2]

/-- Nondegenerate joined-and-met quadrangle. -/
structure Base (q : Quad n) : Prop where
  branches : Injective q
  sideAdj : ∀ i, X.Adj (q (ends i).1) (side X q i) ∧ X.Adj (q (ends i).2) (side X q i)
  sides : Injective (side X q)
  diagAdj : ∀ i, X.Adj (diagonal X q i) (side X q (opposite i).1) ∧
      X.Adj (diagonal X q i) (side X q (opposite i).2)

/-- Fold-screen and all three diagonal joins: these will force a Fano diagram if `N` is forbidden. -/
structure Ready (q : Quad n) : Prop extends Base X q where
  meets : ∀ i j, i ≠ j → Joins X (diagonal X q i) (diagonal X q j)
  nonadj : ∀ i j, ¬ X.Adj (point X q i) (point X q j)

def bases : Finset (Quad n) := univ.filter (Base X)
def readies : Finset (Quad n) := univ.filter (Ready X)

end
end Cap713.OrderDesign
