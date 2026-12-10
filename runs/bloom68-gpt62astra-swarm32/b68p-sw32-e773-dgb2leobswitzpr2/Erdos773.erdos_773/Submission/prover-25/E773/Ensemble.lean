import Submission.E773.Defs
/-! Ensemble parameters and finite combinatorial input predicates. -/

namespace E773

noncomputable section
open scoped Classical Pointwise

/-- Underlying dyadic square-root parameter. `level^2` is the short spin radius M
and `level^4` is the scale of its norm D. -/
def short (level : ℕ) := level ^ 2
def height (level : ℕ) := level ^ 4
def bigN (level : ℕ) := level ^ 100000

/-- Prime representatives in the first open octant, at scale M=level².
Cardinality is specified separately via a polynomial budget. -/
structure PrimeBand (level : ℕ) where
  reps : Finset Ang
  octant : ∀ a ∈ reps, 0 < a.2 ∧ a.2 < a.1
  prime : ∀ a ∈ reps, (D a).toNat.Prime
  band : ∀ a ∈ reps, (short level : ℤ) ≤ 4 * D a ∧ D a ≤ (short level : ℤ)
  norm_inj : ∀ a ∈ reps, ∀ b ∈ reps, D a = D b → a = b

def spin (a b : Ang) : Ang := (a.1*b.1+a.2*b.2, |a.2*b.1-a.1*b.2|)

def PrimeBand.angles {l : ℕ} (B : PrimeBand l) : Finset Ang :=
  ((B.reps ×ˢ B.reps).filter fun p => p.1 ≠ p.2).image fun p => spin p.1 p.2

def PrimeBand.enough {l : ℕ} (B : PrimeBand l) (K : ℕ) : Prop := short l ≤ K * B.reps.card

/-- The root/norm input condition in the polynomial-loss form. -/
structure Piece (N K : ℕ) where
  pts : Finset Plane
  time_mem : ∀ z ∈ pts, z.1 ∈ box N
  size : pts.card ≤ K*N
  doubling : (pts - pts).card ≤ K*pts.card
  times : N ≤ K * timeCard pts

/-- A synchronized triple of time--frequency hits; U,V slots are reflected into alignment
before applying this purely combinatorial predicate. -/
def syncAt (P c k : ℤ) (t : T) (X : Finset Plane) : Prop :=
  ∃ x : T, (c*k,x) ∈ X ∧ ‖x - c • t‖ ≤ 1 / (P:ℝ)

def hit (P : ℤ) (a : Ang) (k : ℤ) (X Y Z : Finset Plane) : Prop :=
  ∃ t : T, syncAt P (D a) k t X ∧ syncAt P (U a) k t Y ∧ syncAt P (V a) k t Z

def framesOK (l K : ℕ) (A : Finset Ang) : Prop :=
  height l ≤ K*A.card ∧ ∀ a ∈ A, 0<a.2 ∧ a.2<a.1 ∧ a.1 ≤ (short l : ℤ) ∧
    (height l : ℤ) ≤ (K:ℤ)*U a ∧ (height l : ℤ) ≤ (K:ℤ)*V a ∧ IsCoprime (U a) (V a)

/-- Radius for k in the long sequence of hits; D≥height(l)/16 for the prime band. -/
def kBox (l : ℕ) : Finset ℤ := box (32 * (bigN l / height l))

def syncData (l K P : ℕ) (X Y Z : Finset Plane) : Prop :=
  ∃ A : Finset Ang, framesOK l K A ∧ ∀ a ∈ A,
    bigN l ≤ K * height l * ((kBox l).filter (fun k => hit P a k X Y Z)).card

/-- A point cloud within K/P of a line up to a small torsion factor Q. Cloud
may be in a difference set before the final subdivision into intercepts. -/
def cloud (P L K Q : ℕ) (α b : T) (X : Finset Plane) : Prop :=
  ∃ S ⊆ X, L ≤ K * timeCard S ∧
    ∀ z ∈ S, |z.1| ≤ (K*L:ℕ) ∧ ‖(Q:ℤ) • z.2 - z.1 • α - b‖ ≤ (K:ℝ)/P

end
end E773
