import Submission.PathAPI
/-! # Notation for colored and disjoint ribbons -/
namespace E571

def PosColored {V : Type*} {r : ℕ} (c : V → Fin (r+1)) (p : PFrame V r) := ∀ i, c (p i) = i

def FibBound {V : Type*} (k F : ℕ) (C : Finset (PFrame V (k+2))) : Prop :=
  ∀ a l (hl : 0 < l) (hk : l ≤ k) (h : a+l ≤ k+2) (x y : V),
  open Classical in (fib (C.image (seg a l h)) x y).card ≤ F

def RBleft {V : Type*} {k : ℕ} (p : PFrame V (k+2)) := p ⟨1, by omega⟩
def RBright {V : Type*} {k : ℕ} (p : PFrame V (k+2)) := p ⟨k+1, by omega⟩
def RBint {k : ℕ} (i : Fin (k+3)) := 2 ≤ i.val ∧ i.val ≤ k

def Separating {V : Type*} {k : ℕ} (Q : Finset (PFrame V (k+2))) :=
  (∀ p ∈ Q, ∀ r ∈ Q, RBleft p = RBleft r → RBright p = RBright r → p = r) ∧
  ∀ p ∈ Q, ∀ r ∈ Q, p ≠ r → ∀ i j : Fin (k+3), RBint i → RBint j → p i ≠ r j

end E571
