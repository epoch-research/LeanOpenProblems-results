import Submission.EG.Basic

/-! Cyclic words and their descriptions by successor permutations. -/

namespace EG

def cEdges (l : List ℕ) : List Edge := List.zipWith edge l (l.rotate 1)

def cDesc (l : List ℕ) : ℕ := (l.zip (l.rotate 2)).countP fun q => decide (q.2 < q.1)

def Fits {E : Edges} (p : Equiv.Perm E) (s : E → ℕ) : Prop :=
  ∀ i, edge (s i) (s (p i)) = i.val

noncomputable def dCount {E : Edges} (p : Equiv.Perm E) (s : E → ℕ) : ℕ :=
  (Finset.univ.filter fun i => s (p (p i)) < s i).card

def EvenDeg (W : Finset ℕ) (E : Edges) : Prop := ∀ v ∈ W, Even (nbr W E v).card

def Thick (W X : Finset ℕ) (E : Edges) : Prop :=
  ∀ x ∈ X, W.card ^ 9999 ≤ (nbr W E x).card ^ 10000

end EG
