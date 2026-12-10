import Submission.Densification

namespace Erdos571.Corridor
open SimpleGraph Finset Function
variable {V : Type*} {l k : ℕ}

abbrev Seq (V : Type*) (l : ℕ) := Fin (l+1) → V

def IsWalk (G : SimpleGraph V) (p : Seq V l) :=
  ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

def slice (p : Seq V l) (i j : ℕ) (hij : i+j≤l) : Seq V j :=
  fun t => p ⟨i+t.val, by omega⟩

def Avoids (bad : (j : ℕ) → Finset (Seq V j)) (q : ℕ) (p : Seq V l) : Prop :=
  ∀ (i j : ℕ) (hij : i+j ≤ l), 2 ≤ j → j ≤ q → slice p i j hij ∉ bad j

noncomputable def eligible [Fintype V] (G : SimpleGraph V) (bad : (j : ℕ) → Finset (Seq V j))
    (q l : ℕ) : Finset (Seq V l) := open Classical in
  univ.filter fun p => IsWalk G p ∧ Injective p ∧ Avoids bad q p

noncomputable def pin [Fintype V] (P : Finset (Seq V l)) (x y : V) : Finset (Seq V l) :=
  open Classical in P.filter fun p => p 0 = x ∧ p (Fin.last l) = y

/-- Bounds on the distinct slices seen between prescribed pins within a family of long paths. -/
noncomputable def SliceBound [Fintype V] (P : Finset (Seq V l)) (k M : ℕ) : Prop := open Classical in
  ∀ (i j : ℕ) (hij : i+j ≤ l), 1 ≤ j → j ≤ k → ∀ x y : V,
    (pin (P.image fun p => slice p i j hij) x y).card ≤ M

abbrev atL (p : Seq V (k+2)) := p ⟨1, by omega⟩
abbrev atR (p : Seq V (k+2)) := p ⟨k+1, by omega⟩

/-- An ordinary auxiliary relation with disjoint supporting paths for all edges. -/
structure Core [Fintype V] (G : SimpleGraph V) (k : ℕ) where
  hubL : V
  hubR : V
  role : V → Fin (k+3)
  P : Finset (Seq V (k+2))
  roles : ∀ p ∈ P, ∀ i, role (p i) = i
  walks : ∀ p ∈ P, IsWalk G p
  hubs : ∀ p ∈ P, p 0 = hubL ∧ p (Fin.last (k+2)) = hubR
  unique_edge : ∀ p ∈ P, ∀ q ∈ P, atL p = atL q → atR p = atR q → p = q
  unique_middle : ∀ p ∈ P, ∀ q ∈ P, ∀ i : Fin (k+3), 2 ≤ i.val → i.val ≤ k → p i = q i → p = q

end Erdos571.Corridor
