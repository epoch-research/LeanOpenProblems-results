import Submission.CapFit
import Submission.SeqCount

/-! Path routing and the two layers of branches used to place the cap vertices. -/
namespace E571

variable {X : Type}

def Route (G : SimpleGraph X) (l : ℕ) (x y : X) (Z : Finset X) : Prop :=
  ∃ p : Seq X l, Seq.path G p ∧ Seq.first p = x ∧ Seq.last p = y ∧
    ∀ j : Fin (l+1), 0 < j.val → j.val < l → p j ∉ Z

def CanRoute (G : SimpleGraph X) (l W : ℕ) (x y : X) : Prop :=
  ∀ Z : Finset X, Z.card ≤ W → Route G l x y Z

abbrev BrushV (M i : ℕ) := Unit ⊕ (Fin M ⊕ ((Fin M × Fin M) × Fin i))

def brushNode {M i : ℕ} (a b : Fin M) (j : Fin (i+1)) : BrushV M i :=
  Fin.cases (.inr (.inl a)) (fun t => .inr (.inr ((a,b),t))) j

structure Brush (G : SimpleGraph X) (Y : Finset X) (M i : ℕ) where
  f : BrushV M i ↪ X
  spoke : ∀ a, G.Adj (f (.inl ())) (f (.inr (.inl a)))
  arm : ∀ a b (j : Fin i), G.Adj (f (brushNode a b j.castSucc)) (f (brushNode a b j.succ))
  tip : ∀ a b, f (brushNode a b (Fin.last i)) ∈ Y

end E571
