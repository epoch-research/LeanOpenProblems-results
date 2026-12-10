import Mathlib

namespace DSSCounter.Flow

/-- Terminal histories in a complete binary decision tree. One coordinate per leaf;
its distinguished leaf is the header, and the other slots store split differences. -/
def Leaf : ℕ → Type
  | 0 => Unit
  | n+1 => Leaf n ⊕ Leaf n

def instD : (n : ℕ) → DecidableEq (Leaf n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => letI := instD n; inferInstanceAs (DecidableEq (Leaf n ⊕ Leaf n))

instance (n : ℕ) : DecidableEq (Leaf n) := instD n

def instF : (n : ℕ) → Fintype (Leaf n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := instF n; inferInstanceAs (Fintype (Leaf n ⊕ Leaf n))

instance (n : ℕ) : Fintype (Leaf n) := instF n

def root : (n : ℕ) → Leaf n
  | 0 => ()
  | n+1 => Sum.inl (root n)

def score : (n : ℕ) → Leaf n → ℤ
  | 0, _ => 0
  | n+1, i => Sum.elim (fun j => score n j + 1) (fun j => score n j - 1) i

/-- Left/right Haar split on the two child flow totals. -/
def splitRow (n : ℕ) : Leaf (n+1) → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- Leaf flow -> header of cost `w` and signed differences of sibling flows. -/
noncomputable def haar : (n : ℕ) → (Leaf n → ℤ) → Matrix (Leaf n) (Leaf n) ℤ
  | 0, w => fun _ j => w j
  | n+1, w => (((Matrix.fromBlocks (haar n (fun _ => 1)) 0 0 (haar n (fun _ => 1))).updateRow
      (Sum.inr (root n)) (splitRow n)).updateRow (Sum.inl (root n)) w)

theorem card_leaf : ∀ n, Fintype.card (Leaf n) = 2 ^ n
  | 0 => by decide
  | n+1 => by change Fintype.card (Leaf n ⊕ Leaf n) = _; rw [Fintype.card_sum, card_leaf n, pow_succ]; omega

end DSSCounter.Flow
