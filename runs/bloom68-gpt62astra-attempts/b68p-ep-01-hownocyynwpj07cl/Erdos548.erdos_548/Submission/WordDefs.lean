import FormalConjecturesUtil

/-! Definitions for counting marked greedy scans of a parent-before-child tree order. -/
namespace Erdos548.Words

/-- On `0,...,s+1`: the first `s` parent edges and the extra edge from `0` to `s+1`. -/
def MarkAdj (s : ℕ) (p : ℕ → ℕ) (a b : ℕ) : Prop :=
  (a = 0 ∧ b = s + 1) ∨ (b = 0 ∧ a = s + 1) ∨
    ∃ i < s, (a = p i ∧ b = i + 1) ∨ (b = p i ∧ a = i + 1)

/-- An order of the marked-prefix tree and a matching of the associated parent requests. -/
structure Reorder (s : ℕ) (p : ℕ → ℕ) where
  vert : Equiv.Perm (Fin (s + 2))
  gap : Equiv.Perm (Fin (s + 1))
  par : Fin (s + 1) → Fin (s + 2)
  prev (i) : (par i).val ≤ i.val
  same (i) : (vert (par i)).val = p (gap i).val
  edge (i) : MarkAdj s p (vert (par i)).val (vert i.succ).val

variable {V : Type*}

/-- Pack a scan's accepted letters, gaps of rejected letters, and unused suffix as a word. -/
def pack {j : ℕ} (x : Fin (j + 1) → V) (a : Fin j → List V) (rest : List V) : List V :=
  x 0 :: ((List.ofFn (fun i : Fin j ↦ a i ++ [x i.succ])).flatten ++ rest)

/-- Data up to a marked letter, with `s` successes beyond the root before that letter. -/
structure Charge (G : SimpleGraph V) (p : ℕ → ℕ) (s : ℕ) where
  x : Fin (s + 2) → V
  a : Fin (s + 1) → List V
  rest : List V
  miss (i : Fin (s + 1)) (b : Fin (s + 2)) : b.val = p i.val →
    ∀ v ∈ a i, ¬ G.Adj (x b) v
  good (b c : Fin (s + 2)) : MarkAdj s p b.val c.val → G.Adj (x b) (x c)

/-- A copy of the whole tree, encoded by parent edges and its last leaf. -/
def Hosts (G : SimpleGraph V) (r : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ x : Fin (r + 2) ↪ V, ∀ a b, MarkAdj r p a.val b.val → G.Adj (x a) (x b)

/-- Re-ordered word, decodable by the new tree scan. -/
def encode {s : ℕ} {p : ℕ → ℕ} {G : SimpleGraph V} (h : Reorder s p) (c : Charge G p s) : List V :=
  pack (c.x ∘ h.vert) (c.a ∘ h.gap) c.rest

end Erdos548.Words
