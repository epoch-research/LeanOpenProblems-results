import FormalConjecturesUtil

/-! Auxiliary definitions for local repairs and two-colorings. -/
namespace E74

variable {V : Type*}

/-- There is a two-coloring on the indicated part of the graph. -/
def TwoOn (G : SimpleGraph V) (U : Set V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃v w : V⦄, v ∈ U → w ∈ U → G.Adj v w → c v ≠ c w

/-- Vertices reachable from the centers by a walk of length at most `d`. -/
def ball (G : SimpleGraph V) (X : Finset V) (d : ℕ) : Set V :=
  {v | ∃ x ∈ X, ∃ p : G.Walk x v, p.length ≤ d}

/-- An upper bound on the size of a witness for the neighborhood of `m` centers. -/
def testSize (m d : ℕ) : ℕ := 100 * (m+1)^2 * (d+1)

/-- Bound on the cumulative number of centers at stage `i`. -/
def centerBound (i : ℕ) : ℕ := 2*(i+1)^2

/-- How large a set should be locally two-colorable after `i` edge deletions. -/
def radius (i : ℕ) : ℕ := i + testSize (centerBound (i+1)) (i+1)

/-- Size bound from branching on pairs of vertices of a bad `r`-vertex set. -/
def witnessSize (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k+1 => r + r*r*witnessSize r k

end E74
