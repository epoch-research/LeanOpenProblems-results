import FormalConjecturesUtil

/-! Local graph properties used to construct a slow edge deletion budget. -/

namespace Erdos74Aux

open SimpleGraph

variable {V : Type*}

/-- Every closed walk of length at most `l` has even length. -/
def ShortEven (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.length ≤ l → Even p.length

/-- At distance at most `r` from a member of `S`. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (v : V) : Prop :=
  ∃ z ∈ S, ∃ p : G.Walk z v, p.length ≤ r

/-- A binary labeling on the ambient type is proper on a class of vertices. -/
def ProperOn (G : SimpleGraph V) (P : V → Prop) (c : V → Fin 2) : Prop :=
  ∀ ⦃x y⦄, P x → P y → G.Adj x y → c x ≠ c y

/-- All vertex sets of size at most `b` are bipartite after at most `k` edge deletions. -/
def LocalDelete (G : SimpleGraph V) (b k : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ b → ∃ D : Finset (Sym2 V), D.card ≤ k ∧
    ∃ c : V → Fin 2, ProperOn (G.deleteEdges (D : Set (Sym2 V))) (fun v => v ∈ S) c

/-- Slack bound on the short walks needed for the union of `m` radius-`r` balls. -/
def ballLimit (m r : ℕ) : ℕ := 10 ^ (m + 1) * (r + 1)

end Erdos74Aux
