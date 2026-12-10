import FormalConjecturesUtil

/-!
# Auxiliary definitions for the edge-bipartization obstruction

Induced graphs with isolated exterior vertices, finite deletion profiles,
root neighborhoods, and the bounds used by the coloring construction.
-/

open SimpleGraph

namespace Erdos74Proof

universe u
variable {V : Type u}

/-- The induced graph, with vertices outside the specified set left isolated. -/
def onSet (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∈ S ∧ w ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

@[simp] theorem onSet_adj (G : SimpleGraph V) (S : Set V) (v w : V) :
    (onSet G S).Adj v w ↔ G.Adj v w ∧ v ∈ S ∧ w ∈ S := Iff.rfl

@[simp] theorem onSet_univ (G : SimpleGraph V) : onSet G Set.univ = G := by
  ext; simp

theorem onSet_le (G : SimpleGraph V) (S : Set V) : onSet G S ≤ G := by
  intro v w h; exact h.1

theorem onSet_mono {G H : SimpleGraph V} {S T : Set V}
    (hGH : G ≤ H) (hST : S ⊆ T) : onSet G S ≤ onSet H T := by
  intro v w h; exact ⟨hGH h.1, hST h.2.1, hST h.2.2⟩

/-- All induced subgraphs on at most `n` vertices are bipartite. -/
def LocallyBipartite (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ n → (onSet G (S : Set V)).IsBipartite

/-- The hereditary finite edge-deletion bound used in the construction. -/
def LocalBound (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
    ((onSet G (S : Set V)).deleteEdges (D : Set (Sym2 V))).IsBipartite

/-- A bounded edge set removes every small nonbipartite induced subgraph. -/
def SmallDeletion (G : SimpleGraph V) (L k : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ k ∧
    LocallyBipartite (G.deleteEdges (D : Set (Sym2 V))) L

noncomputable def endpoints (D : Finset (Sym2 V)) : Finset V := by
  classical
  exact D.biUnion Sym2.toFinset

/-- Neighborhoods are always measured in the original graph. -/
def nbhd (G : SimpleGraph V) (Z : Finset V) (r : ℕ) : Set V :=
  {v | ∃ z ∈ Z, ∃ p : G.Walk z v, p.length ≤ r}

/-- A deliberately generous finite consistency bound for radius covers. -/
def radiusBound (q r : ℕ) : ℕ := q + 2 ^ q * (2 * (r + 1))

/-- Scale for the cumulative-root coloring argument. -/
def scale (j : ℕ) : ℕ := radiusBound (2 * j * (j + 1)) j + 2 * (j + 1)

/-- Size bound for a branching certificate, branching over pairs of vertices. -/
def certSize (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L * L * certSize L k

end Erdos74Proof
