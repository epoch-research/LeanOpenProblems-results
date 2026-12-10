import FormalConjecturesUtil

/-! Edge sets and packing certificates, independent of the ambient graph. -/
namespace EG
open SimpleGraph Finset
universe u
variable {V : Type u} [DecidableEq V]
abbrev ES (V : Type*) := Finset (Sym2 V)

/-- `E` is a set of ordinary (non-loop) edges on `W`. -/
def On (W : Finset V) (E : ES V) : Prop := ∀ e ∈ E, ¬ e.IsDiag ∧ e.toFinset ⊆ W

def nb (W : Finset V) (E : ES V) (v : V) := W.filter (fun w => s(v,w) ∈ E)

def Cyc (A : ES V) : Prop := ∃ (x : V) (p : (⊤ : SimpleGraph V).Walk x x), p.IsCycle ∧ p.edges.toFinset = A

def Piece (A : ES V) : Prop := Cyc A ∨ ∃ v w : V, v ≠ w ∧ A = {s(v,w)}

def Pack (E : ES V) (k : ℕ) : Prop := ∃ D : Finset (ES V), D.card ≤ k ∧
    (∀ A ∈ D, Piece A) ∧ (D : Set (ES V)).PairwiseDisjoint id ∧ D.biUnion id = E

def DenseRetire (C : ℕ) : Prop := ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (W : Finset V) (E : ES V) (X : Finset V), On W E → X ⊆ W → W.card ≤ 4 * X.card →
    (∀ x ∈ X, (W.card : ℝ) ^ (9999/10000 : ℝ) ≤ (nb W E x).card) →
    ∃ P ⊆ E, Pack P (C * W.card) ∧ ∃ T ⊆ X, W.card ≤ 10 * T.card ∧
      ∀ x ∈ T, ∀ w, s(x,w) ∈ E → s(x,w) ∈ P

end EG
