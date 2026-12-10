import Submission.EG.Tasks
import Submission.EG.Contracts

namespace EG

/-- Powers of the ambient order, in thousandths. -/
noncomputable def pw (N e : ℕ) : ℝ := (N : ℝ) ^ ((e : ℝ)/1000)

def Between (E : Edges ℕ) (X Z : Finset ℕ) : Prop := ∀ x z, s(x,z) ∈ E →
  (x ∈ X ∧ z ∈ Z) ∨ (x ∈ Z ∧ z ∈ X)

def MaxDeg (E : Edges ℕ) (S : Finset ℕ) (k : ℝ) : Prop :=
  ∀ x ∈ S, ((adjIn E x S).card : ℝ) ≤ k

/-- Output of long-path extraction in one main vertex colour of the boundary. -/
structure LongOut (N : ℕ) (E : Edges ℕ) (X Z U : Finset ℕ) (col : ℕ → Fin 3)
    (B : Finset Batch) (Q : Finset ℕ) (F A : Edges ℕ) : Prop where
  good : Batches B U col
  union_eq : batchEdges B ∪ F ∪ A = E
  dj1 : Disjoint (batchEdges B) F
  dj2 : Disjoint (batchEdges B ∪ F) A
  pins : Q ⊆ X
  frozen : Between F Q Z
  active : Between A (X \ Q) Z
  npin : (Q.card : ℝ) ≤ pw N 720
  nbat : (B.card : ℝ) ≤ pw N 997
  calls : (batchCalls B : ℝ) ≤ pw N 1560
  width : ∀ b ∈ B, (b.paths.length : ℝ) ≤ pw N 600
  load : ∀ x, (batchLoad B x : ℝ) ≤ pw N 844
  size : (A.card : ℝ) ≤ pw N 1460
  cap : ∀ x ∈ X, ((adjIn A x Z).card : ℝ) ≤ pw N 844

/-- Output of the small-edge phase, still in a single main colour of the boundary. -/
structure WedgeOut (N : ℕ) (A : Edges ℕ) (X Z U : Finset ℕ) (col : ℕ → Fin 3)
    (B : Finset Batch) (M : Edges ℕ) : Prop where
  good : Batches B U col
  union_eq : batchEdges B ∪ M = A
  dj : Disjoint (batchEdges B) M
  one : ∀ z ∈ Z, (adjIn M z X).card ≤ 1
  nbat : (B.card : ℝ) ≤ pw N 997
  calls : (batchCalls B : ℝ) ≤ pw N 1460
  width : ∀ b ∈ B, (b.paths.length : ℝ) ≤ pw N 700
  load : ∀ x, (batchLoad B x : ℝ) ≤ pw N 844

/-- Inputs for representing the remainder by a simple contracted graph. -/
structure Compressible (S U Q : Finset ℕ) (col : ℕ → Fin 3) (M : Edges ℕ) (N : ℕ) : Prop where
  onS : On M S
  Usub : U ⊆ S
  Qsub : Q ⊆ U
  ex : ∀ x ∈ U \ Q, ∀ y ∈ U, s(x,y) ∉ M
  unique : ∀ x ∈ U \ Q, ∀ y ∈ U \ Q, ∀ z ∈ S \ U, col x = col y →
    s(x,z) ∈ M → s(y,z) ∈ M → x = y
  cap : ∀ x ∈ U \ Q, ((adjIn M x S).card : ℝ) ≤ pw N 844

end EG
