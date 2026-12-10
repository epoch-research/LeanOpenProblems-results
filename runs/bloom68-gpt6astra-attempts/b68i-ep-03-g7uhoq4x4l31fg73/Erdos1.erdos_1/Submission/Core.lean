import FormalConjecturesUtil

/-! Shared definitions for the finite-tree counterexample construction. -/

namespace DSSCounterexample

/-- Integer vectors in the closed ternary cube. -/
def Ternary {ι : Type*} (v : ι → ℤ) : Prop := ∀ i, |v i| ≤ 1

/-- Append a balancing coordinate to a square matrix, as its first column. -/
def augment {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin d) (Fin (d + 1)) ℤ :=
  fun i => Fin.cons (-∑ j, M i j) (M i)

/-- No nonzero integral row combination lies in the ternary cube. -/
def NoSmallRow {d e : ℕ} (B : Matrix (Fin d) (Fin e) ℤ) : Prop :=
  ∀ v : Fin d → ℤ, Ternary (Matrix.vecMul v B) → v = 0

/-- The subset-sum predicate used in the statement. -/
def SumDistinct (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧
    Function.Injective (fun (S : A.powerset) => S.val.sum id)

/-- A full binary decision tree, with a Boolean mark on each leaf. -/
inductive DecisionTree where
  | leaf : Bool → DecisionTree
  | fork : DecisionTree → DecisionTree → DecisionTree
  deriving DecidableEq

namespace DecisionTree

/-- Fair-routing mass of the marked leaves. -/
def mass : DecisionTree → ℚ
  | .leaf b => if b then 1 else 0
  | .fork p m => (mass p + mass m) / 2

/-- All marked leaves have the specified signed path height. The first child
is the positive branch and the second is the negative branch. -/
def Good : DecisionTree → ℤ → Prop
  | .leaf b, h => b = true → h = 0
  | .fork p m, h => Good p (h - 1) ∧ Good m (h + 1)

end DecisionTree
end DSSCounterexample
