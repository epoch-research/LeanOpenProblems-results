import Submission.ThreeSideMain

/-!
# Certified finite classification of balanced eight-vertex bipartite cores

A `Quad` records the four rows of a 4-by-4 adjacency matrix as four 4-bit
numbers. The 79 listed `keys` have certified row and column relabelings to
nine explicit isomorphism types (one type is entered twice, once transposed).
The certificate below is checked by Lean's kernel, not by `native_decide`.
The alternative to a key is a matching exceptional-degree extremal family.
-/
namespace Erdos713EightCore
structure Quad where
  a : Fin 16
  b : Fin 16
  c : Fin 16
  d : Fin 16
  deriving DecidableEq, Repr

def pop4 (x : ℕ) : ℕ := (x.testBit 0).toNat + (x.testBit 1).toNat + (x.testBit 2).toNat + (x.testBit 3).toNat

def colDeg (r : Quad) (j : ℕ) : ℕ := (r.a.val.testBit j).toNat + (r.b.val.testBit j).toNat + (r.c.val.testBit j).toNat + (r.d.val.testBit j).toNat

def highRow (r : Quad) (k : ℕ) : ℕ := (decide (k < pop4 r.a.val)).toNat + (decide (k < pop4 r.b.val)).toNat + (decide (k < pop4 r.c.val)).toNat + (decide (k < pop4 r.d.val)).toNat

def highCol (r : Quad) (k : ℕ) : ℕ := (decide (k < colDeg r 0)).toNat + (decide (k < colDeg r 1)).toNat + (decide (k < colDeg r 2)).toNat + (decide (k < colDeg r 3)).toNat

def minTwo (r : Quad) : Prop := 2 ≤ pop4 r.a.val ∧ 2 ≤ pop4 r.b.val ∧ 2 ≤ pop4 r.c.val ∧ 2 ≤ pop4 r.d.val ∧ 2 ≤ colDeg r 0 ∧ 2 ≤ colDeg r 1 ∧ 2 ≤ colDeg r 2 ∧ 2 ≤ colDeg r 3

def sorted (r : Quad) : Prop := r.a ≤ r.b ∧ r.b ≤ r.c ∧ r.c ≤ r.d

def c4 (r : Quad) : Prop := 2 ≤ pop4 (Nat.land r.a.val r.b.val) ∨ 2 ≤ pop4 (Nat.land r.a.val r.c.val) ∨ 2 ≤ pop4 (Nat.land r.a.val r.d.val) ∨ 2 ≤ pop4 (Nat.land r.b.val r.c.val) ∨ 2 ≤ pop4 (Nat.land r.b.val r.d.val) ∨ 2 ≤ pop4 (Nat.land r.c.val r.d.val)

def k33 (r : Quad) : Prop := 3 ≤ pop4 (Nat.land (Nat.land r.a.val r.b.val) r.c.val) ∨ 3 ≤ pop4 (Nat.land (Nat.land r.a.val r.b.val) r.d.val) ∨ 3 ≤ pop4 (Nat.land (Nat.land r.a.val r.c.val) r.d.val) ∨ 3 ≤ pop4 (Nat.land (Nat.land r.b.val r.c.val) r.d.val)


/-- Compare-and-swap network on four rows. It does not use adjacency. -/
def swap01 (r : Quad) : Quad := if r.a ≤ r.b then r else ⟨r.b, r.a, r.c, r.d⟩
def swap23 (r : Quad) : Quad := if r.c ≤ r.d then r else ⟨r.a, r.b, r.d, r.c⟩
def swap02 (r : Quad) : Quad := if r.a ≤ r.c then r else ⟨r.c, r.b, r.a, r.d⟩
def swap13 (r : Quad) : Quad := if r.b ≤ r.d then r else ⟨r.a, r.d, r.c, r.b⟩
def swap12 (r : Quad) : Quad := if r.b ≤ r.c then r else ⟨r.a, r.c, r.b, r.d⟩
def sortRows (r : Quad) : Quad := swap12 (swap13 (swap02 (swap23 (swap01 r))))

theorem sortRows_sorted (r : Quad) : sorted (sortRows r) := by
  rcases r with ⟨a,b,c,d⟩
  simp only [sortRows, swap01, swap23, swap02, swap13, swap12]
  split_ifs <;> simp_all [sorted] <;> omega

def keys : List Quad := [
  ⟨3, 5, 9, 14⟩,
  ⟨3, 5, 10, 12⟩,
  ⟨3, 6, 9, 12⟩,
  ⟨3, 6, 10, 13⟩,
  ⟨3, 7, 13, 14⟩,
  ⟨3, 7, 13, 15⟩,
  ⟨3, 7, 14, 15⟩,
  ⟨3, 11, 13, 14⟩,
  ⟨3, 11, 13, 15⟩,
  ⟨3, 11, 14, 15⟩,
  ⟨3, 13, 13, 14⟩,
  ⟨3, 13, 14, 14⟩,
  ⟨3, 13, 14, 15⟩,
  ⟨5, 6, 9, 10⟩,
  ⟨5, 6, 11, 12⟩,
  ⟨5, 7, 11, 14⟩,
  ⟨5, 7, 11, 15⟩,
  ⟨5, 7, 14, 15⟩,
  ⟨5, 11, 11, 14⟩,
  ⟨5, 11, 13, 14⟩,
  ⟨5, 11, 13, 15⟩,
  ⟨5, 11, 14, 14⟩,
  ⟨5, 11, 14, 15⟩,
  ⟨5, 13, 14, 15⟩,
  ⟨6, 7, 11, 13⟩,
  ⟨6, 7, 11, 15⟩,
  ⟨6, 7, 13, 15⟩,
  ⟨6, 11, 11, 13⟩,
  ⟨6, 11, 13, 13⟩,
  ⟨6, 11, 13, 14⟩,
  ⟨6, 11, 13, 15⟩,
  ⟨6, 11, 14, 15⟩,
  ⟨6, 13, 14, 15⟩,
  ⟨7, 7, 9, 14⟩,
  ⟨7, 7, 10, 13⟩,
  ⟨7, 7, 11, 12⟩,
  ⟨7, 7, 11, 13⟩,
  ⟨7, 7, 11, 14⟩,
  ⟨7, 7, 13, 14⟩,
  ⟨7, 9, 10, 12⟩,
  ⟨7, 9, 11, 14⟩,
  ⟨7, 9, 11, 15⟩,
  ⟨7, 9, 13, 14⟩,
  ⟨7, 9, 13, 15⟩,
  ⟨7, 9, 14, 14⟩,
  ⟨7, 9, 14, 15⟩,
  ⟨7, 10, 11, 13⟩,
  ⟨7, 10, 11, 15⟩,
  ⟨7, 10, 13, 13⟩,
  ⟨7, 10, 13, 14⟩,
  ⟨7, 10, 13, 15⟩,
  ⟨7, 10, 14, 15⟩,
  ⟨7, 11, 11, 12⟩,
  ⟨7, 11, 11, 13⟩,
  ⟨7, 11, 11, 14⟩,
  ⟨7, 11, 12, 13⟩,
  ⟨7, 11, 12, 14⟩,
  ⟨7, 11, 12, 15⟩,
  ⟨7, 11, 13, 13⟩,
  ⟨7, 11, 13, 14⟩,
  ⟨7, 11, 13, 15⟩,
  ⟨7, 11, 14, 14⟩,
  ⟨7, 11, 14, 15⟩,
  ⟨7, 12, 13, 15⟩,
  ⟨7, 12, 14, 15⟩,
  ⟨7, 13, 13, 14⟩,
  ⟨7, 13, 14, 14⟩,
  ⟨7, 13, 14, 15⟩,
  ⟨9, 11, 14, 15⟩,
  ⟨9, 13, 14, 15⟩,
  ⟨10, 11, 13, 15⟩,
  ⟨10, 13, 14, 15⟩,
  ⟨11, 11, 13, 14⟩,
  ⟨11, 12, 13, 15⟩,
  ⟨11, 12, 14, 15⟩,
  ⟨11, 13, 13, 14⟩,
  ⟨11, 13, 14, 14⟩,
  ⟨11, 13, 14, 15⟩,
  ⟨15, 15, 15, 15⟩,
]

def classification (r : Quad) : Prop :=
  (c4 r ∧ (highRow r 2 ≤ 2 ∨ highCol r 2 ≤ 2)) ∨
  (k33 r ∧ highCol r 3 ≤ 3) ∨ r ∈ keys

instance (r : Quad) : Decidable (sorted r) := by unfold sorted; infer_instance
instance (r : Quad) : Decidable (minTwo r) := by unfold minTwo; infer_instance
instance (r : Quad) : Decidable (c4 r) := by unfold c4; infer_instance
instance (r : Quad) : Decidable (k33 r) := by unfold k33; infer_instance
instance (r : Quad) : Decidable (classification r) := by unfold classification; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sorted_minTwo_classification (a b c d : Fin 16) : sorted ⟨a,b,c,d⟩ → minTwo ⟨a,b,c,d⟩ → classification ⟨a,b,c,d⟩ := by
  revert b c d
  fin_cases a <;> decide
#print axioms sorted_minTwo_classification
end Erdos713EightCore
