import Mathlib

/-!
# Counterexample construction for the distinct subset sums bound

For an integer vector, call its coordinate sum its height. The proof has three parts:

* `Stopped`, `TreeLin`, `TreeCube`, `TreeDet`: descend a fair binary tree from height 1,
  moving by `+1` or `-1`; stop on reaching either target `±d`, or at a cutoff. Encode
  integer leaf charges by their weighted total and all child-total differences. Good
  (target) leaves have weight 1, others weight 2. If every output coordinate has
  magnitude at most 1, then up to sign the charges are nonnegative: child totals
  differing by at most 1 cannot have opposite strict signs. The weighted total then
  allows only zero or a single good leaf. The latter gives an output of height `±d`.
  The absolute determinant divided by `2^n` is `(1 + probability of a bad leaf)/2`,
  which can be made at most `3/4` for each target.
* `Blocks`, `Tiny`: form block diagonal products, choosing each new target greater
  than the previous dimension plus 1. The savings multiply. Appending the negative
  height to each output gives a lattice with no nonzero vector of maximum norm ≤ 1.
* `Triangular`, `Perturb`, `NormalKernel`, `PerturbMin`, `NormalSize`, `Lift`, `Dyadic`:
  triangularize the basis and dilate and perturb the homogenized columns. The
  perturbation makes the columns part of a unimodular basis while retaining a large
  minimum. The cofactor normal therefore has no nonzero short integer relation.
  Binary multiples of its absolute coordinates give a sum-distinct set, transferring
  the arbitrarily small determinant ratios to arbitrarily small `N / 2^A.card`.
-/
namespace HeightConstruction

abbrev IMat (m : ℕ) := Matrix (Fin m) (Fin m) ℤ

def Small {ι : Type*} (x : ι → ℤ) : Prop := ∀ i, |x i| ≤ 1

def Protected {m : ℕ} (d : ℕ) (B : IMat m) : Prop :=
  ∀ z, Small (B.mulVec z) → z = 0 ∨ |∑ i, B.mulVec z i| = (d : ℤ)

def HomMin {m : ℕ} (B : IMat m) : Prop :=
  ∀ z, Small (B.mulVec z) → |∑ i, B.mulVec z i| ≤ 1 → z = 0

inductive HTree where
  | leaf (good : Bool)
  | node (plus minus : HTree)

noncomputable def HTree.bad : HTree → ℝ
  | .leaf good => if good then 0 else 1
  | .node l r => (l.bad + r.bad) / 2

def HTree.Safe (d : ℕ) (h : ℤ) : HTree → Prop
  | .leaf good => good = true → |h| = (d : ℤ)
  | .node l r => l.Safe d (h+1) ∧ r.Safe d (h-1)

def HeightBlocks : Prop := ∀ d : ℕ, 2 ≤ d → ∃ (n : ℕ) (B : IMat n),
  B.det ≠ 0 ∧ Protected d B ∧ (B.det.natAbs : ℝ) ≤ (3/4 : ℝ) * 2^n

def TinyMatrices : Prop := ∀ c : ℝ, 0 < c → ∃ (m : ℕ) (B : IMat m),
  B.det ≠ 0 ∧ HomMin B ∧ (B.det.natAbs : ℝ) < c * 2^m

/-- Replace an integer basis of a full-rank lattice by an upper triangular one. -/
def Triangularization : Prop := ∀ {m : ℕ} (B : IMat m), B.det ≠ 0 → ∃ C : IMat m,
  (∀ i j, j < i → C i j = 0) ∧ C.det.natAbs = B.det.natAbs ∧
  ∀ z, ∃ y, C.mulVec z = B.mulVec y

/-- Normal to a perturbed homogeneous lattice, with room for signed binary digits. -/
def HasLift (m q : ℕ) : Prop := ∃ r : ℕ, 0 < r ∧ ∃ w : Fin (m+1) → ℤ,
  (∀ i, (w i).natAbs ≤ 4 * q * 2^((r-1)*m)) ∧
  ∀ x : Fin (m+1) → ℤ, (∀ i, |x i| < (2:ℤ)^r) → (∑ i, x i * w i) = 0 → x = 0

end HeightConstruction
