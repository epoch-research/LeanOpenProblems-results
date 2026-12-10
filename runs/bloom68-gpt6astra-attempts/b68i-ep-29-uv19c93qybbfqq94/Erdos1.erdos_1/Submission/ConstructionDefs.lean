import Submission.ConstructionCore

/-!
# The recursive integer rows

Coordinates are nodes of a complete binary tree. `coeff` is the auxiliary
row, `tag` is its integral second form, and `gen = auxT + tag` is the row
whose subset sums will be shown to be distinct.
-/

namespace Erdos1Construction

/-- Coordinates of the complete binary tree, including all its nodes. -/
abbrev Index : ℕ → Type
  | 0 => Unit
  | k + 1 => Unit ⊕ (Index k ⊕ Index k)

instance indexFintype : (k : ℕ) → Fintype (Index k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
      letI := indexFintype k
      exact inferInstanceAs (Fintype (Unit ⊕ (Index k ⊕ Index k)))

instance indexDecidableEq : (k : ℕ) → DecidableEq (Index k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => by
      letI := indexDecidableEq k
      exact inferInstanceAs (DecidableEq (Unit ⊕ (Index k ⊕ Index k)))

abbrev Cube (k : ℕ) := Index k → Bool

def auxP : ℕ → ℤ
  | 0 => 1
  | k + 1 => (auxN k - auxT k) * auxP k

@[simp] theorem auxP_zero : auxP 0 = 1 := rfl
@[simp] theorem auxP_succ (k : ℕ) :
    auxP (k+1) = (auxN k - auxT k) * auxP k := rfl

/-- Auxiliary weights giving a complete residue system modulo `auxN`. -/
def coeff : (k : ℕ) → Index k → ℤ
  | 0, _ => 1
  | k + 1, Sum.inl _ => auxT (k+1)
  | k + 1, Sum.inr (Sum.inl i) => 2 * auxN k * coeff k i
  | k + 1, Sum.inr (Sum.inr i) => 2 * (auxN k - auxT k) * coeff k i

/-- A small integral lift of the second linear form. -/
def tag : (k : ℕ) → Index k → ℤ
  | 0, _ => 0
  | _k + 1, Sum.inl _ => 0
  | k + 1, Sum.inr (Sum.inl i) =>
      (2 * auxN k - auxT k) * tag k i - 2 * auxP k * coeff k i
  | k + 1, Sum.inr (Sum.inr i) => 2 * auxP k * coeff k i

def gen (k : ℕ) (i : Index k) : ℤ := auxT k + tag k i

def cubeSum {k : ℕ} (w : Index k → ℤ) (u : Cube k) : ℤ :=
  ∑ i, if u i then w i else 0

def X (k : ℕ) (u : Cube k) : ℤ := cubeSum (coeff k) u

def Y (k : ℕ) (u : Cube k) : ℤ := cubeSum (tag k) u

def H (k : ℕ) (u : Cube k) : ℤ := cubeSum (fun _ => 1) u

def Z (k : ℕ) (u : Cube k) : ℤ := cubeSum (gen k) u

def root {k : ℕ} (u : Cube (k+1)) : Bool := u (Sum.inl ())
def left {k : ℕ} (u : Cube (k+1)) : Cube k := fun i => u (Sum.inr (Sum.inl i))
def right {k : ℕ} (u : Cube (k+1)) : Cube k := fun i => u (Sum.inr (Sum.inr i))

def join {k : ℕ} (b : Bool) (u v : Cube k) : Cube (k+1)
  | Sum.inl _ => b
  | Sum.inr (Sum.inl i) => u i
  | Sum.inr (Sum.inr i) => v i

@[simp] theorem root_join {k : ℕ} (b : Bool) (u v : Cube k) : root (join b u v) = b := rfl
@[simp] theorem left_join {k : ℕ} (b : Bool) (u v : Cube k) : left (join b u v) = u := rfl
@[simp] theorem right_join {k : ℕ} (b : Bool) (u v : Cube k) : right (join b u v) = v := rfl

theorem join_parts {k : ℕ} (u : Cube (k+1)) : join (root u) (left u) (right u) = u := by
  funext i
  rcases i with a | (i | i)
  · cases a; rfl
  · rfl
  · rfl

@[simp] theorem X_zero (u : Cube 0) : X 0 u = if u () then 1 else 0 := by
  change (∑ i : Unit, if u i then (1 : ℤ) else 0) = _
  rw [Fintype.sum_unique]

@[simp] theorem Y_zero (u : Cube 0) : Y 0 u = 0 := by
  simp [Y, cubeSum, tag]

@[simp] theorem H_zero (u : Cube 0) : H 0 u = if u () then 1 else 0 := by
  change (∑ i : Unit, if u i then (1 : ℤ) else 0) = _
  rw [Fintype.sum_unique]

@[simp] theorem X_join {k : ℕ} (b : Bool) (u v : Cube k) :
    X (k+1) (join b u v) =
      (if b then auxT (k+1) else 0) + 2*auxN k*X k u +
        2*(auxN k-auxT k)*X k v := by
  simp only [X, cubeSum]
  change ((∑ i : Unit ⊕ (Index k ⊕ Index k),
    if join b u v i then coeff (k+1) i else 0) = _)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [coeff, join, Finset.mul_sum, mul_ite, mul_zero, add_assoc]
  rfl

@[simp] theorem Y_join {k : ℕ} (b : Bool) (u v : Cube k) :
    Y (k+1) (join b u v) =
      (2*auxN k-auxT k)*Y k u - 2*auxP k*X k u + 2*auxP k*X k v := by
  simp only [Y, X, cubeSum]
  change ((∑ i : Unit ⊕ (Index k ⊕ Index k),
    if join b u v i then tag (k+1) i else 0) = _)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  change ((if b then (0 : ℤ) else 0) +
    ((∑ i : Index k, if u i then (2*auxN k-auxT k)*tag k i - 2*auxP k*coeff k i else 0) +
     (∑ i : Index k, if v i then 2*auxP k*coeff k i else 0)) = _)
  simp only [ite_self, zero_add]
  have hdist : ∀ i : Index k,
      (if u i then (2*auxN k-auxT k)*tag k i - 2*auxP k*coeff k i else 0) =
      (2*auxN k-auxT k)*(if u i then tag k i else 0) -
      2*auxP k*(if u i then coeff k i else 0) := by
    intro i; cases u i <;> simp
  simp_rw [hdist]
  simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_ite]

@[simp] theorem H_join {k : ℕ} (b : Bool) (u v : Cube k) :
    H (k+1) (join b u v) = (if b then 1 else 0) + H k u + H k v := by
  simp only [H, cubeSum]
  change ((∑ i : Unit ⊕ (Index k ⊕ Index k), if join b u v i then (1 : ℤ) else 0) = _)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [join, add_assoc]
  rfl

theorem Z_eq (k : ℕ) (u : Cube k) : Z k u = auxT k * H k u + Y k u := by
  unfold Z H Y cubeSum gen
  have hf : ∀ i : Index k,
      (if u i then auxT k + tag k i else 0) =
      auxT k * (if u i then 1 else 0) + (if u i then tag k i else 0) := by
    intro i; cases u i <;> simp
  simp_rw [hf, Finset.sum_add_distrib, ← Finset.mul_sum]

end Erdos1Construction
