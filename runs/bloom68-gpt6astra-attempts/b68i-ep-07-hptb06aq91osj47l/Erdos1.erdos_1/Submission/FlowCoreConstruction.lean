import Submission.FlowCoreInteger
import Submission.FlowDefs

/-! The integer matrices of the recursive zero detector. -/
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace ErdosFlow.Recursive

open Matrix
open scoped BigOperators

/-- The vertices of a depth-`k` module, in left/right/monitor order. -/
def Node : ℕ → Type
  | 0 => Unit
  | k + 1 => (Node k ⊕ Node k) ⊕ Unit

instance nodeFintype : (k : ℕ) → Fintype (Node k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
    letI := nodeFintype k
    exact inferInstanceAs (Fintype ((Node k ⊕ Node k) ⊕ Unit))

noncomputable instance nodeDecidableEq (k : ℕ) : DecidableEq (Node k) := Classical.decEq _

def source : (k : ℕ) → Node k
  | 0 => ()
  | k + 1 => Sum.inl (Sum.inl (source k))

def target : (k : ℕ) → Node k
  | 0 => ()
  | _ + 1 => Sum.inr ()

noncomputable def inputVec (R : Type) [Zero R] [One R] (k : ℕ) : Node k → R :=
  Pi.single (source k) 1

noncomputable def monitorVec (R : Type) [Zero R] [One R] (k : ℕ) : Node k → R :=
  Pi.single (target k) 1

@[simp] theorem inputVec_dot {R : Type} [Semiring R] (k : ℕ) (z : Node k → R) :
    inputVec R k ⬝ᵥ z = z (source k) := by
  simp [inputVec, single_dotProduct]

@[simp] theorem monitorVec_dot {R : Type} [Semiring R] (k : ℕ) (z : Node k → R) :
    monitorVec R k ⬝ᵥ z = z (target k) := by
  simp [monitorVec, single_dotProduct]

@[simp] theorem sum_inputVec {R : Type} [Semiring R] (k : ℕ) :
    ∑ i, inputVec R k i = 1 := by
  simp [inputVec]

@[simp] theorem inputVec_at_source {R : Type} [Zero R] [One R] (k : ℕ) :
    inputVec R k (source k) = 1 := by simp [inputVec]

@[simp] theorem inputVec_of_ne {R : Type} [Zero R] [One R] (k : ℕ)
    {i : Node k} (h : i ≠ source k) : inputVec R k i = 0 := by
  simp [inputVec, Pi.single_eq_of_ne h]

/-- Twice the bypass form. -/
noncomputable def bypass : (k : ℕ) → Node k → ℤ
  | 0 => 0
  | k + 1 => Sum.elim (Sum.elim 0 (bypass k + monitorVec ℤ k)) 0

/-- Twice the open matrix, including the unconstrained input row. -/
noncomputable def openMatrix : (k : ℕ) → Matrix (Node k) (Node k) ℤ
  | 0 => fun _ _ => 2
  | k + 1 =>
      fromBlocks
        (fromBlocks (openMatrix k) 0
          (-vecMulVec (inputVec ℤ k) (bypass k + monitorVec ℤ k)) (openMatrix k))
        0
        (fun _ => Sum.elim (-monitorVec ℤ k) (-monitorVec ℤ k))
        (fun _ _ => 2)

noncomputable def closedBlock (k : ℕ) : Matrix (Node k) (Node k) ℤ :=
  openMatrix k - vecMulVec (inputVec ℤ k) (bypass k)

noncomputable def fullMatrix (k : ℕ) : Matrix (Option (Node k)) (Node k) ℤ
  | none, j => -2 * monitorVec ℤ k j
  | some i, j => closedBlock k i j

/-- Child restrictions of a vector. -/
def left {R : Type} {k : ℕ} (z : Node (k + 1) → R) : Node k → R :=
  fun i => z (Sum.inl (Sum.inl i))

def right {R : Type} {k : ℕ} (z : Node (k + 1) → R) : Node k → R :=
  fun i => z (Sum.inl (Sum.inr i))

@[simp] theorem inputVec_left {R : Type} [Zero R] [One R] (k : ℕ) (i : Node k) :
    inputVec R (k + 1) (Sum.inl (Sum.inl i)) = inputVec R k i := by
  simp [Node, inputVec, source, Pi.single_apply]

@[simp] theorem inputVec_right {R : Type} [Zero R] [One R] (k : ℕ) (i : Node k) :
    inputVec R (k + 1) (Sum.inl (Sum.inr i)) = 0 := by
  simp [Node, inputVec, source, Pi.single_apply]

@[simp] theorem inputVec_last {R : Type} [Zero R] [One R] (k : ℕ) (i : Unit) :
    inputVec R (k + 1) (Sum.inr i) = 0 := by
  simp [Node, inputVec, source, Pi.single_apply]

@[simp] theorem monitorVec_left {R : Type} [Zero R] [One R] (k : ℕ) (i : Node k) :
    monitorVec R (k + 1) (Sum.inl (Sum.inl i)) = 0 := by
  simp [Node, monitorVec, target, Pi.single_apply]

@[simp] theorem monitorVec_right {R : Type} [Zero R] [One R] (k : ℕ) (i : Node k) :
    monitorVec R (k + 1) (Sum.inl (Sum.inr i)) = 0 := by
  simp [Node, monitorVec, target, Pi.single_apply]

@[simp] theorem monitorVec_last {R : Type} [Zero R] [One R] (k : ℕ) (i : Unit) :
    monitorVec R (k + 1) (Sum.inr i) = 1 := by
  cases i
  simp [Node, monitorVec, target, Pi.single_apply]

@[simp] theorem openMatrix_mulVec_left (k : ℕ) (z : Node (k + 1) → ℤ) (i : Node k) :
    (openMatrix (k + 1) *ᵥ z) (Sum.inl (Sum.inl i)) =
      (openMatrix k *ᵥ left z) i := by
  simp [Node, nodeFintype, openMatrix, mulVec, dotProduct, left, Fintype.sum_sum_type]

@[simp] theorem openMatrix_mulVec_right (k : ℕ) (z : Node (k + 1) → ℤ) (i : Node k) :
    (openMatrix (k + 1) *ᵥ z) (Sum.inl (Sum.inr i)) =
      (openMatrix k *ᵥ right z) i -
        inputVec ℤ k i * (bypass k ⬝ᵥ left z + left z (target k)) := by
  simp [Node, nodeFintype, openMatrix, mulVec, dotProduct, left, right, Fintype.sum_sum_type,
    vecMulVec, add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    monitorVec, Pi.single_apply]
  ring

@[simp] theorem openMatrix_mulVec_last (k : ℕ) (z : Node (k + 1) → ℤ) (i : Unit) :
    (openMatrix (k + 1) *ᵥ z) (Sum.inr i) =
      2 * z (Sum.inr ()) - left z (target k) - right z (target k) := by
  cases i
  simp [Node, nodeFintype, openMatrix, mulVec, dotProduct, left, right, Fintype.sum_sum_type,
    monitorVec, Pi.single_apply]
  ring

@[simp] theorem bypass_dot_succ (k : ℕ) (z : Node (k + 1) → ℤ) :
    bypass (k + 1) ⬝ᵥ z = bypass k ⬝ᵥ right z + right z (target k) := by
  simp [Node, nodeFintype, bypass, dotProduct, right, Fintype.sum_sum_type, add_mul,
    Finset.sum_add_distrib, monitorVec, Pi.single_apply]

@[simp] theorem openMatrix_source (k : ℕ) (z : Node k → ℤ) :
    (openMatrix k *ᵥ z) (source k) = 2 * z (source k) := by
  induction k with
  | zero => simp [Node, nodeFintype, openMatrix, source, mulVec, dotProduct, Node]
  | succ k ih => simpa [source, left] using ih (z := left z)



/-- Interpret a coordinate vector as an assignment in the audited integer core. -/
def assignment : (k : ℕ) → (Node k → ℤ) → IntegerCore.Assignment k
  | 0, z => .leaf (z ())
  | k + 1, z => .branch (assignment k (left z)) (assignment k (right z)) (z (Sum.inr ()))

@[simp] theorem assignment_input (k : ℕ) (z : Node k → ℤ) :
    IntegerCore.input (assignment k z) = z (source k) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [assignment, IntegerCore.input, source, left] using ih (z := left z)

@[simp] theorem assignment_monitor (k : ℕ) (z : Node k → ℤ) :
    IntegerCore.monitor (assignment k z) = z (target k) := by
  cases k <;> rfl

@[simp] theorem assignment_exit (k : ℕ) (z : Node k → ℤ) :
    IntegerCore.exit2 (assignment k z) = bypass k ⬝ᵥ z := by
  induction k with
  | zero => simp [assignment, IntegerCore.exit2, bypass]
  | succ k ih => simp [assignment, IntegerCore.exit2, ih]

theorem assignment_zero (k : ℕ) (z : Node k → ℤ)
    (hz : IntegerCore.Zero (assignment k z)) : z = 0 := by
  induction k with
  | zero =>
    funext i
    cases i
    exact hz
  | succ k ih =>
    change IntegerCore.Zero (assignment k (left z)) ∧
      IntegerCore.Zero (assignment k (right z)) ∧ z (Sum.inr ()) = 0 at hz
    have hl := ih (left z) hz.1
    have hr := ih (right z) hz.2.1
    funext i
    rcases i with (i | i) | ⟨⟩
    · exact congrFun hl i
    · exact congrFun hr i
    · exact hz.2.2

theorem assignment_open (k : ℕ) (z : Node k → ℤ)
    (hz : ∀ i, i ≠ source k → |(openMatrix k *ᵥ z) i| < 2) :
    IntegerCore.Open (assignment k z) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hl : ∀ i, i ≠ source k → |(openMatrix k *ᵥ left z) i| < 2 := by
      intro i hi
      have h := hz (Sum.inl (Sum.inl i)) (by simpa [Node, source] using hi)
      simpa using h
    have hr : ∀ i, i ≠ source k → |(openMatrix k *ᵥ right z) i| < 2 := by
      intro i hi
      have h := hz (Sum.inl (Sum.inr i)) (by simp [Node, source])
      simpa [inputVec_of_ne k hi] using h
    have ha := hz (Sum.inl (Sum.inr (source k))) (by simp [Node, source])
    have hb := hz (Sum.inr ()) (by simp [Node, source])
    simp only [openMatrix_mulVec_right, openMatrix_source, inputVec_at_source, one_mul] at ha
    simp only [openMatrix_mulVec_last] at hb
    simp only [assignment, IntegerCore.Open, assignment_input, assignment_monitor,
      assignment_exit]
    exact ⟨ih (left z) hl, ih (right z) hr, by simpa [sub_sub] using abs_lt.mp ha,
      abs_lt.mp hb⟩

@[simp] theorem closedBlock_mulVec (k : ℕ) (z : Node k → ℤ) (i : Node k) :
    (closedBlock k *ᵥ z) i =
      (openMatrix k *ᵥ z) i - inputVec ℤ k i * (bypass k ⬝ᵥ z) := by
  simp [closedBlock, sub_mulVec, vecMulVec_mulVec, mul_comm]

@[simp] theorem fullMatrix_mulVec_none (k : ℕ) (z : Node k → ℤ) :
    (fullMatrix k *ᵥ z) none = -2 * z (target k) := by
  simp [fullMatrix, mulVec, dotProduct, monitorVec, Pi.single_apply, mul_assoc]

@[simp] theorem fullMatrix_mulVec_some (k : ℕ) (z : Node k → ℤ) (i : Node k) :
    (fullMatrix k *ᵥ z) (some i) = (closedBlock k *ᵥ z) i := rfl

/-- The full integer matrix has no nonzero integer point in the open radius-two cube. -/
theorem fullMatrix_separated (k : ℕ) (z : Node k → ℤ)
    (hz : ∀ i, |(fullMatrix k *ᵥ z) i| < 2) : z = 0 := by
  apply assignment_zero k z
  apply IntegerCore.closed_has_only_zero
  refine ⟨assignment_open k z ?_, ?_, ?_⟩
  · intro i hi
    have h := hz (some i)
    simpa [inputVec_of_ne k hi] using h
  · have h := hz (some (source k))
    simpa using abs_lt.mp h
  · have h := hz none
    simp only [fullMatrix_mulVec_none] at h
    simp only [assignment_monitor]
    have hh := abs_lt.mp h
    omega

/-- Conservation in the open system. -/
theorem openMatrix_colsum (k : ℕ) (j : Node k) :
    ∑ i, openMatrix k i j = bypass k j + 2 * monitorVec ℤ k j := by
  induction k with
  | zero =>
    cases j
    simp [Node, nodeFintype, openMatrix, bypass, monitorVec, target]
  | succ k ih =>
    rcases j with (j | j) | ⟨⟩
    · simp [Node, nodeFintype, openMatrix, bypass, Fintype.sum_sum_type,
        vecMulVec, ← Finset.sum_mul, ih]
      ring
    · simp [Node, nodeFintype, openMatrix, bypass, Fintype.sum_sum_type, ih]
      ring
    · simp [Node, nodeFintype, openMatrix, bypass, Fintype.sum_sum_type]

@[simp] theorem closedBlock_colsum (k : ℕ) (j : Node k) :
    ∑ i, closedBlock k i j = 2 * monitorVec ℤ k j := by
  simp [closedBlock, Finset.sum_sub_distrib, vecMulVec, ← Finset.sum_mul,
    openMatrix_colsum]

@[simp] theorem fullMatrix_colsum (k : ℕ) (j : Node k) :
    ∑ i, fullMatrix k i j = 0 := by
  simp [Fintype.sum_option, fullMatrix, closedBlock_colsum]

end ErdosFlow.Recursive
