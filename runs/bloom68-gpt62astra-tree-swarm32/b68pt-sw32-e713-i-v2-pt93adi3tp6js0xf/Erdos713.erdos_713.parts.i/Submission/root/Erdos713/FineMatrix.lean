import Submission.Erdos713.RunKernel

/-! One-sided contractions, loss of mass in clipped kernels, and chronological products. -/

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace E713.RunKernel
variable {V : Type*} [Fintype V] [DecidableEq V]

def NN (A : Mat V) := ∀ i j, 0 ≤ A i j

def Dom (A B : Mat V) := ∀ i j, A i j ≤ B i j

def Rows (A : Mat V) := ∀ i, ∑ j, A i j ≤ 1

def Cols (A : Mat V) := ∀ j, ∑ i, A i j ≤ 1

structure Bi (A : Mat V) : Prop where
  nn : NN A
  rows : Rows A
  cols : Cols A

def total (A : Mat V) := ∑ i, ∑ j, A i j

theorem NN.mul {A B : Mat V} (hA : NN A) (hB : NN B) : NN (A*B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun z _ => mul_nonneg (hA i z) (hB z j)

theorem Dom.mul_right {A A' B : Mat V} (hA : Dom A A') (hB : NN B) : Dom (A*B) (A'*B) := by
  intro i j; simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hA i z) (hB z j)

theorem Dom.mul_left {A B B' : Mat V} (hB : Dom B B') (hA : NN A) : Dom (A*B) (A*B') := by
  intro i j; simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hB z j) (hA i z)

theorem Dom.trans {A B C : Mat V} (hAB : Dom A B) (hBC : Dom B C) : Dom A C :=
  fun i j => (hAB i j).trans (hBC i j)

theorem Dom.pow {A B : Mat V} (h : Dom A B) (hA : NN A) (hB : NN B) (k : ℕ) : Dom (A^k) (B^k) := by
  have hp : ∀ k : ℕ, NN (A^k) := by
    intro k; induction k with
    | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
    | succ k ih => simpa [pow_succ] using ih.mul hA
  induction k with
  | zero => exact fun _ _ => le_rfl
  | succ k ih => simpa [pow_succ] using (h.mul_left (hp k)).trans (ih.mul_right hB)

theorem rows_mul_eq (A B : Mat V) (i : V) :
    ∑ j, (A*B) i j = ∑ z, A i z * ∑ j, B z j := by
  simp only [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]

theorem cols_mul_eq (A B : Mat V) (j : V) :
    ∑ i, (A*B) i j = ∑ z, (∑ i, A i z) * B z j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]

theorem Bi.one : Bi (1 : Mat V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; simp [Matrix.one_apply]; split <;> norm_num
  · intro i; simp [Matrix.one_apply]
  · intro i; simp [Matrix.one_apply]

theorem Bi.mul {A B : Mat V} (hA : Bi A) (hB : Bi B) : Bi (A*B) := by
  refine ⟨hA.nn.mul hB.nn, ?_, ?_⟩
  · intro i; rw [rows_mul_eq]
    exact le_trans (Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hA.nn i z) (hB.rows z)) (hA.rows i)
  · intro j; rw [cols_mul_eq]
    exact le_trans (Finset.sum_le_sum fun z _ => mul_le_of_le_one_left (hB.nn z j) (hA.cols z)) (hB.cols j)

theorem Bi.pow {A : Mat V} (hA : Bi A) (k : ℕ) : Bi (A^k) := by
  induction k with
  | zero => simp [Bi.one]
  | succ k ih => simpa [pow_succ] using ih.mul hA

theorem Bi.of_dom {A B : Mat V} (hA : NN A) (hAB : Dom A B) (hB : Bi B) : Bi A :=
  ⟨hA, fun i => le_trans (Finset.sum_le_sum fun j _ => hAB i j) (hB.rows i),
    fun j => le_trans (Finset.sum_le_sum fun i _ => hAB i j) (hB.cols j)⟩

theorem Bi.transpose {A : Mat V} (hA : Bi A) : Bi A.transpose :=
  ⟨fun i j => hA.nn j i, hA.cols, hA.rows⟩

theorem total_sub (A B : Mat V) : total (A-B) = total A-total B := by
  simp [total, Matrix.sub_apply, Finset.sum_sub_distrib]

theorem total_add (A B : Mat V) : total (A+B) = total A+total B := by
  simp [total, Matrix.add_apply, Finset.sum_add_distrib]

theorem total_mul_le_right {A B : Mat V} (hA : Cols A) (hB : NN B) : total (A*B) ≤ total B := by
  calc
    _ = ∑ j, ∑ i, (A*B) i j := Finset.sum_comm
    _ ≤ ∑ j, ∑ i, B i j := by
      apply Finset.sum_le_sum; intro j _; rw [cols_mul_eq]
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hB i j) (hA i)
    _ = total B := Finset.sum_comm

theorem total_mul_le_left {A B : Mat V} (hA : NN A) (hB : Rows B) : total (A*B) ≤ total A := by
  unfold total; apply Finset.sum_le_sum; intro i _; rw [rows_mul_eq]
  exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hA i j) (hB j)

/-- Average mass lost by clipping a single cell adds over the cells of the path. -/
theorem total_loss_pow {A B : Mat V} (hA : Bi A) (hB : Bi B) (h : Dom A B) (k : ℕ) :
    total (B^k) - total (A^k) ≤ k * (total B - total A) := by
  have hs : NN (B-A) := fun i j => sub_nonneg.2 (h i j)
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : B^(k+1) - A^(k+1) = B^k*(B-A)+(B^k-A^k)*A := by noncomm_ring
    have hs' : NN (B^k-A^k) := fun i j => sub_nonneg.2 (h.pow hA.nn hB.nn k i j)
    rw [←total_sub, hh, total_add]
    have h₁ := total_mul_le_right ((hB.pow k).cols) hs
    have h₂ := total_mul_le_left hs' hA.rows
    rw [total_sub] at h₁ h₂
    push_cast
    linarith

theorem cell_chain_dom {T S : Mat V} (hT : NN T) (hS : Bi S) (h : Dom T (S^2)) (k : ℕ) :
    Dom (T^k*S) (S^(2*k+1)) := by
  rw [pow_succ, pow_mul]
  exact (h.pow hT (hS.pow 2).nn k).mul_right hS.nn

theorem cell_chain_loss {T S : Mat V} (hT : NN T) (hS : Bi S) (h : Dom T (S^2)) (k : ℕ) :
    total (S^(2*k+1)) - total (T^k*S) ≤ k * (total (S^2) - total T) := by
  have hA := Bi.of_dom hT h (hS.pow 2)
  have hp : NN ((S^2)^k-T^k) := fun i j => sub_nonneg.2 (h.pow hT (hS.pow 2).nn k i j)
  have hb := total_mul_le_left hp hS.rows
  rw [sub_mul, total_sub, total_sub] at hb
  rw [pow_succ, pow_mul]
  exact hb.trans (total_loss_pow hA (hS.pow 2) h k)

end E713.RunKernel
