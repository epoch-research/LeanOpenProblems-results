import Submission.Erdos713.MarkedRun

/-! Turning unconditioned port estimates into pointwise loss estimates for a long path. -/

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace E713.RunKernel
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]

def push (A : Mat V) (d : V → ℝ) (x : V) := ∑ y, A x y * d y

def pull (A : Mat V) (d : V → ℝ) (x : V) := ∑ y, A y x * d y

def rsum (A : Mat V) (x : V) := ∑ y, A x y

def csum (A : Mat V) (x : V) := ∑ y, A y x

theorem pull_eq (A : Mat V) (d : V → ℝ) (x : V) : pull A d x = push A.transpose d x := rfl

@[simp] theorem push_one (d : V→ℝ) (x : V) : push 1 d x = d x := by
  simp [push, Matrix.one_apply, ite_mul]

@[simp] theorem push_mul (A B : Mat V) (d : V→ℝ) (x : V) :
    push (A*B) d x = push A (fun y => push B d y) x := by
  unfold push; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem push_dom {A B : Mat V} (h : Dom A B) {d : V→ℝ} (hd : ∀x,0≤d x) (x : V) :
    push A d x ≤ push B d x := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h x i) (hd i)

theorem push_mono {A : Mat V} (hA : NN A) {d f : V→ℝ} (h : ∀x,d x≤f x) (x : V) :
    push A d x ≤ push A f x := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hA x i)

theorem push_nonneg {A : Mat V} (hA : NN A) {d : V→ℝ} (hd : ∀x,0≤d x) (x : V) : 0 ≤ push A d x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hA x i) (hd i)

@[simp] theorem push_add (A : Mat V) (f g : V→ℝ) (x : V) :
    push A (fun z => f z + g z) x = push A f x + push A g x := by
  simp only [push, mul_add, Finset.sum_add_distrib]

@[simp] theorem push_scale (A : Mat V) (c : ℝ) (f : V→ℝ) (x : V) :
    push A (fun z => c * f z) x = c * push A f x := by
  simp only [push, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

@[simp] theorem push_const (A : Mat V) (c : ℝ) (x : V) :
    push A (fun _ => c) x = c * rsum A x := by rw [push, ← Finset.sum_mul, mul_comm]; rfl

theorem push_le_const {A : Mat V} (hA : Bi A) {d : V→ℝ} {C : ℝ} (hC : 0≤C) (hd : ∀x,d x≤C) (x : V) :
    push A d x ≤ C := by
  refine (push_mono hA.nn hd x).trans ?_
  simp only [push_const]; exact mul_le_of_le_one_right hC (hA.rows x)

theorem sandwich_right {A M B : Mat V} (hA : NN A) (hM : NN M) {C : ℝ} (a b : V)
    (hB : ∀ z, B z b ≤ C) : (A*M*B) a b ≤ C * push A (rsum M) a := by
  rw [mul_assoc, Matrix.mul_apply, push, Finset.mul_sum]
  apply Finset.sum_le_sum; intro z _
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (hA a z)
  rw [Matrix.mul_apply, rsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hB u) (hM z u)

theorem sandwich_left {A M B : Mat V} (hB : NN B) (hM : NN M) {C : ℝ} (a b : V)
    (hA : ∀ z, A a z ≤ C) : (A*M*B) a b ≤ C * pull B (csum M) b := by
  rw [Matrix.mul_apply, pull, Finset.mul_sum]
  apply Finset.sum_le_sum; intro z _
  rw [mul_comm (B z b), ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hB z b)
  rw [Matrix.mul_apply, csum, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hA u) (hM u z)

theorem pow_cell_dom {T S : Mat V} (hT : NN T) (hS : Bi S) (hD : Dom T (S^2)) (k : ℕ) :
    Dom (T^k) (S^(2*k)) := by rw [pow_mul]; exact hD.pow hT (hS.pow 2).nn k

/-- At least one side of a marked cell has four remaining native steps. Either side can be
bound by a uniform heat cap. The estimate on the opposite side is an unconditioned arm estimate. -/
theorem sandwich_site {k : ℕ} (hk : 5≤k) {T S M : Mat V} (hT : NN T) (hS : Bi S) (hM : NN M)
    (hD : Dom T (S^2)) {H J : ℝ} (hH : 0≤H)
    (hcap : ∀ L : ℕ, 4≤L → ∀ x y, (S^L) x y≤H) (i : Fin k) (a b : V)
    (hl : push (T^i.val) (rsum M) a ≤ J) (hr : pull (T^(k-i.val-1)*S) (csum M) b ≤ J) :
    (T^i.val*M*T^(k-i.val-1)*S) a b ≤ H*J := by
  have hBT := Bi.of_dom hT hD (hS.pow 2)
  rw [mul_assoc (T^i.val*M)]
  by_cases h : 4≤2*i.val
  · apply le_trans (sandwich_left ((hBT.pow _).nn.mul hS.nn) hM a b (fun z =>
      (pow_cell_dom hT hS hD i.val a z).trans (hcap _ h a z))) (mul_le_mul_of_nonneg_left hr hH)
  · have j : 4≤2*(k-i.val-1)+1 := by omega
    apply le_trans (sandwich_right (hBT.pow _).nn hM a b (fun z =>
      (cell_chain_dom hT hS hD _ z b).trans (hcap _ j z b))) (mul_le_mul_of_nonneg_left hl hH)

/-- A pointwise bound for the cost of a single local event in a decorated run. -/
theorem one_port_cost {k : ℕ} (hk : 5≤k) (P f : K V U) (S : Mat V) (hS : Bi S)
    (hP : NN (mass P)) (hPf : NN (mass (P*f))) (hD : Dom (mass P) (S^2)) {H J : ℝ} (hH : 0≤H)
    (hcap : ∀ L : ℕ, 4≤L → ∀ x y, (S^L) x y≤H) (i : Fin k) (a b : V)
    (hl : push (mass P ^ i.val) (rsum (mass (P*f))) a ≤ J)
    (hr : pull (mass P ^ (k-i.val-1)*S) (csum (mass (P*f))) b ≤ J) :
    (∑ r, weight (fun _ : Fin k => P) S a b r * readPort f a r i) ≤ H*J := by
  rw [sum_one_port]
  exact sandwich_site hk hP hS hPf hD hH hcap i a b hl hr

end E713.RunKernel
