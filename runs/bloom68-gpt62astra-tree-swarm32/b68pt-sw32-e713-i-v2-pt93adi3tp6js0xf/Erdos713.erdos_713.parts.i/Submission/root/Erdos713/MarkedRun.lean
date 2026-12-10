import Submission.Erdos713.FineMatrix

/-! One- and two-port marginal formulae for a marked equality chain. -/

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace E713.RunKernel

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]

@[simp] theorem mprod_succ {k : ℕ} (M : Fin (k+1) → Mat V) :
    mprod M = M 0 * mprod (fun j => M j.succ) := by simp [mprod, List.ofFn_succ]

@[simp] theorem mprod_const (k : ℕ) (A : Mat V) : mprod (fun _ : Fin k => A) = A ^ k := by
  simp [mprod, List.ofFn_const]

theorem mprod_one_port {k : ℕ} (A T : Mat V) (i : Fin k) :
    mprod (fun j => if j = i then A else T) = T ^ i.val * A * T ^ (k-i.val-1) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp [(Fin.succ_ne_zero i).symm, ih, ← mul_assoc, pow_succ', Nat.succ_sub_succ_eq_sub]

theorem mprod_two_port {k : ℕ} (A B T : Mat V) (i j : Fin k) (hij : i < j) :
    mprod (fun z => if z = i then A else if z = j then B else T) =
      T ^ i.val * A * T ^ (j.val-i.val-1) * B * T^(k-j.val-1) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simp [mprod_one_port, mul_assoc]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simp [(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm, ih i j (by simpa using hij), ← mul_assoc, pow_succ', Nat.succ_sub_succ_eq_sub]

/-- A local function applied to a single step of a recorded path. -/
def readPort {k : ℕ} (f : K V U) (a : V) (r : Run k V U) (i : Fin k) :=
  f (states a r i.castSucc) (r i).1 (r i).2

/-- Erase an integrated nonlocal condition by leaving one updated kernel at its marked site. -/
theorem sum_one_port {k : ℕ} (P f : K V U) (S : Mat V) (i : Fin k) (a b : V) :
    (∑ r : Run k V U, weight (fun _ => P) S a b r * readPort f a r i) =
      ((mass P)^i.val * mass (P*f) * (mass P)^(k-i.val-1) * S) a b := by
  classical
  let F (j : Fin k) : K V U := if j = i then f else 1
  have hm : ∀ j, mass (fun u v x => P u v x * F j u v x) =
      if j = i then mass (P*f) else mass P := by
    intro j; by_cases h : j=i <;> ext u v <;> simp [F,h,mass]
  convert sum_weight_mark (fun _ : Fin k => P) S a b F using 1
  · apply Finset.sum_congr rfl; intro r _
    simp [F,readPort,ite_apply]
  · simp_rw [hm, mprod_one_port]

theorem sum_two_port {k : ℕ} (P f g : K V U) (S : Mat V) (i j : Fin k) (hij : i < j) (a b : V) :
    (∑ r : Run k V U, weight (fun _ => P) S a b r * readPort f a r i * readPort g a r j) =
      ((mass P)^i.val * mass (P*f) * (mass P)^(j.val-i.val-1) * mass (P*g) * (mass P)^(k-j.val-1) * S) a b := by
  classical
  let f₁ (s : Fin k) : K V U := if s = i then f else 1
  let f₂ (s : Fin k) : K V U := if s = j then g else 1
  let F (s : Fin k) := f₁ s * f₂ s
  have hm : ∀ s : Fin k, mass (fun u v x => P u v x * F s u v x) =
      if s = i then mass (P*f) else if s=j then mass (P*g) else mass P := by
    intro s; by_cases hi : s=i <;> by_cases hj : s=j
    · exact (hij.ne (hi.symm.trans hj)).elim
    all_goals ext u v; simp [F,f₁,f₂,hi,hj,hij.ne,hij.ne.symm,mass]
  convert sum_weight_mark (fun _ : Fin k => P) S a b F using 1
  · apply Finset.sum_congr rfl; intro r _
    change _ = _ * ∏ s, (f₁ s (states a r s.castSucc) (r s).1 (r s).2) * f₂ s _ _ _
    rw [Finset.prod_mul_distrib, mul_assoc]
    simp [f₁,f₂,readPort,ite_apply]
  · simp_rw [hm, mprod_two_port _ _ _ _ _ hij]

end E713.RunKernel
