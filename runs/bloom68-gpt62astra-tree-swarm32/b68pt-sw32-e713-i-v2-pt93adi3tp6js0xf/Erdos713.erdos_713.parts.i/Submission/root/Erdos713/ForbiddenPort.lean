import Submission.Erdos713.PortSandwich

/-! Pointwise bounds for excluding a fixed forbidden gate mark or a fixed old vertex. -/
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace E713.RunKernel
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]

theorem push_pow_push (S : Mat V) (m l : ℕ) (d : V → ℝ) (x : V) :
    push (S^m) (fun z => push (S^l) d z) x = push (S^(m+l)) d x := by rw [pow_add,push_mul]

theorem Dom.transpose {A B : Mat V} (h : Dom A B) : Dom A.transpose B.transpose :=
  fun i j => h j i

theorem transpose_pow_eq_of_sym {S : Mat V} (hsym : S.transpose=S) (d : ℕ) :
    (S^d).transpose=S^d := by rw [Matrix.transpose_pow,hsym]

/-- A marked cell along a native arm costs at most a sum of its first- and second-step
neighborhood probabilities. If some steps precede it, both become long-step tests. -/
theorem arm_gate_cost {S A M : Mat V} (hS : Bi S) (hA : NN A) (hM : NN M) (l : ℕ)
    (hdom : Dom A (S^l)) (f : V → ℝ) {K τ ρ : ℝ} (hK : 0≤K)
    (hR : ∀ z, rsum M z ≤ K*(push S f z + push (S^2) f z)) (a : V)
    (h1 : push S f a ≤ τ) (h2 : ∀ m : ℕ, 2≤ m → ∀ z, push (S^m) f z ≤ ρ) :
    push A (rsum M) a ≤ K*(max τ ρ + ρ) := by
  have ha := push_dom (d:=rsum M) hdom (fun i => Finset.sum_nonneg (fun j _ => hM i j)) a
  change push A (rsum M) a ≤ push (S^l) (rsum M) a at ha
  apply ha.trans
  apply (push_mono (hS.pow l).nn hR a).trans
  rw [push_scale, push_add]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [show push S f = push (S^1) f by rw [pow_one]]
  rw [←push_mul, ←push_mul, ←pow_add, ←pow_add]
  refine add_le_add ?_ (h2 _ (by omega) a)
  cases l with
  | zero => simpa using h1.trans (le_max_left τ ρ)
  | succ l => exact (h2 _ (by omega) a).trans (le_max_right τ ρ)

/-- Conditional loss estimate at a gate: the selected pin uses one of two neighboring vertices
of its port edge, so a collision forces a first- or second-step hit. -/
theorem forbidden_gate_cost {k : ℕ} (hk : 5 ≤ k) (P g : K V U) {S : Mat V} (hS : Bi S)
    (hsym : S.transpose=S) (hP : NN (mass P)) (hM : NN (mass (P*g))) (hD : Dom (mass P) (S^2))
    {H K τ ρ : ℝ} (hH : 0≤H) (hK : 0≤K) (hcap : ∀ L:ℕ, 4≤ L → ∀ x y,(S^L) x y ≤ H)
    (f : V → ℝ)
    (hr : ∀ z, rsum (mass (P*g)) z ≤ K*(push S f z + push (S^2) f z))
    (hc : ∀ z, csum (mass (P*g)) z ≤ K*(push S f z + push (S^2) f z))
    (h2 : ∀ m:ℕ, 2≤ m → ∀ z,push (S^m) f z ≤ρ) (i : Fin k) (a b : V)
    (ha : push S f a ≤τ) (hb : push S f b ≤τ) :
    (∑ r, weight (fun _:Fin k => P) S a b r * readPort g a r i) ≤ H * (K * (max τ ρ+ρ)) := by
  have hT := Bi.of_dom hP hD (hS.pow 2)
  apply one_port_cost hk P g S hS hP hM hD hH hcap i a b
  · exact arm_gate_cost hS (hT.pow _).nn hM _ (pow_cell_dom hP hS hD _) f hK hr a ha h2
  · rw [pull_eq]
    have hd := (cell_chain_dom hP hS hD (k-i.val-1)).transpose
    rw [transpose_pow_eq_of_sym hsym] at hd
    exact arm_gate_cost (M:=(mass (P*g)).transpose) hS ((hT.pow _).mul hS).transpose.nn
      (fun z w => hM w z) _ hd f hK hc b hb h2

@[simp] theorem push_delta (A : Mat V) (x y : V) :
    push A (fun z => if z=y then 1 else 0) x = A x y := by simp [push,mul_ite]

/-- The logical output vertex of the cell can be pinned to its right port. The final crossing
edge guarantees a full transition between every output vertex and the last role. -/
theorem forbidden_core_cost {k : ℕ} (hk : 5≤k) (P g : K V U) {S : Mat V} (hS : Bi S)
    (hP : NN (mass P)) (hM : NN (mass (P*g))) (hD : Dom (mass P) (S^2))
    {H A σ : ℝ} (hH : 0≤H) (hA : 0≤A) (hσ : 0≤σ)
    (hcap : ∀ L:ℕ, 4≤ L → ∀ x y,(S^L) x y ≤ H) (hp : ∀ L:ℕ, 1≤ L → ∀ x y,(S^L) x y ≤ σ)
    (y : V) (hr : ∀ z, rsum (mass (P*g)) z ≤ A)
    (hc : ∀ z, csum (mass (P*g)) z ≤ A + (if z=y then 1 else 0)) (i : Fin k) (a b : V) :
    (∑ r, weight (fun _:Fin k => P) S a b r * readPort g a r i) ≤ H*(A+σ) := by
  have hT := Bi.of_dom hP hD (hS.pow 2)
  apply one_port_cost hk P g S hS hP hM hD hH hcap i a b
  · exact (push_le_const (hT.pow _) hA hr a).trans (le_add_of_nonneg_right hσ)
  · rw [pull_eq]
    apply (push_mono ((hT.pow _).mul hS).transpose.nn hc b).trans
    rw [push_add, push_const, push_delta]
    apply add_le_add
    · exact mul_le_of_le_one_right hA (((hT.pow _).mul hS).cols b)
    · exact (cell_chain_dom hP hS hD _ y b).trans (hp _ (by omega) y b)

end E713.RunKernel
