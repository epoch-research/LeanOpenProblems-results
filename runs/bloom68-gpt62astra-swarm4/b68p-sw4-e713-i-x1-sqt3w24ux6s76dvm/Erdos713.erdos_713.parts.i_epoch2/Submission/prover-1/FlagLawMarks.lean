import Submission.FlagLawTrace

/-! # Marked-time marginal and reversal laws of a stationary flag walk -/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

theorem pathLaw_four_nested (a b c : ℕ) (f : C.F → C.F → C.F → C.F → ℝ) :
    C.pathLaw (a+b+c) (fun w => f (w 0) (w a) (w (a+b)) (w (a+b+c))) =
      ∑ x, C.pi x * ∑ u, C.powK a x u * ∑ y, C.powK b u y * ∑ z, C.powK c y z * f x u y z := by
  apply sum_congr rfl
  intro x _
  congr 1
  rw [Nat.add_assoc a b c, C.walkRun_split a (b+c), Nat.zero_add]
  apply C.walkRun_endpoint
  intro w h₁
  rw [C.walkRun_split b c, Nat.zero_add]
  apply C.walkRun_endpoint
  intro u h₂
  apply C.walkRun_endpoint
  intro v h₃
  rw [← Nat.add_assoc, h₃ 0 (by omega), h₃ a (by omega), h₃ (a+b) le_rfl,
    h₂ 0 (by omega), h₂ a le_rfl, h₁ 0 le_rfl]

theorem pathLaw_four (a b c : ℕ) (f : C.F → C.F → C.F → C.F → ℝ) :
    C.pathLaw (a+b+c) (fun w => f (w 0) (w a) (w (a+b)) (w (a+b+c))) =
      ∑ x, ∑ u, ∑ y, ∑ z, C.pi x * C.powK a x u * C.powK b u y * C.powK c y z * f x u y z := by
  rw [C.pathLaw_four_nested]; simp only [Finset.mul_sum, mul_assoc]

theorem pathProb_four (a b c : ℕ) (E : C.F → C.F → C.F → C.F → Prop) :
    C.pathProb (a+b+c) (fun w => E (w 0) (w a) (w (a+b)) (w (a+b+c))) =
      ∑ x, ∑ u, ∑ y, ∑ z, if E x u y z then C.pi x * C.powK a x u * C.powK b u y * C.powK c y z else 0 := by
  unfold pathProb
  rw [C.pathLaw_four a b c (fun x u y z => if E x u y z then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]

theorem pathProb_three (a b : ℕ) (E : C.F → C.F → C.F → Prop) :
    C.pathProb (a+b) (fun w => E (w 0) (w a) (w (a+b))) =
      ∑ x, ∑ y, ∑ z, if E x y z then C.pi x * C.powK a x y * C.powK b y z else 0 := by
  have h := C.pathLaw_four_nested a b 0 (fun x y z _ => if E x y z then 1 else 0)
  simp only [Nat.add_zero, ← Finset.sum_mul, powK_row_sum, one_mul] at h
  simpa only [pathProb, Finset.mul_sum, mul_ite, mul_zero, mul_one, mul_assoc] using h

theorem pathProb_two (t : ℕ) (E : C.F → C.F → Prop) :
    C.pathProb t (fun w => E (w 0) (w t)) =
      ∑ x, ∑ z, if E x z then C.pi x * C.powK t x z else 0 := by
  have h := C.pathLaw_four_nested t 0 0 (fun x z _ _ => if E x z then 1 else 0)
  simp only [Nat.add_zero, ← Finset.sum_mul, powK_row_sum, one_mul] at h
  simpa only [pathProb, Finset.mul_sum, mul_ite, mul_zero, mul_one] using h

private theorem reverse_sum {I : Type*} [Fintype I] (f : I → I → I → I → ℝ) :
    (∑ x, ∑ u, ∑ y, ∑ z, f x u y z) = ∑ z, ∑ y, ∑ u, ∑ x, f x u y z := by
  calc
    _ = ∑ x, ∑ y, ∑ u, ∑ z, f x u y z := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ y, ∑ x, ∑ u, ∑ z, f x u y z := sum_comm
    _ = ∑ y, ∑ x, ∑ z, ∑ u, f x u y z := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ y, ∑ z, ∑ x, ∑ u, f x u y z := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ z, ∑ y, ∑ x, ∑ u, f x u y z := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- Reverse *all four* marked flags under the stationary path law. The marks may
coincide, and intermediate/endpoint weights may be zero. -/
theorem pathProb_four_reverse (a b c : ℕ) (E : C.F → C.F → C.F → C.F → Prop) :
    C.pathProb (a+b+c) (fun w => E (w 0) (w a) (w (a+b)) (w (a+b+c))) =
    C.pathProb (c+b+a) (fun w => E (w (c+b+a)) (w (c+b)) (w c) (w 0)) := by
  rw [C.pathProb_four a b c, C.pathProb_four c b a (fun z y u x => E x u y z), reverse_sum]
  apply sum_congr rfl; intro z _; apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro x _
  split
  · rw [C.powK_triple_balance a b x u y]
    calc
      _ = (C.pi y * C.powK c y z) * C.powK b y u * C.powK a u x := by ring
      _ = _ := by rw [C.powK_balance c y z]
  · rfl

end FlagWalk.Complex
