import Submission.Erdos713.BoolNetCommon

/-! Finite normalized averages and the bi-invariant distance on permutations. -/
namespace Erdos713.BoolNet
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_add (f g : X → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

theorem avg_smul (a : ℝ) (f : X → ℝ) : avg (fun x => a * f x) = a * avg f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc, avg]

theorem avg_comm (f : X → Y → ℝ) : (avg fun x => avg (f x)) = avg fun y => avg fun x => f x y := by
  simp only [avg, ← Finset.sum_div, div_div]; rw [Finset.sum_comm,mul_comm]

theorem avg_perm (e : Equiv.Perm X) (f : X → ℝ) : avg (fun i => f (e i)) = avg f := by
  unfold avg; rw [Equiv.sum_comp e f]

theorem miss_eq (p : X → Prop) : miss p = ((Finset.univ.filter fun x => ¬ p x).card : ℝ) / Fintype.card X := by
  simp [miss, avg, ← Finset.sum_boole, ite_not]

theorem ham_triangle (a b c : Equiv.Perm X) : ham a c ≤ ham a b + ham b c := by
  unfold ham miss; rw [← avg_add]; apply avg_mono
  intro x; split_ifs <;> grind

theorem ham_mul_left (g a b : Equiv.Perm X) : ham (g*a) (g*b) = ham a b := by
  simp only [ham, miss, Equiv.Perm.mul_apply, Equiv.apply_eq_iff_eq]

theorem ham_mul_right (g a b : Equiv.Perm X) : ham (a*g) (b*g) = ham a b :=
  avg_perm g (fun x => if a x = b x then (0:ℝ) else 1)

theorem ham_symm (a b : Equiv.Perm X) : ham a b = ham b a := by
  unfold ham miss; congr 1; funext x; by_cases h : a x = b x <;> simp [h,eq_comm]

theorem ham_self (a : Equiv.Perm X) : ham a a = 0 := by simp [ham,miss,avg]

theorem ham_nonneg (a b : Equiv.Perm X) : 0 ≤ ham a b :=
  avg_nonneg (fun i => by split_ifs <;> norm_num)

end Erdos713.BoolNet
