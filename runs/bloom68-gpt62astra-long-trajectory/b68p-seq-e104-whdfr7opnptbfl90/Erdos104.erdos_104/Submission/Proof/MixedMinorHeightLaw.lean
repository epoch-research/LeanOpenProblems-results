import Submission.Proof.Height

/-! # The numerical height laws used by the compactness argument

In particular, roots of fixed monic equations have height at most the sum
of the heights of their lower coefficients (no additive constant).
-/
namespace MixedMinor
noncomputable section

structure HeightLaw (F : Type*) [Field F] where
  H : F → ℕ
  zero : H 0 = 0
  one : H 1 = 0
  neg (x) : H (-x) = H x
  inv (x) : H x⁻¹ = H x
  add (x y) : H (x+y) ≤ H x + H y
  mul (x y) : H (x*y) ≤ H x + H y
  root {d : ℕ} (x) (c : Fin d → F) : x^d = ∑ i, c i * x^(i:ℕ) → H x ≤ ∑ i, H (c i)

open Audit104.Height
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem pole_mul (P : Place k F) (x y : F) : P.pole (x*y) ≤ P.pole x + P.pole y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  unfold Place.pole; rw [P.ord_mul hx hy]; omega

private theorem pole_pow (P : Place k F) (x : F) (n : ℕ) : P.pole (x^n) = n*P.pole x := by
  by_cases hx : x = 0
  · subst x; cases n <;> simp [Place.pole]
  have ho : P.ord (x^n) = n*P.ord x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,P.ord_mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ]; ring
  unfold Place.pole; rw [ho,← mul_neg]
  by_cases h : 0 ≤ -P.ord x
  · rw [Int.toNat_mul (Int.natCast_nonneg _) h,Int.toNat_natCast]
  · rw [Int.toNat_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)),
      Int.toNat_eq_zero.mpr (by omega : -P.ord x ≤ 0), mul_zero]

private theorem pole_sum {ι : Type*} (P : Place k F) (f : ι → F) (s : Finset ι) (m : ℕ)
    (h : ∀ i ∈ s, P.pole (f i) ≤ m) : P.pole (∑ i ∈ s, f i) ≤ m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons]; exact (P.pole_add_le_max ..).trans (max_le (h i (Finset.mem_cons_self ..))
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj)))

theorem pole_monic_root (P : Place k F) {d : ℕ} (x : F) (c : Fin d → F)
    (he : x^d = ∑ i, c i * x^(i:ℕ)) : P.pole x ≤ ∑ i, P.pole (c i) := by
  cases d with
  | zero => simp at he
  | succ d =>
    have h (i : Fin (d+1)) : P.pole (c i * x^(i:ℕ)) ≤ (∑ j, P.pole (c j)) + d*P.pole x := by
      refine (pole_mul P ..).trans (add_le_add (Finset.single_le_sum (f := fun j ↦ P.pole (c j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) ?_)
      rw [pole_pow]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
    have h' := pole_sum P _ Finset.univ _ fun i _ ↦ h i
    rw [← he,pole_pow,Nat.succ_mul] at h'; omega

variable (k) [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

/-- Actual pole-degree height on a finite extension of `k(T)`. -/
def curveLaw : HeightLaw F where
  H := height k
  zero := by simpa only [map_zero] using (height_const (F := F) k 0)
  one := by simpa only [map_one] using (height_const (F := F) k 1)
  neg := height_neg k
  inv := height_inv k
  add := height_add_le k
  mul x y := by
    unfold height; rw [← finsum_add_distrib (finite_pole k x) (finite_pole k y)]
    exact finsum_le_finsum' (finite_pole k _) ((finite_pole k x).add (finite_pole k y)) (fun P ↦ pole_mul P x y)
  root {d} x c he := by
    classical
    let s := (finite_pole k x).toFinset
    calc height k x = ∑ P ∈ s, P.pole x := finsum_eq_sum_of_support_subset _ (fun _ h ↦ (finite_pole k x).mem_toFinset.mpr h)
         _ ≤ ∑ P ∈ s, ∑ i, P.pole (c i) := Finset.sum_le_sum fun P _ ↦ pole_monic_root P x c he
         _ = ∑ i, ∑ P ∈ s, P.pole (c i) := Finset.sum_comm
         _ ≤ _ := Finset.sum_le_sum fun i _ ↦ sum_pole_le_height k s (c i)

end
end MixedMinor
