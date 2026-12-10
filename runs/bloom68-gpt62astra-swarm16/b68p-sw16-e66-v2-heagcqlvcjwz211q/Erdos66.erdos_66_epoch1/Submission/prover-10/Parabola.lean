import FormalConjecturesUtil

/-! # Finite parabolic charts and their representation function -/

namespace Erdos66.FinitePlane

open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Number of ways to express `(X,Y)` as a sum of a point on each of the
charts `(x, x²/u)` and `(x, x²/v)`. The second input abscissa is forced. -/
def pairReps (X Y u v : F) : ℕ :=
    (Finset.univ.filter fun x : F ↦ x ^ 2 / u + (X - x) ^ 2 / v = Y).card

theorem pairReps_eq (hF : ringChar F ≠ 2) (X Y u v : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : u + v ≠ 0) :
    (pairReps X Y u v : ℤ) = 1 + quadraticChar F u * quadraticChar F v *
      quadraticChar F ((u + v) * Y - X ^ 2) := by
  classical
  let D := u * v * ((u + v) * Y - X ^ 2)
  have equiv (x : F) : x ^ 2 / u + (X - x) ^ 2 / v = Y ↔
      ((u + v) * x - u * X) ^ 2 = D := by
    dsimp [D]
    have eqn : ((u + v) * x - u * X) ^ 2 - u * v * ((u + v) * Y - X ^ 2) =
        ((x ^ 2 / u + (X - x) ^ 2 / v) - Y) * (u * v * (u + v)) := by
      field_simp
      ring
    conv_rhs => rw [← sub_eq_zero, eqn, mul_eq_zero]
    simp [hu, hv, hw, sub_eq_zero]
  have cards : pairReps X Y u v = {w : F | w ^ 2 = D}.toFinset.card := by
    refine Finset.card_bij' (fun x _ ↦ (u+v)*x-u*X)
      (fun w _ ↦ (w+u*X)/(u+v)) ?_ ?_ ?_ ?_
    · intro x hx
      simpa using (equiv x).1 (Finset.mem_filter.mp hx).2
    · intro w hw'
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (equiv _).2 ?_⟩
      have hy : w ^ 2 = D := by simpa using hw'
      rw [mul_div_cancel₀, add_sub_cancel_right, hy] <;> assumption
    · intro x hx
      simp [hw]
    · intro w hw'
      rw [mul_div_cancel₀, add_sub_cancel_right] <;> assumption
  rw [cards, quadraticChar_card_sqrts hF]
  simp only [D, map_mul, add_comm]

/-- Discrepancy bound for a family of parabolic charts with labels in `S` and `T`. -/
theorem signed_bound (hF : ringChar F ≠ 2) (X Y : F) (S T : Finset F)
    (hS : ∀ x ∈ S, x ≠ 0) (hT : ∀ y ∈ T, y ≠ 0)
    (hST : ∀ x ∈ S, ∀ y ∈ T, x + y ≠ 0) :
    |∑ z ∈ S ×ˢ T, ((pairReps X Y z.1 z.2 : ℤ) - 1)| ≤
      ∑ s ∈ (S ×ˢ T).image (fun z ↦ z.1 + z.2),
        |∑ z ∈ (S ×ˢ T).filter (fun z ↦ z.1 + z.2 = s),
          quadraticChar F z.1 * quadraticChar F z.2| := by
  classical
  let D := S ×ˢ T
  let f : F × F → F := fun z ↦ z.1 + z.2
  let h : F × F → ℤ := fun z ↦ quadraticChar F z.1 * quadraticChar F z.2
  let g : F → ℤ := fun s ↦ quadraticChar F (s * Y - X ^ 2)
  have q (z : F×F) (hz : z ∈ D) : (pairReps X Y z.1 z.2 : ℤ) - 1 = h z * g (f z) := by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
    rw [pairReps_eq hF _ _ _ _ (hS _ h1) (hT _ h2) (hST _ h1 _ h2)]
    simp [h, g, f]
  change |∑ z ∈ D, _| ≤ ∑ s ∈ D.image f, |∑ z ∈ D.filter (fun z ↦ f z = s), h z|
  rw [Finset.sum_congr rfl q, ← Finset.sum_fiberwise_of_maps_to (t := D.image f)
    (g := f) (fun x hx ↦ Finset.mem_image_of_mem f hx) (fun z ↦ h z * g (f z))]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  intro s hs
  have hg : |g s| ≤ 1 := by
    dsimp only [g]
    rcases quadraticChar_isQuadratic F (s*Y - X^2) with h0 | h0 | h0 <;> simp [h0]
  have eq2 : ∑ x ∈ D.filter (fun x ↦ f x = s), h x * g (f x) =
      (∑ x ∈ D.filter (fun x ↦ f x = s), h x) * g s := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [eq2, abs_mul]
  exact (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans_eq (mul_one _)

end Erdos66.FinitePlane