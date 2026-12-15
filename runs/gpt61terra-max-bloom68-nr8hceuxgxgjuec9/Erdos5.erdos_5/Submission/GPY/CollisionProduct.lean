import Submission.GPY.SingularCollision

/-!
# Reducing a product tail to one pair at a time

If all factors are at least one, the product is bounded by the largest
factor raised to the number of factors.  This elementary observation yields
a pointwise bound on the square of the collision-majorant excess by a sum of
one-distance excesses.  There is no probabilistic or analytic assumption.
-/

open Finset
open scoped BigOperators

namespace GPY.CollisionProduct

open GPY.SingularCollision

/-- For factors at least one, a squared product excess is bounded by the sum
of the `2|s|`-power excesses.  The empty case is included. -/
theorem prod_sub_one_sq_le_sum_pow_sub_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    ((∏ i ∈ s, f i) - 1) ^ 2 ≤ ∑ i ∈ s, (f i ^ (2 * s.card) - 1) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
    have hfm : 1 ≤ f m := hf m hm
    have hp : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hf
    have hpow : 1 ≤ f m ^ s.card := one_le_pow₀ hfm
    have hprod : (∏ i ∈ s, f i) ≤ f m ^ s.card := by
      calc
        _ ≤ ∏ _i ∈ s, f m := by
          apply Finset.prod_le_prod (fun i hi => by linarith [hf i hi])
          intro i hi
          exact hmax i hi
        _ = _ := Finset.prod_const _
    have hsq : ((∏ i ∈ s, f i) - 1) ^ 2 ≤ (f m ^ s.card - 1) ^ 2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
    have hsq' : (f m ^ s.card - 1) ^ 2 ≤ f m ^ (2 * s.card) - 1 := by
      have heq : f m ^ (2 * s.card) = (f m ^ s.card) ^ 2 := by
        rw [Nat.mul_comm, pow_mul]
      rw [heq]
      nlinarith
    have hsum : f m ^ (2 * s.card) - 1 ≤ ∑ i ∈ s, (f i ^ (2 * s.card) - 1) := by
      apply Finset.single_le_sum (fun i hi => ?_) hm
      exact sub_nonneg.mpr (one_le_pow₀ (hf i hi))
    exact hsq.trans (hsq'.trans hsum)
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

/-- For a set of `k` shifts, the collision-majorant square excess reduces to
`k²` ordered-pair contributions, each with exponent `2k²`. -/
theorem collisionMajorant_sub_one_sq_le (S : Finset ℕ) (Y : ℕ) :
    (collisionMajorant S Y - 1) ^ 2 ≤
      ∑ a ∈ S, ∑ b ∈ S,
        (gapWeight S.card Y (Nat.dist a b) ^ (2 * S.card ^ 2) - 1) := by
  classical
  let P := S.product S
  let f : ℕ × ℕ → ℝ := fun ab => gapWeight S.card Y (Nat.dist ab.1 ab.2)
  have h := prod_sub_one_sq_le_sum_pow_sub_one P f (fun ab hab => gapWeight_ge_one _ _ _)
  have hcard : P.card = S.card ^ 2 := by simp [P, pow_two]
  rw [hcard] at h
  dsimp [P, f] at h
  rw [Finset.prod_product, Finset.sum_product] at h
  simpa [collisionMajorant] using h

#print axioms prod_sub_one_sq_le_sum_pow_sub_one
#print axioms collisionMajorant_sub_one_sq_le

end GPY.CollisionProduct
