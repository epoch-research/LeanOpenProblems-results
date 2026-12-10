import Submission.Proof66.Research.HashNorm
import Submission.Proof66.Research.HashReduction
/-! # Splitting conjugate branches by digit hashes

We isolate the final algebraic step from number-field lifting and positional digit
splitting. For each congruence evaluation, the multiplied slope matrices act by
*scalars*. A common integral midpoint and pairwise proportional integer digit differences
therefore force every hash collision to occur among the few antipodal collisions
on a single finite-field affine line. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Hash
open Finset
open scoped BigOperators
noncomputable section
variable {I J Eval K : Type*} [Fintype I] [Field K] [DecidableEq K]

def keyEval (ev : Eval → (I → ℤ) →+ K) (D : ℕ) (Φ : (Fin D → K) → K)
    (x : Fin D → I → ℤ) (σ : Eval) : K := Φ fun h => ev σ (x h)

/-- Collision bound, with the integral midpoint/proportionality consequences of the
coarse part of the key as hypotheses. `rσ j` is the (cleared) slope belonging to j. -/
theorem collision_bound_of_evals (D b : ℕ) (Φ : (Fin D → K) → K)
    (hΦ : ∀ u v, v ≠ 0 → ∀ T : Finset K,
     (T.filter fun t => Φ (u + t • v) = Φ (u + (-t) • v)).card ≤ b)
    (ev : Eval → (I → ℤ) →+ K) (A : J → Matrix I I ℤ) (r : Eval → J → K)
    (B : Finset J)
    (heig : ∀ σ j, j ∈ B → ∀ z, ev σ ((A j).mulVec z) = r σ j * ev σ z)
    (hr : ∀ σ j, j ∈ B → r σ j ≠ 0) (hinj : ∀ σ, Set.InjOn (r σ) B)
    (U : Fin D → I → ℤ) (d : J → Fin D → I → ℤ)
    (hsep : ∀ j, j ∈ B → ∃ σ h, ev σ (d j h) ≠ 0)
    (hrel : ∀ i ∈ B, ∀ j ∈ B, ∀ h, (A i).mulVec (d j h) = (A j).mulVec (d i h))
    (hhit : ∀ j ∈ B, keyEval ev D Φ (U + d j) = keyEval ev D Φ (U - d j)) :
    B.card ≤ b := by
  classical
  rcases B.eq_empty_or_nonempty with he | ⟨j0,h0⟩
  · simp [he]
  obtain ⟨σ,h,hne⟩ := hsep j0 h0
  let v : Fin D → K := fun g => ev σ (d j0 g) / r σ j0
  let u : Fin D → K := fun g => ev σ (U g)
  have hv : v ≠ 0 := by
    intro ha
    have he := congrFun ha h
    exact (div_ne_zero hne (hr σ j0 h0)) (by simpa [v] using he)
  have hd (j : J) (hj : j ∈ B) (g:Fin D) : ev σ (d j g) = r σ j * v g := by
    have h := congrArg (ev σ) (hrel j0 h0 j hj g)
    simp only [heig σ _ h0, heig σ _ hj] at h
    change ev σ (d j g) = r σ j * (ev σ (d j0 g) / r σ j0)
    rw [←mul_div_assoc,eq_div_iff (hr σ j0 h0),mul_comm]
    exact h
  let T := B.image (r σ)
  apply (Finset.card_le_card_of_injOn (r σ) (t := T.filter fun t => Φ (u+t•v) = Φ (u+(-t)•v)) ?_ (hinj σ)).trans
    (hΦ _ _ hv _)
  intro j hj
  apply mem_filter.mpr; refine ⟨mem_image_of_mem _ hj, ?_⟩
  have hEq := congrFun (hhit j hj) σ
  unfold keyEval at hEq
  change (Φ fun g => ev σ (U g)+r σ j * v g) = Φ fun g => ev σ (U g)+(-r σ j) * v g
  simpa only [Pi.add_apply,Pi.sub_apply,map_add,map_sub,hd j hj,
    neg_mul,sub_eq_add_neg,map_neg] using hEq

/-- The odd-degree norm hash usable with the matrix collision bound. -/
theorem exists_hash_for_evals [Finite K] [NeZero (2:K)] (D s : ℕ) (hDs : D ≤ s^2) :
    ∃ Φ : (Fin D → K) → K, ∀ u v, v ≠ 0 → ∀ T : Finset K,
      (T.filter fun t => Φ (u+t•v) = Φ (u+(-t)•v)).card ≤ 2*s-1 := by
  obtain ⟨Φ, -, hh⟩ := Erdos66Research.exists_normLineHash_with_collisions (K := K) D s hDs
  exact ⟨Φ,hh⟩

end
end Erdos66Hash
