import Submission.Proof66.Research.SlopeMatrix
import Submission.Proof66.Research.SlopeData

/-!
# Slopes of a fixed-sum, fixed-sign tag fiber

The square-class identities distinguish slope squares even after choosing
different systems of square roots at the two tags.  In particular the
single-evaluation slope map on this fiber is injective and avoids zero.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.SlopeData

variable {J : ℕ} {K : Type*} [Field K] {d : Fin J → ℕ} {η : ℕ} {s : Fin J → Bool}
  {α β : Fin J → K} {v : Fin J → Fin J} {B : Finset (Fin J)} {h sign : ℕ}

/-- Equality of squared slopes on the tag fiber forces equality of the first labels;
`α` and `β` may be two different sign choices of the same roots. -/
theorem eq_tag_of_sq_eq_on_fiber (hm : (mass d η : K) ≠ 0)
    (hd : Function.Injective fun i => (d i : K))
    (hα : ∀ i, α i ^ 2 = (c d η s i : K)) (hβ : ∀ i, β i ^ 2 = (c d η s i : K))
    (hcommon : ∀ i ∈ B, d i + d (v i) = h) (hh : (h : K) ≠ 0)
    (hsign : ∀ i ∈ B, signClass s i (v i) = sign)
    {i k : Fin J} (hi : i ∈ B) (hk : k ∈ B)
    (heq : (theta d η s α i (v i))^2 = (theta d η s β k (v k))^2) : i = k := by
  have eqh (a) (ha : a ∈ B) : (d a : K) + d (v a) = h := by
    rw [← Nat.cast_add, hcommon a ha]
  exact eq_first_of_theta_sq_eq hm hd hα hβ ((eqh i hi).trans (eqh k hk).symm)
    (by rwa [eqh i hi]) ((hsign i hi).trans (hsign k hk).symm) heq

/-- A simultaneous injectivity and nonvanishing certificate on a finite tag fiber. -/
theorem theta_injOn_fiber (hm : (mass d η : K) ≠ 0)
    (hd : Function.Injective fun i => (d i : K)) (hα : ∀ i, α i ^ 2 = (c d η s i : K))
    (hcommon : ∀ i ∈ B, d i + d (v i) = h) (hh : (h : K) ≠ 0)
    (hsign : ∀ i ∈ B, signClass s i (v i) = sign) :
    (∀ i ∈ B, theta d η s α i (v i) ≠ 0) ∧
      Set.InjOn (fun i => theta d η s α i (v i)) (↑B : Set (Fin J)) := by
  refine ⟨fun i _ => theta_ne_zero hm hα i (v i), ?_⟩
  intro i hi k hk heq
  exact eq_tag_of_sq_eq_on_fiber hm hd hα hα hcommon hh hsign hi hk (congrArg (· ^ 2) heq)

open Erdos66Research.RootOrder

/-- The cleared integer slope operator corresponding to the actual radicand and amplitude. -/
abbrev tagSlopeMatrix (d : Fin J → ℕ) (η : ℕ) (s : Fin J → Bool) (i j : Fin J) :
    Matrix (Finset (Fin J)) (Finset (Fin J)) ℤ :=
  slopeMatrix (fun a => (c d η s a : ℤ)) (amp d η s i j : ℤ) i j

/-- Evaluation of the tag's slope matrix is multiplication by its scalar slope `theta`.
In particular this holds for roots in the physical field and for each signed tuple
of roots in an auxiliary field. -/
theorem mulEval_tagSlopeMatrix (hα : ∀ i, α i ^ 2 = (c d η s i : K)) (i j : Fin J)
    (X : Finset (Fin J) → ℤ) :
    mulEval (Int.castRingHom K) α ((tagSlopeMatrix d η s i j).mulVec X) =
      theta d η s α i j * mulEval (Int.castRingHom K) α X := by
  have hr (a : Fin J) : α a ^ 2 = Int.castRingHom K (c d η s a : ℤ) := by simpa using hα a
  simpa only [theta, tagSlopeMatrix, Int.coe_castRingHom, Int.cast_natCast] using
    (mulEval_slopeMatrix (Int.castRingHom K) _ α hr (amp d η s i j : ℤ) i j X)

end Erdos66.SlopeData
