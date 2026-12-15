import Submission.Mix
import Submission.WingDef

/-!
# Collisions in opposite final blocks

After changing the input point using the first block, a collision asks for
one conjugate of a relative prefix to hit a specified value. Squaring and
resampling the middle blocks compares two such conjugates. Their agreement
is controlled by the twist estimate.
-/

namespace EP713
open Finset
open scoped Classical BigOperators

namespace Resample
open Equiv (Perm)

private lemma avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = (𝔼 a, 𝔼 b, f (a, b)) := by
  simpa only [univ_product_univ] using expect_product univ univ f

private lemma sq_avg_le {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (𝔼 a, f a)^2 ≤ 𝔼 a, (f a)^2 := by
  simpa only [one_pow, mul_one, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

private lemma agree_mul_le {X : Type} (x y z : X) :
    Round.err (x ≠ z) * Round.err (y ≠ z) ≤ Round.err (x ≠ y) := by
  by_cases h : x = z
  · subst x
    rw [show Round.err (z ≠ z) = 1 from if_neg (fun h => h rfl), one_mul, ne_comm (a := y)]
  · rw [show Round.err (x ≠ z) = 0 from if_pos h, zero_mul]
    exact Round.err_nonneg _

/-- Keep `i` and `x` fixed while resampling the second index. If both
samples hit the prescribed point, they agree with each other. -/
private lemma resample_sq {X I J : Type} [Fintype X] [Nonempty X] [Fintype I]
    [Nonempty I] [Fintype J] (f : I → J → Perm X) (g : I → Perm X) :
    (𝔼 p : I × J, 𝔼 x, Round.err (f p.1 p.2 x ≠ g p.1 x))^2 ≤
    𝔼 q : I × (J × J), 𝔼 x, Round.err (f q.1 q.2.1 x ≠ f q.1 q.2.2 x) := by
  rw [avg_prod, avg_prod]
  refine (sq_avg_le _).trans (expect_le_expect fun i _ => ?_)
  rw [expect_comm, expect_comm (univ : Finset (J × J))]
  refine (sq_avg_le _).trans (expect_le_expect fun x _ => ?_)
  rw [sq, Fintype.expect_mul_expect, avg_prod]
  exact expect_le_expect fun j _ => expect_le_expect fun k _ => agree_mul_le _ _ _

/-- Use the point `A x` after the first full block on the left. -/
private lemma conjugate_err {X : Type} (A E V Z T : Perm X) (x : X) :
    Round.err ((V * (T * A)) x ≠ (Z * (T * E)) x) =
    Round.err ((T⁻¹ * (Z⁻¹ * V) * T) (A x) ≠ (E * A⁻¹) (A x)) := by
  simp only [Ne, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_eq, Equiv.symm_apply_apply]

/-- At `T z`, agreement of the conjugates means that the twist formed
with the relative middle word `S * T⁻¹` fixes this point. -/
private lemma twist_err {X : Type} (T S v : Perm X) (z : X) :
    Round.err ((T⁻¹ * v * T) z ≠ (S⁻¹ * v * S) z) =
    Round.err (((S * T⁻¹)⁻¹ * v⁻¹ * (S * T⁻¹) * v) (T z) ≠ T z) := by
  simp only [Ne, Perm.mul_apply, Perm.inv_def]
  rw [Equiv.eq_symm_apply, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp only [Perm.mul_apply, Equiv.symm_apply_apply]

private def regroup {I : Type} : Five I ≃ (I × I) × Three I where
  toFun s := ((s.1, s.2.2), s.2.1)
  invFun q := (q.1.1, q.2, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
    {n : ℕ} {δ : ℝ} {P : ℕ → I → Perm X}

omit [Nonempty X] [Nonempty I] in
private lemma prefix_mix2 (h : Scatter P n δ) (i : Fin n) (hi : i.val+1 < n) :
    Mix2 (P (i.val+1)) δ := by
  simpa only [h.start, inv_one, mul_one] using
    h.part 0 (i.val+1) (Nat.succ_pos _) i.isLt (by simpa using hi)

/-- Mix the relative prefix using whichever prefix is proper. -/
private lemma outer_mix (h : Scatter P n δ) (i j : Fin n) (hne : i.val+1 < n ∨ j.val+1 < n) :
    Mix2 (fun p : I × I => (P (j.val+1) p.2)⁻¹ * P (i.val+1) p.1) δ := by
  rcases hne with hi | hj
  · have hm : Mix2 (fun p : I × I => (P (j.val+1) p.1)⁻¹ * P (i.val+1) p.2) δ := by
      refine Mix2.fst (fun e a => (P (j.val+1) e)⁻¹ * P (i.val+1) a) fun e => ?_
      simpa only [mul_one] using (prefix_mix2 h i hi).lr (P (j.val+1) e)⁻¹ 1
    exact hm.equiv (Equiv.prodComm I I)
  · refine Mix2.fst (fun a e => (P (j.val+1) e)⁻¹ * P (i.val+1) a) fun a => ?_
    simpa only [one_mul] using (prefix_mix2 h j hj).inv.lr 1 (P (i.val+1) a)

/-- Condition on all but the last block of the fresh middle sample. -/
private lemma middle_mix {H : I → Perm X} (h : Mix H δ) :
    Mix (fun q : Three I × Three I => midPerm H q.2 * (midPerm H q.1)⁻¹) δ := by
  refine Mix.fst (fun t t' => midPerm H t' * (midPerm H t)⁻¹) fun t => ?_
  refine Mix.fst (fun a bc => midPerm H (a, bc) * (midPerm H t)⁻¹) fun a => ?_
  refine Mix.fst (fun b c => midPerm H (a, b, c) * (midPerm H t)⁻¹) fun b => ?_
  simpa only [midPerm, one_mul, ← mul_assoc] using h.lr 1 (H b * H a * (midPerm H t)⁻¹)

end Resample

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
    {n : ℕ} {δ : ℝ} {P : ℕ → I → Equiv.Perm X}

open Resample in
/-- Opposite final blocks, at least one of which is stopped early. -/
theorem suffix_rare (h : Scatter P n δ) (i j : Fin n) (hne : i.val+1 < n ∨ j.val+1 < n) :
    (𝔼 s : Five I, 𝔼 x, Round.err ((visit P s (some (false,4,i)) x ≠
            visit P s (some (true,4,j)) x)))^2 ≤ (Fintype.card X:ℝ)⁻¹ + 2*δ := by
  let T := midPerm (P n)
  let v (p : I × I) := (P (j.val+1) p.2)⁻¹ * P (i.val+1) p.1
  let u (p : I × I) := P n p.2 * (P n p.1)⁻¹
  let f (p : I × I) (t : Three I) := (T t)⁻¹ * v p * T t
  let W (q : Three I × Three I) := T q.2 * (T q.1)⁻¹
  have hv : Mix2 v δ := outer_mix h i j hne
  have hw : Mix W δ := middle_mix h.full
  rw [two_mul]
  calc
    _ = (𝔼 r : (I × I) × Three I, 𝔼 z, Round.err (f r.1 r.2 z ≠ u r.1 z))^2 := by
      refine congrArg (fun r : ℝ => r^2) ?_
      refine Fintype.expect_equiv regroup _ _ fun s =>
        Fintype.expect_equiv (P n s.1) _ _ fun x => ?_
      exact conjugate_err (P n s.1) (P n s.2.2) (P (i.val+1) s.1)
        (P (j.val+1) s.2.2) (T s.2.1) x
    _ ≤ 𝔼 r : (I × I) × (Three I × Three I), 𝔼 z,
        Round.err (f r.1 r.2.1 z ≠ f r.1 r.2.2 z) := resample_sq f u
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) ((hv.twist hw (fun q => (W q)⁻¹)).agree 1)
      refine expect_congr rfl fun r _ => Fintype.expect_equiv (T r.2.1) _ _ fun z => ?_
      exact twist_err (T r.2.1) (T r.2.2) (v r.1) z

end EP713
