import Submission.E66DyadicTape
import Submission.E66SlopeIDs

/-! # Carry cells and the immutable physical-field plan

One block bit and one base-wrap bit work *simultaneously* for all rows and width selectors.
They keep every ordered pair of integer slope sums fixed, which is important when applying
the interval discrepancy to a product with character coefficients.
-/
set_option autoImplicit false
noncomputable section
namespace E66DynamicSigns
open Finset SignBalance

/-- The natural lookup is affine in the base representative on either wide half. -/
theorem tagArg_liftTag {m : ℕ} [NeZero m] (w b : Bool) (t : ZMod m) :
    tagArg w (liftTag b t) = (if w && b then m else 0) + t.val := by
  cases w
  · simp [tagArg]
  · cases b
    · change (((0+t.val : ℕ) : ZMod (2*m))).val = 0+t.val
      apply ZMod.val_natCast_of_lt; have := t.val_lt; omega
    · change (((m+t.val : ℕ) : ZMod (2*m))).val = m+t.val
      apply ZMod.val_natCast_of_lt; have := t.val_lt; omega

/-- In particular a color-separator test on one such cell has no repeated left tags. -/
theorem injective_tagArg_liftTag {m : ℕ} [NeZero m] (w b : Bool) :
    Function.Injective (fun t : ZMod m ↦ tagArg w (liftTag b t)) := by
  intro i j h
  simpa using congrArg (fun n : ℕ ↦ (n:ZMod m)) h

def baseWrap {m : ℕ} (j t : ZMod m) : Bool := decide (j.val < t.val)

theorem base_sum {m : ℕ} [NeZero m] (j t : ZMod m) :
    t.val + (j-t).val = j.val + if baseWrap j t then m else 0 := by
  by_cases h : j.val < t.val
  · have hn : t.val ≤ j.val + m := by have := t.val_lt; omega
    have he : ((j.val+m-t.val : ℕ) : ZMod m) = j-t := by rw [Nat.cast_sub hn]; simp
    rw [← he,ZMod.val_natCast_of_lt (by omega),if_pos (by simp [baseWrap,h])]; omega
  · simp [baseWrap,h,ZMod.val_sub (le_of_not_gt h)]; omega

/-- The high bit of the reflected wide tag is the target high bit minus the input high bit
minus the borrow, i.e. xor on the three bits. -/
theorem reflect_liftTag {m : ℕ} [NeZero m] (jh hi : Bool) (j t : ZMod m) :
    liftTag jh j - liftTag hi t = liftTag ((jh ^^ hi) ^^ baseWrap j t) (j-t) := by
  have hbase := congrArg (fun n : ℕ ↦ (n:ZMod (2*m))) (base_sum j t)
  have htwo : (m : ZMod (2*m)) + m = 0 := by rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]
  apply sub_eq_iff_eq_add.mpr
  cases jh <;> cases hi <;> cases h : baseWrap j t <;>
    simp only [liftTag,h,Bool.xor_self,Bool.false_xor,Bool.xor_false,
      Bool.false_eq_true,↓reduceIte,Nat.zero_add,Nat.add_zero,Nat.cast_add] at hbase ⊢ <;>
    first | linear_combination -hbase | linear_combination -hbase - htwo

/-- A common partition into at most four natural intervals for *all* left/right factor
flags: fix the left block `hi` and whether `t.val > j.val`. The integers on the right are
then constant. Adding two fixed row offsets gives exactly the constant slope sum required
in a parabola discriminant or a branch-color test, even for different sign rows. -/
theorem tagArg_reflected_sum {m : ℕ} [NeZero m] (jh hi l r : Bool) (j t : ZMod m) :
    tagArg l (liftTag hi t) + tagArg r (liftTag jh j - liftTag hi t) =
      (if l && hi then m else 0) + (if r && ((jh ^^ hi) ^^ baseWrap j t) then m else 0) +
      j.val + (if baseWrap j t then m else 0) := by
  rw [reflect_liftTag,tagArg_liftTag,tagArg_liftTag]
  have h := base_sum j t; omega

/-- Every target has the form needed in `tagArg_reflected_sum`, for the *same* prime and any
base modulus (primality of the tag modulus is not needed). -/
theorem exists_liftTag {m : ℕ} [NeZero m] (J : ZMod (2*m)) :
    ∃ (b : Bool) (t : ZMod m), liftTag b t = J := by
  have hj := J.val_lt
  by_cases h : J.val < m
  · refine ⟨false,(J.val:ZMod m),?_⟩
    change (((0+(J.val:ZMod m).val : ℕ) : ZMod (2*m))) = J
    rw [ZMod.val_natCast_of_lt h,Nat.zero_add,ZMod.natCast_zmod_val]
  · refine ⟨true,((J.val-m:ℕ):ZMod m),?_⟩
    simp only [liftTag,if_true,ZMod.val_natCast_of_lt (show J.val-m < m by omega),
      Nat.add_sub_of_le (le_of_not_gt h),ZMod.natCast_zmod_val]

end E66DynamicSigns

namespace E66SlopeIDs
open E66DynamicSigns

theorem grid_lt {R Q B : ℕ} (t : Fin R × Fin Q) : grid B Q t < B+R*Q := by
  have h := (finProdFinEquiv t).isLt
  change t.2.val + Q*t.1.val < R*Q at h
  unfold grid; omega

/-- The one finite stage choice: all possible edges and all their old/new tags enter the
same private grid and one common residue class. For every sufficiently large field prime
in that class *all* denominators and pairwise sums are nonzero. For length ≥ 2 cycles use
`det_of_move` with `H=B+R*Q+1`, the very same cutoff as here. -/
theorem exists_signed_cohort (R Q K : ℕ) (hk : 0<K) (ω : RowTape) :
    ∃ B ≥ 1, ∃ ℓ : Fin R × Fin Q → ℕ, PrimeSigns.PrivatePrimes (grid B Q) ℓ ∧
      ∃ M > 0, ∃ u, PrimeSigns.SignClass (grid B Q (R:=R)) (gridSigns ω) M u ∧
        ∀ p : ℕ, 2*(B+R*Q+1)^K < p →
        (∀ t : Fin R × Fin Q, (grid B Q t : ZMod p) ≠ 0) ∧
        (∀ t s : Fin R × Fin Q, (grid B Q t : ZMod p) + (grid B Q s : ZMod p) ≠ 0) := by
  obtain ⟨B,hB,ℓ,h,M,hM,_,hs⟩ := exists_grid R Q 1
  obtain ⟨u,hu⟩ := hs (gridSigns ω) (gridSigns_cases ω)
  refine ⟨B,hB,ℓ,h,M,hM,u,hu,fun p hp ↦ ?_⟩
  have hK : B+R*Q+1 ≤ (B+R*Q+1)^K := by
    simpa using Nat.pow_le_pow_right (n:=B+R*Q+1) (by omega) (show 1 ≤ K by omega)
  constructor
  · intro t he; apply Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (h.ne_zero t)) _ ((ZMod.natCast_eq_zero_iff _ _).mp he)
    have := grid_lt (B:=B) t; omega
  · intro t s; exact cast_add_ne_zero (Nat.add_pos_left (Nat.pos_of_ne_zero (h.ne_zero t)) _)
      (by have := grid_lt (B:=B) t; have := grid_lt (B:=B) s; omega)

end E66SlopeIDs
