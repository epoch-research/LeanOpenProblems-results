import Submission.Order

/-! A rank bound for disjoint occurrence of arbitrary families on a finite set. -/
namespace ES548
open Finset

/-- The failure rank of disjoint simultaneous occurrence is subadditive. -/
theorem rank_box {V : Type*} [DecidableEq V] (m : OrderMean V) (X : Finset V)
    (A B : Finset V → Prop) : rank m X (box A B) ≤ rank m X A + rank m X B := by
  classical
  have fail_nonneg (C : Finset V → Prop) (I : Finset V) : 0 ≤ fail C I := by
    unfold fail
    split <;> norm_num
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : box A B X
    · -- In the last-symbol identity the top failure vanishes; use induction on the erasures.
      refine le_of_mul_le_mul_left (a := (X.card : ℚ) + 1) ?_ (by positivity)
      simp only [rank, mul_add, m.last]
      rw [add_add_add_comm (fail A X) _ (fail B X) _, ← sum_add_distrib]
      apply add_le_add
      · rw [show fail (box A B) X = 0 by simp [fail, h]]
        exact add_nonneg (fail_nonneg A X) (fail_nonneg B X)
      · exact sum_le_sum fun v hv => ih (X.erase v) (erase_ssubset hv)
    · -- A set and its relative complement cannot both witness their respective families.
      calc
        rank m X (box A B) = 1 := rank_false m X fun _ hI hb => h (mono_box A B hI hb)
        _ = m.avg X (fun _ => 1) := (m.const X 1).symm
        _ ≤ m.avg X (fun I => fail A I + fail B (X \ I)) := by
          apply m.mono
          intro I hI
          by_cases ha : A I
          · have hb : ¬ B (X \ I) := fun hb =>
              h ⟨I, hI, X \ I, sdiff_subset, disjoint_sdiff, ha, hb⟩
            simp [fail, ha, hb]
          · rw [show fail A I = 1 by simp [fail, ha]]
            exact le_add_of_nonneg_right (fail_nonneg B (X \ I))
        _ = rank m X A + rank m X B := by simp only [rank, m.add, m.reverse]

end ES548
