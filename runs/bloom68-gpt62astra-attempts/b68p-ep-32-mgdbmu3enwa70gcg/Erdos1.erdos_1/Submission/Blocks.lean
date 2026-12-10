import Submission.Schedule
import Submission.Decode

/-! A schedule with small initial bad-site potential gives one factor of
compression. Its radix is `K + c` for `K = 2 ^ vs.length` and `c = pot d vs 1`.
There are `vs.length + 1` digits, and `c ≤ K/2`, so the radix is at most
three quarters of the number of binary inputs. -/
namespace Erdos1Flow

private theorem pot_bounds (d : ℤ) (vs : List ℤ) (x : ℤ) :
    0 ≤ pot d vs x ∧ pot d vs x ≤ (2 : ℤ) ^ vs.length := by
  induction vs generalizing x with
  | nil => simp only [pot, List.length_nil, pow_zero]; split <;> decide
  | cons v vs ih =>
    have hp := ih (v + 1)
    have hm := ih (v - 1)
    have hx := ih x
    simp only [pot, List.length_cons, pow_succ]
    split <;> constructor <;> omega

private theorem weights_bound (d : ℤ) (vs : List ℤ) :
    ∀ i, |weights d vs i| ≤ (2 : ℤ) ^ vs.length := by
  induction vs with
  | nil => exact fun i => i.elim0
  | cons v vs ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have hp := pot_bounds d vs (v + 1)
      have hm := pot_bounds d vs (v - 1)
      simp only [weights, Fin.cons_zero, bias, abs_le, List.length_cons, pow_succ]
      omega
    · simp only [weights, Fin.cons_succ, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), List.length_cons, pow_succ]
      have h := ih j
      omega

/-- Blocks with arbitrarily prescribed imbalance. -/
theorem hasBlock (d : ℤ) (hd : 2 ≤ d) : HasBlock d := by
  obtain ⟨vs, hv, hsize⟩ := exists_schedule d hd
  have hc := pot_bounds d vs 1
  have hK : (0 : ℤ) < 2 ^ vs.length := by positivity
  refine ⟨vs.length + 1, radix d vs, blockWeights d vs, ?_, ?_, ?_, block_kernel d vs hv⟩
  · unfold radix; omega
  · rw [radix, pow_succ]; omega
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [blockWeights, Fin.cons_zero, abs_of_nonneg hc.1, radix]; omega
    · simp only [blockWeights, Fin.cons_succ, radix]
      have := weights_bound d vs j
      omega

end Erdos1Flow
