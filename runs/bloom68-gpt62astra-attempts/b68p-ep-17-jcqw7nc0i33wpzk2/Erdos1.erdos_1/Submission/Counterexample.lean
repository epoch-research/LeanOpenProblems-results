import Submission.Portal
import Submission.Balanced
import Submission.SmithGap
import Submission.Scalar
import Submission.BinaryLanes

/-! Combine the balanced lattice and its mixed-radix lift.  In ambient
 dimension `m+1`, deleting the coordinate sum gains a factor `r+2` in
 determinant.  Binary expansion realizes that gain in the normalized height. -/

namespace E1

open scoped BigOperators

/-- There are sum-distinct sets of positive integers with arbitrarily small
ratio of ambient height to number of subsets. -/
theorem counterexample (c : ℝ) (hc : 0 < c) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ N ≠ 0 ∧
      (N : ℝ) ≤ c * 2^A.card := by
  -- Depth can be chosen before any of the dimensions or dyadic widths.
  obtain ⟨r, hr⟩ := exists_nat_gt (2/c)
  have hrc : 2 < ((r : ℝ)+2)*c := by
    have h := (div_lt_iff₀ hc).mp hr
    linarith
  obtain ⟨m, C, hcol, hcube, hpos, hcost⟩ := portal_exists r 1 one_pos
  obtain ⟨H, hdet, hgap⟩ := balanced_matrix C (r+2) hcol hcube
  have hH : 0 < H.det := by
    rw [hdet] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  obtain ⟨U, d, hd, hprod, hsgap⟩ := smith_gap H hH.ne' hgap
  have hcost' : ((r:ℝ)+2)*(H.det:ℝ) < 2 * (2:ℝ)^(m+1) := by
    rw [hdet] at hcost
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast,
      one_add_one_eq_two] using hcost
  have hK : |((∏ i, d i : ℤ) : ℝ)| < c * 2^(m+1) := by
    rw [← Int.cast_abs, hprod, abs_of_pos hH]
    apply lt_of_mul_lt_mul_left (a := (r:ℝ)+2) _ (by positivity)
    exact hcost'.trans (by simpa only [mul_assoc] using
      mul_lt_mul_of_pos_right hrc (by positivity : 0 < (2:ℝ)^(m+1)))
  obtain ⟨k, b, hshort, hsize⟩ := scalar_lift U d hd hsgap _ hK
  obtain ⟨N, A, hA, hsum, hN, hcard, hmax⟩ := binary_lanes b hshort _ hsize
  refine ⟨N, A, hA, hsum, hN, hmax.trans_eq ?_⟩
  rw [hcard, Nat.mul_comm (m+1), pow_mul, pow_succ (2:ℝ) k, mul_pow,
    pow_succ ((2:ℝ)^k) m]
  ring

end E1
