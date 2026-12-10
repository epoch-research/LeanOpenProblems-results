import Submission.Iterate
import Submission.Compose
import Submission.ExtractAnchor
import Submission.RowOfAnchor
import Submission.DyadicPack

/-!
# Counterexamples from iterated odd cyclic packings

The odd cyclic block sends `(z₁,…,z_r)` to `(z₁+z₂/2,…,z_r+z₁/2)`.
If only the last input need not be integral, a block in the open unit cube
has input sum of absolute value less than one. Block sums can thus serve as
coordinates in a previous packing. The projected covolume of the new packing
is that of the old packing times `(1 + 2⁻ʳ)^m / (3/2)`, where `m` is the old
ambient dimension. Taking long blocks gives a geometric decrease. Finally,
primitive integral approximations and binary digit expansion realize these
packings as sum-distinct sets of integers.
-/

namespace CyclicPack

private def improve {I : Type} [Fintype I] [DecidableEq I] (s : Stage I) (k : ℕ) :
    Stage (I × Fin (2*k+1)) where
  a := (s.a, Fin.last _)
  A := composeMat s.A k
  h := (3/2) * s.h
  hpos := mul_pos (by norm_num) s.hpos
  det_ne := by rw [composeMat_det]; exact mul_ne_zero (by positivity) s.det_ne
  columnSum := composeMat_cols s.A k s.a s.h s.columnSum
  short := s.shortLift k (composeMat s.A k) (composeMat_act s.A k)

private theorem step (b : Bundle) : ∃ b' : Bundle, b'.s.density ≤ b.s.density * (3/4 : ℚ) := by
  obtain ⟨k,_,hk⟩ := exists_cycle_shrink (Fintype.card b.I)
  refine ⟨⟨b.I × Fin (2*k+1), inferInstance, inferInstance, improve b.s k⟩, ?_⟩
  change |(composeMat b.s.A k).det| / ((3/2)*b.s.h) ≤ (|b.s.A.det|/b.s.h)*(3/4)
  rw [composeMat_det, abs_mul, abs_of_nonneg (show 0 ≤ (1 + (1/2:ℚ)^(2*k+1))^Fintype.card b.I by positivity)]
  calc _ = (|b.s.A.det|/b.s.h) * ((1 + (1/2:ℚ)^(2*k+1))^Fintype.card b.I / (3/2)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hk (div_nonneg (abs_nonneg _) b.s.hpos.le)

/-- The ratio of the maximum element to the number of subsets has infimum zero. -/
theorem counterexamples (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∃ A : Finset ℕ, N ≠ 0 ∧
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) ∧
      (N : ℝ) ≤ C * 2^A.card := by
  obtain ⟨b,hb⟩ := arbitrarily_small_of_step step C hC
  obtain ⟨d,S,hS,hcols,⟨L,hL⟩,hsep⟩ :=
    extractAnchor b.s.a b.s.A b.s.h b.s.det_ne b.s.columnSum b.s.short
  obtain ⟨l,hl,a,hsize,hrow⟩ := row_of_anchor S b.s.h b.s.hpos hcols L hL hsep C (by rwa [hS])
  exact dyadicPack (Nat.succ_pos d) hl a (by simpa using hsize) hrow

end CyclicPack
