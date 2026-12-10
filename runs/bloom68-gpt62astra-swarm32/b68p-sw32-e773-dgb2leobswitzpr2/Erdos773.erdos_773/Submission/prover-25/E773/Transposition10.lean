import Submission.E773.CubeTrace10
import Submission.E773.GridOps10
import Submission.E773.TraceAMGM10

/-! # Removing the derivative divisibility restriction by transposition

Character orthogonality on the first grid feeds the cube transposition identity. After a
pointwise diagonal AM–GM bound, the two coprime-grid images are injective and still have
high order. The resulting tails have the same unweighted derivative set for every frame.
-/

namespace E773
noncomputable section
open MeasureTheory
open scoped BigOperators
open CubeTrace10 TraceAMGM10

private def diag10 (N : ℕ) (z : RF) (h : ℤ) (w : T) : ℝ :=
  ∫ x : T, ‖W N z h x‖^2 * ‖W N z h (x+w)‖^2

private theorem diag10_nonneg (N : ℕ) (z : RF) (h : ℤ) (w : T) :
    0 ≤ diag10 N z h w := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem transposed10 {N c : ℕ} (hc : 0 < c) (z : RF)
    (hs : supp (box N) z) (w : T) :
    (c : ℝ) * (∑ h ∈ (box (2*N)).filter (fun h => (c:ℤ)∣h), diag10 N z h w) =
      ∑ g ∈ box (2*N), ∑ b ∈ torsionGrid c, (corr N z g b w).re := by
  have hC : (c : ℂ) * (∑ h ∈ (box (2*N)).filter (fun h => (c:ℤ)∣h), corr N z h 0 w) =
      ∑ g ∈ box (2*N), ∑ b ∈ torsionGrid c, corr N z g b w := by
    calc
      _ = ∑ h ∈ box (2*N), (∑ b ∈ torsionGrid c, e ((-h) • b)) * corr N z h 0 w := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [GridOps10.sum_e_zsmul hc]
        by_cases hh : (c:ℤ) ∣ h <;> simp [hh]
      _ = ∑ b ∈ torsionGrid c, ∑ h ∈ box (2*N), e ((-h) • b) * corr N z h 0 w := by
        simp only [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ b ∈ torsionGrid c, ∑ g ∈ box (2*N), corr N z g b w :=
        Finset.sum_congr rfl fun b _ => trace_transpose N z hs b w
      _ = _ := Finset.sum_comm
  have h0 (h : ℤ) : corr N z h 0 w = (diag10 N z h w : ℂ) := corr_zero (W N z h) w
  simpa only [h0, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hC

/-- Uniformly transpose a stride-constrained high alias sum to an unconstrained sum on
one high grid. The two complementary natural parameters must be positive and coprime. -/
theorem transposition10 (N c m Q : ℕ) (hc : 0 < c) (hm : 0 < m) (hcm : c.Coprime m)
    (z : RF) (hs : supp (box N) z) :
    (c:ℝ) * (∑ h ∈ (box (2*N)).filter (fun h => (c:ℤ) ∣ h),
      ∑ w ∈ (torsionGrid m).filter (Q < addOrderOf ·),
      ∫ x : T, ‖W N z h x‖^2 * ‖W N z h (x+w)‖^2) ≤
    ∑ g ∈ box (2*N), ∑ v ∈ (torsionGrid (c*m)).filter (Q < addOrderOf ·),
      ∫ x : T, ‖W N z g x‖^2 * ‖W N z g (x+v)‖^2 := by
  let U := (torsionGrid m).filter (Q < addOrderOf ·)
  let V := (torsionGrid (c*m)).filter (Q < addOrderOf ·)
  let B := torsionGrid c
  let H := box (2*N)
  calc
    _ = ∑ w ∈ U, (c:ℝ) * ∑ h ∈ H.filter (fun h => (c:ℤ) ∣ h), diag10 N z h w := by
      rw [← Finset.mul_sum, Finset.sum_comm]; rfl
    _ = ∑ w ∈ U, ∑ g ∈ H, ∑ b ∈ B, (corr N z g b w).re :=
      Finset.sum_congr rfl fun w _ => transposed10 hc z hs w
    _ = ∑ g ∈ H, ∑ b ∈ B, ∑ w ∈ U, (corr N z g b w).re := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ g ∈ H, ∑ b ∈ B, ∑ w ∈ U, (diag10 N z g (b+w)/2 + diag10 N z g (w-b)/2) :=
      Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun w _ =>
        re_corr_le (W N z g) (continuous_W N z g) b w
    _ ≤ ∑ g ∈ H, ∑ v ∈ V, diag10 N z g v := by
      refine Finset.sum_le_sum fun g _ => ?_
      have ha := GridOps10.sum_add_le hc hm hcm (Q := Q) (diag10 N z g) (diag10_nonneg N z g)
      have hs' := GridOps10.sum_sub_le hc hm hcm (Q := Q) (diag10 N z g) (diag10_nonneg N z g)
      simp only [Finset.sum_add_distrib, ← Finset.sum_div]
      dsimp only [B, U, V]
      linarith only [ha, hs']

/-- Positive-interval support, with the reindexed alias sum under the Haar integral.
This form is directly composable with `FrameAlias.integrated_frame_tail`. -/
theorem transposition10_mul_sum (N c m Q : ℕ) (hc : 0 < c) (hm : 0 < m) (hcm : c.Coprime m)
    (z : RF) (hs : supp (pos N) z) :
    (c:ℝ) * (∑ h ∈ (box (2*N)).filter (fun h => (c:ℤ) ∣ h),
      ∑ w ∈ (torsionGrid m).filter (Q < addOrderOf ·),
      ∫ x : T, ‖W N z h x‖^2 * ‖W N z h (x+w)‖^2) ≤
    ∑ g ∈ box (2*N), ∫ x : T, ‖W N z g x‖^2 *
      ∑ v ∈ (torsionGrid (c*m)).filter (Q < addOrderOf ·), ‖W N z g (x+v)‖^2 := by
  have hsub : pos N ⊆ box N := by
    intro n hn
    simp only [pos, box, Finset.mem_Icc] at hn ⊢
    omega
  apply (transposition10 N c m Q hc hm hcm z (fun n hn => hs n fun ha => hn (hsub ha))).trans_eq
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [Finset.mul_sum]
  symm
  refine integral_finsetSum _ fun v _ => ?_
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  fun_prop

end
end E773
