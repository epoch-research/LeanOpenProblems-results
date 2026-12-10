import Submission.Proof.W31.RootReserve
import Submission.Proof.Work1.PairSmooth
import Submission.Proof.Work7.CoarseMass

/-! # Physical root reserve for the two-marker replacement -/

namespace Pass31
open Finset Filter PairTree1 Real
open scoped ArithmeticFunction.Moebius

/-- The physical two-marker lower bound, before estimating either the masked
main gain or the signed discrepancy of the new rows. Only the original,
untouched paths are charged the coarse row error. -/
theorem eventually_pair_height_reserve :
    ∃ C > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P Q : Finset ℕ)
      (D : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → ℕ), Geometry (root X) P Q D Z →
      let m0 (p q : ℕ) := ordinaryMain ⟨(X : ℝ) / ((p : ℝ) * q), q, false⟩
      let J (p q : ℕ) := (State.mk (D p q) (Z p q) false).pathProducts.filter (fun d => ¬ q ∣ d)
      (-(C * X * (1 + log (log X)) / (log X)^2) +
        ∑ p ∈ P, ∑ q ∈ Q, Smooth7.mass * X / ((p : ℝ) * q) *
          ((∑ d ∈ J p q, (μ d : ℝ) / d) - m0 p q)) +
        (∑ p ∈ P, ∑ q ∈ Q, ∑ d ∈ J p q, (μ d : ℝ) *
          (Smooth7.rowMass A X (d*p*q) - Smooth7.mass * ((X : ℝ) / (d*p*q : ℕ)))) ≤
        smoothSurvivor A X := by
  obtain ⟨C, hC, hbase⟩ := eventually_square_root_reserve Smooth7.mass_pos.le Smooth7.coarseConst_nonneg
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbase, eventually_gt_atTop (0 : ℕ)] with X reserve hX
  intro A P Q D Z g m0 J
  have hU := untouched_subset (root X) P Q
  have hr := reserve _ hU (Smooth7.rowMass A X) fun _ hl =>
    Smooth7.rowMass_error A hX (mem_paths.mp (hU hl)).prod_pos
  exact reserve_recombine _ P Q J (fun _ _ d => (μ d : ℝ)) m0 (Smooth7.rowMass A X)
    hr (root_main_split g.passed) (smooth_le A g)

end Pass31
