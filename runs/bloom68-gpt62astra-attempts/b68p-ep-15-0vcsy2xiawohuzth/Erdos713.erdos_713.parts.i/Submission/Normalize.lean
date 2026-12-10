import Submission.NormalizeApprox
import Submission.NormalizeCap
import Submission.NormalizeVariance

/-! # Initial regularization at the sharp edge limit (capacity four)

The diagonal layout has small variance without any uniform trim. Isolate its
high-degree vertices, retaining the old labels. The restricted layout still
has small error, and the sharp moment estimate applies once more.
-/
namespace E713
open SimpleGraph Filter Topology Normalize
open scoped Classical
noncomputable section

theorem hasLayoutSeq_of_edgeLimit (hL : LayoutBound) (hT : TrimBound) {n : ℕ→ℕ}
    (hn : Tendsto n atTop atTop) (G : ∀i, SimpleGraph (Fin (n i)))
    (free : ∀i, H.Free (G i)) (e : EdgeLimit n G) : HasLayoutSeq n := by
  obtain ⟨B,L,sub,eB,errB⟩ := diagonal_layout hL hT hn G free e
  have varB := variance_limit hn L eB errB
  let C (i : ℕ) := cap (B i)
  let K (i : ℕ) : Layout (C i) := restrictLayout (L i) (cap_le (B i))
  have eC : EdgeLimit n C := by
    have hB : Tendsto (fun i => ec (B i) / size32 (n i)) atTop (𝓝 1) := eB
    have low : Tendsto (fun i => ec (B i) / size32 (n i) - variance (B i)/(n i : ℝ)^2) atTop (𝓝 1) := by
      simpa only [sub_zero] using hB.sub varB
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hB
    · filter_upwards [hn.eventually_gt_atTop 0] with i hi
      simpa only [Fintype.card_fin] using cap_ratio_lower (B i) (by simpa only [Fintype.card_fin] using hi)
    · exact Eventually.of_forall fun i => div_le_div_of_nonneg_right (ec_mono (cap_le (B i))) (by positivity)
  have errC : Tendsto (fun i => (layoutErr (K i) : ℝ)/(n i : ℝ)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds errB
    · exact Eventually.of_forall fun i => by positivity
    · exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (restrict_err (L i) (cap_le (B i)))) (sq_nonneg _)
  exact ⟨C,K,5,fun i => free_sub ((cap_le (B i)).trans (sub i)) (free i),fun i => cap_trim (B i),
    eC,errC,variance_limit hn K eC errC⟩

end
end E713
