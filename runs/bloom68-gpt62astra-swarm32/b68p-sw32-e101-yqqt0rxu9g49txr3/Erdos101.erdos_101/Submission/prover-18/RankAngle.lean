import Submission.RankPotential
import Submission.ConeLens

/-! From physical secants of the strict lower rank to good inverse-rank anchors. -/
namespace Erdos101.RankPotential
open scoped BigOperators InnerProductSpace
open Set Finset Metric

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma angle_under_error {δ E k : ℝ} {v d r : V}
    (hδ : 0<δ) (herr : ‖d-r‖ ≤ E) (h : δ*‖v‖*(‖d‖-k) ≤ ⟪v,d⟫_ℝ)
    (hlarge : 2*(E+k+E/δ) ≤ ‖r‖) : (δ/2)*‖v‖*‖r‖ ≤ ⟪v,r⟫_ℝ := by
  have ht := norm_sub_le_norm_sub_add_norm_sub r d 0
  simp only [sub_zero,norm_sub_rev r d] at ht
  have hin := real_inner_le_norm v (d-r)
  rw [inner_sub_right] at hin
  have he : δ*(E/δ)=E := by field_simp
  have hh : δ/2*‖r‖ ≤ δ*(‖d‖-k)-E := by
    nlinarith [mul_le_mul_of_nonneg_left hlarge hδ.le,mul_le_mul_of_nonneg_left ht hδ.le,
      mul_le_mul_of_nonneg_left herr hδ.le]
  nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg v),mul_le_mul_of_nonneg_left herr (norm_nonneg v)]

/-- The rank-potential/finite ray count interface. `good` consists of physical marks.
The incoming estimate for the strict ranks may have bounded additive error. -/
theorem angleOn_inverse [ProperSpace V] (n : I → V) (b : I → ℝ) (good : Set V)
    {M K δ k c : ℝ} (hδ : 0<δ) (hc : 0<c)
    (tie : ∀ p : V, (∑ i, if height n b i p=0 then ‖n i‖ else 0) ≤ M)
    (hmargin : ∀ e∈good, Margin n b e c)
    (hphys : ∀ e∈good, ∀ p, δ*‖p-e‖*(‖rank n b 0 p - rank n b 0 e‖-k)
        ≤ ⟪p-e,rank n b 0 p-rank n b 0 e⟫_ℝ)
    (hK : 2*(2*M+k+2*M/δ) ≤ K) :
    ConeLens.AngleOn (interior (zonogon n)) ((rank n b (1/2)) '' good) (invRank n b) (δ/2) K := by
  rintro a r ⟨e,heg,rfl⟩ hr hKr
  let p := invRank n b r
  have hpe : invRank n b (rank n b (1/2) e) = e :=
    invRank_ball (hmargin e heg) (mem_ball_self hc)
  rw [hpe]
  have he := (strict_error (rank_supports n b (by norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1) e)).trans (tie e)
  have hh := (strict_error (supports_interior n b hr)).trans (tie p)
  apply angle_under_error hδ _ (hphys e heg p) (hK.trans hKr)
  rw [show rank n b 0 p-rank n b 0 e-(r-rank n b (1/2) e) =
        (rank n b (1/2) e-rank n b 0 e)-(r-rank n b 0 p) by abel]
  linarith [norm_sub_le (rank n b (1/2) e-rank n b 0 e) (r-rank n b 0 p)]
end Erdos101.RankPotential
