import Submission.Upper.RegularCore

/-! # Transfer from almost-regular graphs to arbitrary graphs

Maximize the powered density before trimming and pruning. The regular
upper bound on the resulting core bounds the maximizer's score and hence
the original graph's score, with no change of exponent.
-/
namespace TuranLift
open RegularProof SimpleGraph

theorem regularization : TuranLift.Regularization := by
  classical
  intro W H γ hγ _hγ₁ hreg
  obtain ⟨M, hM, hscale⟩ := exists_scale hγ
  obtain ⟨C, hC, hbound⟩ := hreg (8*M)
  refine ⟨4*C, by positivity, ?_⟩
  intro V _ G _ hfree
  obtain ⟨s, hbest, hmax⟩ := exists_maximizer G γ
  let F := G.induce s
  have hscore : score F γ ≤ 4*C := by
    by_cases he : F.edgeFinset.card = 0
    · rw [score_eq, he, Nat.cast_zero, zero_div]
      positivity
    have he' := Nat.pos_of_ne_zero he
    obtain ⟨U, iU, hU, J, iJ, d, ⟨f⟩, hd, hdeg, hedges⟩ := regular_core F hγ hM hscale hmax he'
    have hfreeJ : H.Free J := fun h => hfree ((h.trans ⟨f.toCopy⟩).trans ⟨Copy.induce G s⟩)
    have hdJ := hbound U J d hd hdeg hfreeJ
    have hc := Fintype.card_le_of_injective f f.injective
    have hp : (Fintype.card U : ℝ)^γ ≤ (Fintype.card s : ℝ)^γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hc) hγ.le
    have hm : (0 : ℝ) < Fintype.card s := by exact_mod_cast vertex_pos_of_edge_pos F he'
    rw [score_eq, div_le_iff₀ (Real.rpow_pos_of_pos hm _)]
    calc
      (F.edgeFinset.card : ℝ) ≤ 4 * (Fintype.card s : ℝ) * d := by exact_mod_cast hedges
      _ ≤ 4 * (Fintype.card s : ℝ) * (C * (Fintype.card s : ℝ)^γ) :=
        mul_le_mul_of_nonneg_left (hdJ.trans (mul_le_mul_of_nonneg_left hp hC)) (by positivity)
      _ = _ := by rw [Real.rpow_add hm, Real.rpow_one]; ring
  rw [edges_eq_score_mul G γ]
  exact mul_le_mul_of_nonneg_right (hbest.trans hscore) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end TuranLift
