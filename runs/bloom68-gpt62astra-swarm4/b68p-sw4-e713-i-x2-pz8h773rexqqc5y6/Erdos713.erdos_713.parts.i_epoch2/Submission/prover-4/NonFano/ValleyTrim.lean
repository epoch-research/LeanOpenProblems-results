import Submission.NonFano.ValleyMoments

/-! # Changing the first, accuracy-dependent cap to the fixed cap 6

For `s = √n`, each vertex of degree `d > 6s` pays `d*s` out of its
squared error `(d-3s)²`. The total charge bounds all the edges lost in the
spanning trim, not just the number of high vertices. Reapplying the moment
inequalities avoids having to compare absolute deviations under deletion.
-/

namespace NonFano.Valley
open Finset SimpleGraph StarTest
noncomputable section
variable {n : ℕ}

/-- Sharp excess decreases under spanning edge deletions. -/
theorem excess_mono {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) (k : ℕ) : excess G k ≤ excess H k := by
  unfold excess; apply sum_le_sum; intro p _
  by_cases he : p.1 = p.2
  · simp [he]
  · simp only [he, ne_eq, not_false_eq_true, if_true]
    exact Nat.sub_le_sub_right (codeg_le_of_copy (Copy.ofLE _ _ h) p.1 p.2) k

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Edge-count loss in the **same** order when vertices of degree `> 6√n`
are isolated. The bound uses the actual squared error of the original graph. -/
theorem fixedTrim_edgeRatio_le (hn : 0 < n) :
    edgeRatio G ≤ edgeRatio (trimmed G (6 * Real.sqrt n)) + 2 * varianceRatio G := by
  let s := Real.sqrt n
  let S := highSet G (6*s)
  let H := trimmed G (6*s)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hh (v : Fin n) (hv : v ∈ S) : (G.degree v : ℝ)*s ≤ ((G.degree v : ℝ)-3*s)^2 := by
    have h₁ : 6*s ≤ (G.degree v : ℝ) := ((mem_highSet G).mp hv).le
    have h₂ : s ≤ (G.degree v : ℝ) := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), sq_nonneg s]
  have hm : (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + ∑ v ∈ S, (G.degree v : ℝ) := by
    exact_mod_cast card_edges_le_onSet_compl_add G S
  have hc : (∑ v ∈ S, (G.degree v : ℝ))*s ≤ varianceMass G := calc
    _ = ∑ v ∈ S, (G.degree v : ℝ)*s := sum_mul ..
    _ ≤ ∑ v ∈ S, ((G.degree v : ℝ)-3*s)^2 := sum_le_sum hh
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have he : 2*(G.edgeFinset.card : ℝ)*s ≤ 2*(H.edgeFinset.card : ℝ)*s + 2*varianceMass G := by
    linarith only [mul_le_mul_of_nonneg_right hm hs, hc]
  change edgeRatio G ≤ edgeRatio H + 2 * varianceRatio G
  rw [edgeRatio_eq_mul G hn, edgeRatio_eq_mul H hn, varianceRatio]
  calc
    _ ≤ (2*(H.edgeFinset.card : ℝ)*s + 2*varianceMass G)/(n : ℝ)^2 :=
      div_le_div_of_nonneg_right he (sq_nonneg _)
    _ = _ := by dsimp [s]; ring

/-- A common finite error envelope for the five normalized quantities. -/
structure Close (ε : ℝ) : Prop where
  edges : |edgeRatio G - 3| ≤ ε
  excess : excessRatio G ≤ ε
  dev : devRatio G ≤ ε
  variance : varianceRatio G ≤ ε
  z : |zRatio G - 9| ≤ ε

/-- Upgrade a possibly large first cap to 6. The factor 400 is inessential;
the estimate is linear in the error and uniform in that first cap. -/
theorem close_fixedTrim (hn : 0 < n) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 400*δ ≤ ε)
    (he : 3-4*δ ≤ edgeRatio G) (hx : excessRatio G ≤ δ) (hd : diagRatio G ≤ δ) :
    Close (trimmed G (6*Real.sqrt n)) ε := by
  let H := trimmed G (6*Real.sqrt n)
  have hle : H ≤ G := trimmed_le ..
  have hv := (moment_bounds G hn he hx hd).2.2.2.1
  have hloss := fixedTrim_edgeRatio_le G hn
  change edgeRatio G ≤ edgeRatio H + 2*varianceRatio G at hloss
  have he' : 3-58*δ ≤ edgeRatio H := by linarith
  have hx' : excessRatio H ≤ δ := le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (excess_mono hle 9)) (sq_nonneg (n : ℝ))) hx
  have hcard : H.edgeFinset.card ≤ G.edgeFinset.card := card_le_card (edgeFinset_mono hle)
  have hd' : diagRatio H ≤ δ := le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (n : ℝ))) hd
  obtain ⟨hz₁,hz₂,he₂,hv₂,hdev⟩ := moment_bounds H hn he' hx' hd'
  change Close H ε
  refine ⟨abs_le.mpr ⟨?_,?_⟩, ?_, ?_, ?_, abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

end
end NonFano.Valley
