import Submission.TrimOrder

/-! # Fixed-gate upper order and cheap degree capping

`E713.Trim.upper_order` bounds the extremal number at every order.
`E713.Trim.cheap_cap` gives a spanning subgraph losing at most `ε * scale n`
**arcs**, uniformly over all free hosts. Neither result assumes an asymptotic
formula for the extremal number. -/
namespace E713.Trim
open SimpleGraph Filter
noncomputable section

/-- An arbitrarily cheap degree cap at a fixed multiple of `√n`. -/
theorem cheap_cap (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (Gate.graph k).Free G →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ x, ((nb H x).card : ℝ) ≤ K * Real.sqrt n) ∧
        (arcs G:ℝ) - ε*scale n ≤ arcs H := by
  obtain ⟨C,hC⟩ := upper_order k hk
  let c := 2 * max C 1
  have hc : 0 < c := by dsimp [c]; linarith only [le_max_right C 1]
  have coeff : 2*C ≤ c := mul_le_mul_of_nonneg_left (le_max_left C 1) (by norm_num)
  let L := max 2 (16*c/ε)
  have hL : 2 ≤ L := le_max_left _ _
  have hl : 0 < L := by linarith
  have cost : 16*c/L ≤ ε := (div_le_iff₀ hl).mpr (by
    have h := (div_le_iff₀ hε).mp (show 16*c/ε ≤ L from le_max_right _ _)
    simpa only [mul_comm L ε] using h)
  have record (m : ℕ) : (2:ℝ)*extremalNumber m (Gate.graph k) ≤ c*scale m := by
    have sm : 0 ≤ scale m := by unfold scale; positivity
    linarith only [hC m, mul_le_mul_of_nonneg_right coeff sm]
  refine ⟨L^2*c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn G hf
  have he : arcs G ≤ 2 * extremalNumber n (Gate.graph k) := by simpa only [Fintype.card_fin] using arcs_le_extremal hf
  have total : (arcs G:ℝ) ≤ c*scale n := (show (arcs G:ℝ) ≤ 2*(extremalNumber n (Gate.graph k):ℝ) by exact_mod_cast he).trans (record n)
  obtain ⟨H,sub,degree,loss⟩ := isolate_record hn hf hc hL total fun m _ => record m
  refine ⟨H,sub,degree,?_⟩
  linarith only [loss, mul_le_mul_of_nonneg_right cost (show 0 ≤ scale n by unfold scale; positivity)]

end
end E713.Trim
