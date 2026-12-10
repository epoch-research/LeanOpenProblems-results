import Submission.E773.Fiber15
import Submission.E773.AxisCaps15
import Submission.E773.RichLabels4

/-!
# Rich labels for the square-trade chart

The response is measured on the starred axes. Removing the star costs at most
`32 / H` on each distinct palette pair, after which fiber differencing gives
the actual ternary correlation `Fiber15.S`. Its pointwise cap lets
`RichLabels.of_data` select labels without any chart estimates as hypotheses.
-/

namespace E773.RichChart
open Finset

/-- Remove the palette normalization from the response. No nonemptiness or
support hypothesis is needed for this step. -/
theorem sum_axis_norms_of_tradeForm {Y : ℕ} {f g h k : Wave} {η : ℝ}
    (hresp : η ≤ ‖tradeForm Y f g h k‖) :
    η * ((palette Y).card : ℝ)^2 ≤
      ∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, ‖axis Y m n f g h k‖ := by
  by_cases hempty : (palette Y).card = 0
  · simp [card_eq_zero.mp hempty]
  have hpos : 0 < ((palette Y).card : ℝ)^2 := by positivity
  rw [tradeForm, norm_div, norm_pow, Complex.norm_natCast, le_div_iff₀ hpos] at hresp
  exact hresp.trans <| (norm_sum_le ..).trans <| sum_le_sum fun _ _ => norm_sum_le ..

variable {Y K : ℕ} {f g h k : Wave}
variable (hf : Supported Y f) (hf₂ : massSq Y f ≤ 1)
  (hg : Supported Y g) (hh : Supported Y h) (hk : Supported Y k)
  (hg₁ : UnitBound g) (hh₁ : UnitBound h) (hk₁ : UnitBound k)
  (hK : 1 ≤ K) (hY : RichLabels.cost K ≤ Y) (hP : Y ≤ K * (palette Y).card)
  (hτ : ∀ n : ℕ, n ≤ 2 * rootN Y → 4 * (n.divisors.card : ℝ)^2 ≤ (K : ℝ))
include hf hf₂ hg hh hk hg₁ hh₁ hk₁ hK hY hP hτ

/-- Rich-label extraction from a lower bound for the sum of starred axis norms. -/
theorem of_axis_norms
    (hresp : (1 / (K : ℝ)) * ((palette Y).card : ℝ)^2 ≤
      ∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, ‖axis Y m n f g h k‖) :
    ∃ T : Finset GapEnergy.Triple, rootN Y ≤ RichLabels.cost K * T.card ∧
      ∀ t ∈ T, RichLabels.Good Y K f (fun m n d => Fiber15.S Y m n d f h k) t := by
  apply RichLabels.of_data hf hf₂ hK hY hP hτ
    (fun m n => axis Y m n f g h k) (fun m n => Fiber15.rawAxis Y m n f g h k)
    (fun m n d => Fiber15.S Y m n d f h k) hresp
  · intro m hm n hn hne
    refine (Cap.norm_axis_sub_rawAxis_le_power hm hn hne hf hf₂ hg₁ hh₁ hk₁).trans ?_
    rw [gapH, Nat.cast_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · intro m hm n hn hne
    exact Fiber15.rawAxis_sq_le hm hn hne hf hg hh hk hf₂ hg₁ hh₁ hk₁
  · intro m hm n hn hne d
    exact (Complex.re_le_norm _).trans (Cap.norm_triAxis_le hm hn hne hf hf₂ hh₁ hk₁ d)

/-- A response of height `1/K` for the trade form yields rich labels for the
true ternary correlation with the same cost as `RichLabels.of_data`. -/
theorem of_tradeForm (hresp : 1 / (K : ℝ) ≤ ‖tradeForm Y f g h k‖) :
    ∃ T : Finset GapEnergy.Triple, rootN Y ≤ RichLabels.cost K * T.card ∧
      ∀ t ∈ T, RichLabels.Good Y K f (fun m n d => Fiber15.S Y m n d f h k) t :=
  of_axis_norms hf hf₂ hg hh hk hg₁ hh₁ hk₁ hK hY hP hτ (sum_axis_norms_of_tradeForm hresp)

end E773.RichChart
