import Submission.E773.WigPop
import Submission.E773.PinReturn

/-! Callback-free instantiation of the Base-only popularity module using signed linear returns. -/

noncomputable section
namespace E773.WigPop
open Finset

open scoped Classical in
/-- The hypotheses at the natural scales contain no recurrence, codegree, packing,
or thin-slice assumption. The only scale thresholds in addition to
`N ≤ D ≤ KN, N ≤ XY, 0 ≤ u ≤ K/Y` are `64K³ ≤ X` and `8192K⁴ ≤ Y`. -/
theorem extract_signed {N X Y D K : ℕ} (S : Finset ℤ) (θ : ℤ → ℝ) (u : ℝ) (μ : ℤ × ℕ → ℝ)
    (hN : 0 < N) (hK : 0 < K) (hND : N ≤ D) (hDN : D ≤ K*N) (hXY : N ≤ X*Y)
    (hspan : 8*returnLoss K ≤ X) (hs : 32*pinDen K*K ≤ Y)
    (hu : 0 ≤ u) (hu' : u ≤ (K:ℝ)/Y) (hbox : S ⊆ intBox X) (hdens : X ≤ K*S.card)
    (hμ : ∀ p ∈ intBox (2*N) ×ˢ range D, 0 ≤ μ p)
    (hcap : ∀ p ∈ intBox (2*N) ×ˢ range D, μ p ≤ 1/(D:ℝ))
    (htot : ∑ p ∈ intBox (2*N) ×ˢ range D, μ p ≤ 1)
    (hrow : ∀ x ∈ S, 1/(K:ℝ) ≤ ∑ p ∈ intBox (2*N) ×ˢ range D with Hit D θ u x p.1 p.2, μ p) :
    Nonempty (RaySelection S N D K (pinSlice K) θ u μ) := by
  have hL : 0 < returnLoss K := by dsimp only [returnLoss]; positivity
  have hp := hN.trans_le hXY
  have hxy : 0 < X ∧ 0 < Y := by
    constructor <;> by_contra! hz <;> simp [Nat.eq_zero_of_le_zero hz] at hp
  apply extract_normalized S θ u μ hxy.1 hxy.2 (hN.trans_le hND) hK hND hDN hXY hu hu' hs
    hbox hdens hμ hcap htot hrow
  exact fun T hT ht => Pin.returnAt_of_dense hL hspan (D := pinDen K) le_rfl hT ht

end E773.WigPop
