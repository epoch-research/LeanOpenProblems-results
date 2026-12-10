import Submission.Proof.FollowForceBinary
import Submission.Proof.FollowForcePrice
import Submission.Proof.FollowForceRectangle
import Submission.Proof.FollowForceBudget

/-! # Comparing the whole signed-history obstruction with four actual bills -/
namespace Audit104.FollowForce
open Audit104.Height Audit104.PoleLayer Audit104.FollowLocal Finset
open scoped Classical
noncomputable section

private theorem compare_prices (k x y a b : ℝ) :
    |k-(a-b)| ≤ |k-(x-y)| + |x-a| + |y-b| := by
  rw [show k-(a-b) = (k-(x-y))+(x-a)-(y-b) by ring]
  exact (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)

namespace Frame
variable {k F I E : Type*} [Field k] [Field F] [Algebra k F] (D : Frame I E F)

def ratio := sideRatio D.T.p D.T.q D.pin D.site

theorem ratio_ne (e : E) : D.ratio e ≠ 0 := div_ne_zero (D.bars.hub e).spoke_ne (D.bars.left e).spoke_ne

variable [Fintype E] [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- The upper ledger does not assume anything about rectangles. The two
candidate source histories are the all-stay prices at the ends of `p–q`.
If there are few clean follows, this *same* pair of pin-price arrays
approximates the measured side through all retained sites. -/
theorem history_upper {V : Finset (Place k F)} (hV : D.Supports V) {A M : ℕ} {β : ℝ}
    (hA : 0 < A) (hAn : A ≤ D.n) (hβ : 0 < β) (hhalf : β < 1/2)
    (mix : ∀ v : Place k F, (mixedSites D.T D.pin D.site v).card ≤ M) :
    ∑ e, sideCost V D.T.p D.T.q D.ratio (D.history V A β) (D.history V A β) e ≤
      noise D.n A M β * weight k D.pool D.pin + 4*(D.twoBills V β + D.exchange.twoBills V β) := by
  let err (v : V) (e : E) := edgeError v.1 D.pool D.pin A β (D.T.p e) (D.T.q e) (D.site e)
  let U := D.history V A β
  let loc (v : V) (e : E) := |(v.1.ord (D.ratio e) : ℝ) - (U v (D.T.p e)-U v (D.T.q e))|
  have hloc (v e) : loc v e ≤ err v e + D.deviation V A β v e + D.exchange.deviation V A β v e := by
    unfold err edgeError FollowLocal.residual; push_cast
    apply compare_prices
  have hh := sum_le_sum (s := univ) fun e _ ↦ sum_le_sum (s := univ) fun v _ ↦ hloc v e
  simp only [sum_add_distrib] at hh
  change ∑ e, ∑ v, loc v e ≤ _
  have he : ∑ e, ∑ v : V, err v e ≤ _ := D.binary_pq hV hA hAn hβ hhalf mix
  have hp := D.deviation_sum V A β hβ.le hhalf
  have hq := D.exchange.deviation_sum V A β hβ.le hhalf
  change ∑ e, ∑ v : V, D.exchange.deviation V A β v e ≤ 8*(A:ℝ)*weight k D.pool D.pin + 4*D.exchange.twoBills V β at hq
  apply hh.trans ((add_le_add (add_le_add he hp) hq).trans_eq ?_)
  unfold noise; ring

end Frame
end
end Audit104.FollowForce
