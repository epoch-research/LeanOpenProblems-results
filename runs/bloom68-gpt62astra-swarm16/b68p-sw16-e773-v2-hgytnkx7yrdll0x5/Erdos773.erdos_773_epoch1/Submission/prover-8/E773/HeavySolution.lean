import Submission.E773.Front15
import Submission.E773.PeakChirp
import Submission.E773.InverseBudget
import Submission.E773.HeavyBridge10

/-! # From a one-heavy trade response to an original-wave chirp

`Front15` gives true peaks at `C = (P*S)^50`, where `A = 2^20*K^5`,
`P = 64*A`, and `S = P^1112`.  `PeakChirp` needs height `C^32000000000000`
for the inverse, in addition to the initial sieve height `P^11120`.
The same divisor room that fed the sieve supplies the inverse on these peaks.
-/
namespace E773.HeavySolution
open Filter InverseBudget

/-- The original-wave correlation costs `D = C^32000000000000`. -/
def cost (K : ℕ) : ℕ := PeakChirp.loss (Front15.loss K)

/-- A single polynomial lower cutoff for the two finite theorems. -/
def height (K : ℕ) : ℕ := max (Front15.height K) (cost K)

private lemma le_peakLoss {K : ℕ} (hk : 0 < K) : K ≤ Front15.loss K := by
  have hp := hk.trans_le (Front15.le_scale K)
  have hs : 0 < Front15.threshold K := pow_pos hp _
  exact (Front15.le_scale K).trans <| (Nat.le_mul_of_pos_right _ hs).trans
    (Nat.le_pow (by decide : 0 < 50))

/-- Output on the actual `SliceRows` labels, with a single common parity
and carrier, from a response of the original `tradeForm`. -/
theorem truePeaks_of_tradeForm {Y K : ℕ} {f g h k : Wave}
    (hr : FrontReady4.Ready Y K) (hY : Front15.height K ≤ Y)
    (hf : Supported Y f) (hg : Supported Y g) (hh : Supported Y h) (hk : Supported Y k)
    (hmf : massSq Y f ≤ 1) (hbg : UnitBound g) (hbh : UnitBound h) (hbk : UnitBound k)
    (hresp : 1/(K:ℝ) ≤ ‖tradeForm Y f g h k‖) :
    ∃ (p : Fin 2) (F : Finset SliceRows.Label) (u : SliceRows.Label → ℝ),
      PeakChirp.ChartLabels Y F ∧ rootN Y ≤ Front15.loss K * F.card ∧
        SliceRows.TruePeaks Y (Front15.loss K) F (RayParity.part p f)
          (RayParity.part p h) (RayParity.part p k) u :=
  Front15.of_tradeForm hr hY hf hg hh hk hmf hbg hbh hbk hresp

set_option exponentiation.threshold 60000 in
/-- The combined finite inverse has no analytic antecedent besides the
normalized physical one-heavy input and the trade response. -/
theorem finite_inverse (Y : ℕ) : FinInv height cost FrontReady4.Ready Y := by
  intro K hr hY f g h k hf hg hh hk hmf hbg hbh hbk hresp
  obtain ⟨p,F,u,hbox,hcard,hpeaks⟩ := truePeaks_of_tradeForm hr (max_le_iff.mp hY).1
    hf hg hh hk hmf hbg hbh hbk hresp
  have hKC := le_peakLoss (lt_of_lt_of_le (by decide : 0 < 2) hr.hK)
  have ht : PeakChirp.TauBound Y (PeakChirp.budget (Front15.loss K)) := by
    intro j hj
    exact ((hr.tau j (hj.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)))).trans hKC).trans
      (Nat.le_pow (by decide : 0 < 60000))
  exact PeakChirp.of_parity F p false false f h k u (hr.hK.trans hKC) (max_le_iff.mp hY).2
    ht hbox hcard hf hmf hh hk hbh hbk hpeaks

private theorem poly_scale : InverseBudget.Poly Front15.scale :=
  (InverseBudget.Poly.const 64).mul ((InverseBudget.Poly.const (2^20)).mul (InverseBudget.Poly.id.pow 5))

private theorem poly_peakLoss : InverseBudget.Poly Front15.loss :=
  (poly_scale.mul (poly_scale.pow 1112)).pow 50

private theorem poly_cost : InverseBudget.Poly cost := poly_peakLoss.pow 32000000000000

/-- Unconditional first-slot power saving on the rich filter. -/
theorem firstSlotPower : HeavyBridge10.FirstSlotPower := by
  apply InverseBudget.firstSlotPower (l := RichEndpoint.richFilter) inf_le_left
    (height := height) (cost := cost) (Good := FrontReady4.Ready)
    ((poly_scale.pow 11120).max poly_cost) poly_cost _
    (FrontReady4.admissible inf_le_left RichEndpoint.eventually_rich) (.of_forall finite_inverse)
  exact (eventually_ge_atTop (1 : ℕ)).mono fun K hk =>
    pow_pos (lt_of_lt_of_le (show 0 < K from hk) (le_peakLoss hk)) _

end E773.HeavySolution

namespace E773.Matched

/-- The one-heavy inverse, slot symmetries and clipping give the matched estimate. -/
theorem heavyPower : HeavyPower := HeavyBridge10.heavyPower_of_firstSlot HeavySolution.firstSlotPower

end E773.Matched
