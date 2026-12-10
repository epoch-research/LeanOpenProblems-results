import Submission.HeavyPowerGlue713
import Submission.HeavyResize713
import Submission.HeavyRounding713

/-! # Endpoint wrappers for the heavy-tester reduction

`eventually_dense_trough` is the conditional entry; `resize_free_of_abs` is
the exit from an approximate label count. The theorem below composes the
latter with the existing physical-to-class rounding, on its actual API. -/
namespace HeavyTag713
open SimpleGraph Route713 Finset Rounding
open scoped Classical

/-- The existing rounding hypotheses already suffice for the **exact** target
order after requesting class tolerance `resizeTolerance ε`. No lower bound
on `q` is needed beyond the one already used for that rounding. -/
theorem rounded_exact_order {V C : Type*} [Fintype V] [Fintype C]
    (G : SimpleGraph V) (part : C → Finset V) {s q : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hs : 10^10 ≤ s) (hq : 1 ≤ roundingTau (resizeTolerance ε)*q)
    (h : RoundInput G part s q ((roundingTau (resizeTolerance ε))^2)) :
    ∃ J : SimpleGraph (Fin (q^2)), NonFano.B.Free J ∧
      (1-ε)*(q:ℝ)^3 ≤ 2*(J.edgeFinset.card:ℝ) ∧ (offExcess J:ℝ) ≤ ε*(q:ℝ)^4 := by
  obtain ⟨R,hF,hm,he,hx⟩ := rounded_free_explicit G part (resizeTolerance_pos hε) hs hq h
  have small : roundingTau (resizeTolerance ε) ≤ 1/10^16 := min_le_right ..
  have q2 : 2 ≤ q := by
    by_contra! hsmall
    have q1 : (q:ℝ) ≤ 1 := by exact_mod_cast (show q ≤ 1 by omega)
    linarith only [hq,q1,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg q)]
  exact resize_free_of_abs R q2 (resizeTolerance_pos hε).le le_rfl hF hm he hx

end HeavyTag713
