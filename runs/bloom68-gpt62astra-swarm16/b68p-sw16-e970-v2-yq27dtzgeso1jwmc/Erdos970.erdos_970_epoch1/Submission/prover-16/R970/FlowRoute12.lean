import Submission.R970.FlowPairs12
import Submission.R970.FlowLeaves12

/-! # Direct f167/f185 client: a fixed micro-exponent and an arbitrary fixed odd axis count

One can replace the prime-band predicate by a productive-cell predicate in the SAME local
hypothesis. The policy never changes the full kernel, even while trying that predicate.
-/
namespace LowerFlow12
open Finset Real Filter
open scoped Classical
noncomputable section

namespace Flow
variable {S C : Type*}

def batchLen (s : ℕ) := (s+3)/2
def Ylo (L : ℝ) := L^(4/100:ℝ)
def Yhi (L : ℝ) := L^(7/100:ℝ)

/-- The asymptotic threshold is before **all** states, predicates and even the flow. In particular
the coefficient of `phi/L` is absolute, not a function of the axis count or slab exponent. -/
theorem f167_scales (s : ℕ) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Window (batchLen s) c (Ylo L) (Yhi L) L ∧ A*log L ≤ Ylo L := by
  have hm : 0 < batchLen s := by unfold batchLen; omega
  filter_upwards [eventually_window hm hc (by norm_num : (4/100:ℝ) < 7/100) (by norm_num : (7/100:ℝ) < 1),
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 4/100)).const_mul_left A).eventuallyLE,
    eventually_ge_atTop (0:ℝ)] with L hW hA hL
  exact ⟨hW,(le_abs_self (A*log L)).trans (by simpa [Ylo,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hL _)] using hA)⟩

variable (D : Flow S C)
/-- A literal local input and three simultaneous finite outputs: reciprocal prefix mass,
distinct prefixes with extraction witnesses, and marked probability on complete stopped paths. -/
theorem f167 (s : ℕ) (A : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop,
    ∀ (x : S), D.Y x ≤ A*log L → ∀ mark : S → List C → Prop,
    (∀ z, Ylo L ≤ D.Y z → D.Y z ≤ Yhi L → c*D.t z/D.Y z ≤
      ∑ w ∈ (D.words (batchLen s) z).filter (mark z), D.prob z w) →
    let F := D.prefixes (batchLen s) mark (Ylo L) (Yhi L) L x
    let T := D.policy (batchLen s) mark (Ylo L) (Yhi L) L x
    D.phi x/(12*L) ≤ ∑ w ∈ F, D.raw w ∧
      (∀ w ∈ F, D.Valid x w ∧ D.inMacro L (D.last x w) ∧ D.Occurs (batchLen s) mark (Ylo L) (Yhi L) x w) ∧
      1/2 ≤ ∑ w ∈ (D.tips x T).filter (fun w => ¬T.Skips w), D.prob x w := by
  filter_upwards [f167_scales s A hc] with L hL x hx mark hq
  have hm : 0 < batchLen s := by unfold batchLen; omega
  replace hq : ∀ z, Ylo L ≤ D.Y z → D.Y z ≤ Yhi L → c*D.t z/D.Y z ≤ D.q (batchLen s) mark z := by
    simpa only [D.q_eq_sum] using hq
  exact ⟨D.marked_mass hm hc hL.1 mark hq x (hx.trans hL.2),fun _ hw => D.mem_prefixes hL.1 mark x hw,
    D.marked_terminal_share hm hc hL.1 mark hq x (hx.trans hL.2)⟩
end Flow

namespace Pairs.Labels
variable {S : Type*} {D : Flow S Pair} (P : Labels D)
include P
/-- Pairs-only variant: the output finset contains distinct natural numbers. Decode one by taking
its `primeFactorsList` (see `Labels.recover`), grouping consecutive pairs, then `firstStart`. -/
theorem f167_products (s : ℕ) (A : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ L : ℝ in atTop,
    ∀ (x : S), D.Y x ≤ A*log L → ∀ mark : S → List Pair → Prop,
    (∀ z, Flow.Ylo L ≤ D.Y z → D.Y z ≤ Flow.Yhi L → c*D.t z/D.Y z ≤ D.q (Flow.batchLen s) mark z) →
    D.phi x/(12*L) ≤ ∑ d ∈ (D.prefixes (Flow.batchLen s) mark (Flow.Ylo L) (Flow.Yhi L) L x).image product, 1/(d:ℝ) := by
  filter_upwards [Flow.f167_scales s A hc] with L hL x hx mark hq
  apply P.product_mass (by unfold Flow.batchLen; omega) hc hL.1 mark hq x (hx.trans hL.2)
end Pairs.Labels
end
end LowerFlow12
