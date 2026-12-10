import Submission.Proof.Root25
import Submission.Proof.Near3.Adapter
import Submission.Proof.Third10Adapter25
import Submission.Proof.JoinBT25

/-! Unconditional sharp baseline and necessary critical-tail excess. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Root25
open Filter Real Actual25

theorem uniform_sharp_base : Base := sharp_three (Real.exp_pos _) normalization_exp_neg_gamma bt_verified LSGlob.actual_profiles

theorem cover_excess (β:ℝ) (hβ:4 < β*(log 2+1/2)) :
    ∃ η > (0:ℝ), ∀ᶠ H:ℕ in atTop, ∀P:Finset ℕ, (∀p∈P,p.Prime) → P.card^2 ≤ H →
      ∀a:ℤ, cover P a H → η*(H:ℝ)*log (log H)/(log H)^2 ≤ surplus β P a H :=
  necessary uniform_sharp_base bt_verified β hβ

theorem of_small_excess (β:ℝ) (hβ:4 < β*(log 2+1/2))
    (he:∀ ε > (0:ℝ), ∀ᶠ H:ℕ in atTop, ∀P:Finset ℕ, (∀p∈P,p.Prime) → P.card^2 ≤ H →
      ∀a:ℤ, cover P a H → surplus β P a H ≤ ε*(H:ℝ)*log (log H)/(log H)^2) :
    ∃ C > (0:ℝ), ∀k:ℕ, 0 < k → (Erdos970.packedJacobsthalFunction k:ℝ) ≤ C*(k:ℝ)^2 :=
  quadratic_of_small_excess uniform_sharp_base bt_verified β hβ he

#print axioms uniform_sharp_base
#print axioms cover_excess
#print axioms of_small_excess
end Root25
