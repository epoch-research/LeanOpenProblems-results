import Submission.Proof.TinyLoss19
import Submission.Proof.BinKernel1
import Submission.Proof.GammaMertens10

/-! # Tiny-cofactor bound for the bin kernel

The discrepancy and Euler products in `TinyLoss19.base_loss` are definitionally
those of `BinKernel1.err` and `Third10.fullV`; no change of normalization is needed.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.TinyLink10
open Filter Finset Frontier1 KernelCoeff1

/-- Tiny-cofactor error for the actual sifted integer interval, including two endpoint slots. -/
theorem base_loss (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ N : ℕ, 0 < N → ∀ᶠ b : ℕ in atTop,
      let w := b ^ (500 * N)
      let W := b ^ (1000 * N)
      ∀ R H : ℕ, 2 * (b : ℝ)^2 ≤ Real.log R → Real.log R ≤ (W : ℝ) / b → R^2 ≤ H →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, W < p) → ∀ a : ℤ,
      ∀ S : Finset (ℕ × ℕ), S ⊆ moduli P R ×ˢ moduli P R →
      (∀ v ∈ S, (H : ℝ) / (lcmOf v : ℝ) ≤ (w : ℝ)^c + 2) →
      let Z := (Ico a (a + H)).filter (fun x => ∀ p ∈ W.primesLE, ¬ (p : ℤ) ∣ x)
      ∑ v ∈ S, |BinKernel1.err Z P R (H * Third10.fullV W) v| ≤ ε * H * Third10.fullV w :=
  TinyLoss19.base_loss hε

end Erdos970.TinyLink10
