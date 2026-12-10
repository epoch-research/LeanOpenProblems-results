import Submission.R970.RankAgreement4
import Submission.R970.DigitalCRT4

namespace RankAgreement4CRTClient
open Erdos970.Grid4 Erdos970.DigitalCRT4 Finset
open scoped BigOperators Classical

variable {s n : ℕ} (R : Finset ℕ) [∀ r : R, Fact (r : ℕ).Prime]
    (p : Fin s → Fin n → ℕ) (hp : ∀ a j, (p a j).Prime)
    (hdis : ∀ i : Fin s → Fin n, Function.Injective fun a ↦ p a (i a))
    (hlt : ∀ a j (r : R), p a j < r) (c : ∀ a j, ZMod (p a j)) (k : ℤ)

/-- Physical CRT kernels on all combinations of draws. The row truth is not an argument. -/
noncomputable def sampledPrimeKernel (r : R) (u : ZMod (r : ℕ)) (i : Fin s → Fin n) : ℂ :=
  primeKernel (fun a ↦ p a (i a)) (fun a ↦ hp a (i a)) (hdis i)
    (fun a ↦ hlt a (i a) r) (fun a ↦ c a (i a)) k u

/-- On a probed grid, predict actual switched digits from the encoded vertex primes and their
labels. Only small nonzero-frequency character means are supplied; there is no pair-Gram
premise about the CRT kernel, and no large-row or rank premise. -/
theorem true_crt_grid [Nonempty R] [NeZero n] {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hk : ∀ r : R, (k : ZMod (r : ℕ)) ≠ 0)
    (hmix : ∀ (r : R) (d : ZMod (r : ℕ)), d ≠ 0 →
      ‖𝔼 i : Fin s → Fin n, ZMod.stdAddChar (d / ∏ a, (p a (i a) : ZMod (r : ℕ)))‖ ≤ δ^2 / 10000)
    (v P rv tP : ℕ) (phase : (r : R) → ZMod (r : ℕ))
    (hsig : δ / 4 ≤ ‖𝔼 i : Fin s → Fin n, 𝔼 r : R,
      sampledPrimeKernel R p hp hdis hlt c k r (switchedDigit v P rv tP (phase r)) i‖) :
    ∃ j : Fin ⌊1 / ((δ / 8)^2 - δ^2 / 10000)⌋₊,
      (δ^3 / 1000) * R.card ≤ ((univ.filter fun r : R ↦
        rankPrediction (sampledPrimeKernel R p hp hdis hlt c k) (δ / 8) j.val r =
          switchedDigit v P rv tP (phase r)).card : ℝ) := by
  let K := sampledPrimeKernel R p hp hdis hlt c k
  have hK (r u i) : ‖K r u i‖ ≤ 1 := by
    dsimp only [K, sampledPrimeKernel, primeKernel]
    exact (Axes.norm_kernel ..).le
  have hpair (r u w) (huw : u ≠ w) : ‖𝔼 i, K r u i * star (K r w i)‖ ≤ δ^2 / 10000 := by
    simp_rw [K, sampledPrimeKernel, primeKernel_mul_star]
    exact hmix r _ (mul_ne_zero (hk r) (sub_ne_zero.mpr huw))
  obtain ⟨j, hj⟩ := exists_agreeing_rank K (fun r ↦ switchedDigit v P rv tP (phase r))
    hδ hδ₁ hK hpair hsig
  refine ⟨j, ?_⟩
  rw [← Fintype.card_coe]
  convert hj using 3
  ext r
  simp only [mem_filter, mem_univ, true_and, K]

end RankAgreement4CRTClient
