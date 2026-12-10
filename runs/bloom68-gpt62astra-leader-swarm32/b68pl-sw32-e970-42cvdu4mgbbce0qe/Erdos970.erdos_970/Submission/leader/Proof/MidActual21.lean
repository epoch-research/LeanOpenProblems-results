import Submission.Proof.MidCoef21
import Submission.Proof.BinKernel1
import Submission.Proof.CapFrom19
import Submission.Proof.VolumeFrom10

/-! # Signed raw box receipt for the actual f320 error

The pointwise identification and the receipt are stated with `BinKernel1.err`, not a
replica. Its argument `M` is `Y * vol W` on the common-class core, while the surplus
threshold is `η * Y * vol w` at the smaller clock. These volumes are not identified.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


noncomputable section
open Finset Filter KernelCoeff1
namespace Erdos970.Box21

/-- No reweighting or change of sign is needed at the physical common-class row. -/
theorem err_on_sifted (A : ℤ) (Y W R : ℕ) (P : Finset ℕ) (x : Pair) :
    BinKernel1.err (sifted A Y W) P R (Y*vol W) x =
      weight P R x.1.primeFactors * weight P R x.2.primeFactors * delta A Y W (x.1.lcm x.2) := rfl

/-- The magnitude of a literal f320 error on an original pair. No roughness assumption. -/
theorem abs_err_eq_star {P : Finset ℕ} {R : ℕ} {x : Pair} (hP : ∀ p ∈ P, p.Prime)
    (hx : x ∈ moduli P R ×ˢ moduli P R) (Z : Finset ℤ) (M : ℝ) :
    |BinKernel1.err Z P R M x| =
      star (moduli P R) x.1 * star (moduli P R) x.2 * |BinKernel1.discrepancy Z M (x.1.lcm x.2)| := by
  rw [BinKernel1.err, abs_mul, abs_mul, abs_weight_eq_star hP (mem_product.mp hx).1,
    abs_weight_eq_star hP (mem_product.mp hx).2, Frontier1.lcmOf]

/-- The actual error sum on the selected bank implies a dense box on that very bank.
The coefficient, amplitude, and lower-volume inputs of the generic receipt are closed. -/
theorem mid_err_receipt (T s : ℕ) (hs : 0 < s) (η : ℝ) (hη : 0 < η) :
    ∃ α > (0 : ℝ), α ≤ 1 ∧ ∀ᶠ w : ℕ in atTop, ∀ (W Y R : ℕ) (A : ℤ) (P : Finset ℕ) (B : Finset Pair),
      w ≤ W → R^2 ≤ Y → 0 < R → 4*Real.log R ≤ W →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, W < p) → B ⊆ moduli P R ×ˢ moduli P R →
      (∀ x ∈ B, (w : ℝ)^(1/(s : ℝ)) ≤ (Y : ℝ)/(x.1.lcm x.2 : ℝ) ∧ (Y : ℝ)/(x.1.lcm x.2 : ℝ) ≤ (w : ℝ)^T) →
      η*(Y*vol w) ≤ ∑ x ∈ B, BinKernel1.err (sifted A Y W) P R (Y*vol W) x →
      ∃ t, Dense B R (depth w T) (avoids W.primesLE) α t :=
  mid_raw_receipt (K := 4096) (by norm_num) CapFrom19 VolumeFrom10 T s hs η hη

/-- On the original f357 base schedule, the small-prime threshold is exactly `b^(1000*N)`.
Its two log gates alone imply the positivity and the size gate required by the box receipt.
One density works for every (fixed) positive grid parameter `N`. -/
theorem mid_grid_receipt (T s : ℕ) (hs : 0 < s) (η : ℝ) (hη : 0 < η) :
    ∃ α > (0 : ℝ), α ≤ 1 ∧ ∀ N : ℕ, 0 < N → ∀ᶠ b : ℕ in atTop,
      let w := b^(500*N); let W := b^(1000*N)
      ∀ (Y R : ℕ) (A : ℤ) (P : Finset ℕ) (B : Finset Pair), R^2 ≤ Y →
        2*(b : ℝ)^2 ≤ Real.log R → Real.log R ≤ (b : ℝ)^(1000*N)/b →
        (∀ p ∈ P, p.Prime) → (∀ p ∈ P, W < p) → B ⊆ moduli P R ×ˢ moduli P R →
        (∀ x ∈ B, (w : ℝ)^(1/(s : ℝ)) ≤ (Y : ℝ)/(x.1.lcm x.2 : ℝ) ∧ (Y : ℝ)/(x.1.lcm x.2 : ℝ) ≤ (w : ℝ)^T) →
        η*(Y*vol w) ≤ ∑ x ∈ B, BinKernel1.err (sifted A Y W) P R (Y*vol W) x →
        ∃ t, Dense B R (depth w T) (avoids W.primesLE) α t := by
  obtain ⟨α, ha, ha1, hev⟩ := mid_err_receipt T s hs η hη
  refine ⟨α, ha, ha1, fun N hN ↦ ?_⟩
  have ht : Tendsto (fun b : ℕ ↦ b^(500*N)) atTop atTop := tendsto_pow_atTop (by omega)
  filter_upwards [ht.eventually hev, eventually_ge_atTop 4] with b hw hb
  dsimp only
  intro Y R A P B hYR hlo hhi hP hrough hB hn hraw
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have hR : 0 < R := by
    by_contra! h
    rw [show R = 0 by omega, Nat.cast_zero, Real.log_zero] at hlo
    exact (by positivity : 0 < 2*(b : ℝ)^2).not_ge hlo
  refine hw _ Y R A P B (Nat.pow_le_pow_right (by omega) (by omega)) hYR hR ?_ hP hrough hB hn hraw
  rw [Nat.cast_pow]
  exact (calc 4*Real.log R ≤ Real.log R*b := by nlinarith [mul_nonneg (Real.log_natCast_nonneg R) (sub_nonneg.mpr hb4)]
              _ ≤ _ := (le_div_iff₀ hb0).mp hhi)

end Erdos970.Box21
