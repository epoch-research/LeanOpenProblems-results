import Submission.Proof.FarGrid7
import Submission.Proof.TinyLink10

/-! The far-grid bound for the actual bin kernel on the sifted integer interval. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.FarLink10
open Filter Finset KernelCoeff1

/-- Pay the far estimate's logarithm with one finite Euler product. -/
private theorem volume_price {w : ℕ} (hw : 1 ≤ w) :
    Real.log w * (Deep7.SV w)^2 ≤ Third10.fullV w := by
  have h := TinyLoss19.volume_anti (show w ≤ w^2 by nlinarith)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ w by exact_mod_cast hw)
  change Real.log w * (TinyRows19.volume (w^2))^2 ≤ TinyRows19.volume w
  calc _ = (TinyRows19.volume (w^2) * Real.log w) * TinyRows19.volume (w^2) := by ring
       _ ≤ TinyRows19.volume (w^2) := mul_le_of_le_one_left (TinyRows19.volume_pos _).le
         ((mul_le_mul_of_nonneg_right h hlog).trans (TinyRows19.volume_mul_log_le_one w))
       _ ≤ _ := h

/-- One cutoff, chosen before the mesh size, prices every subfamily above that level. -/
theorem base_loss (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ N : ℕ, 0 < N → ∀ᶠ b : ℕ in atTop,
      let w := b ^ (500 * N)
      let W := b ^ (1000 * N)
      ∀ R H : ℕ, 2 * (b : ℝ)^2 ≤ Real.log R → Real.log R ≤ (W : ℝ) / b → R^2 ≤ H →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, W < p) → ∀ a : ℤ,
      ∀ S : Finset (ℕ × ℕ), S ⊆ moduli P R ×ˢ moduli P R →
      (∀ v ∈ S, N * K₀ < MaskedBins1.level b R v) →
      let Z := (Ico a (a + H)).filter (fun x ↦ ∀ p ∈ W.primesLE, ¬ (p : ℤ) ∣ x)
      ∑ v ∈ S, |BinKernel1.err Z P R (H * Third10.fullV W) v| ≤ ε * H * Third10.fullV w := by
  obtain ⟨K₀, hK⟩ := Deep7.far_tail_grid ε hε
  refine ⟨K₀, ?_⟩
  intro N hN
  filter_upwards [eventually_ge_atTop 2] with b hb
  intro w W R H hlo hhi hRH P hP hrough a S hS hlevel Z
  have hW : w^2 = W := by
    change (b ^ (500 * N))^2 = b ^ (1000 * N)
    rw [← pow_mul, show 500 * N * 2 = 1000 * N by omega]
  have hw : 2^128 ≤ w :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 128 ≤ 500 * N)).trans
      (Nat.pow_le_pow_left hb _)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb₁
  have hR : 1 ≤ R := Nat.cast_pos.mp <| (show 0 < 2 * (b : ℝ)^2 by positivity).trans_le
    (hlo.trans (Real.log_le_self (Nat.cast_nonneg R)))
  have ht := hK b hb N hN (w := w) rfl hw hR hRH
    (hhi.trans (by rw [hW]; exact div_le_self (Nat.cast_nonneg _) hb₁)) a P
    (fun p hp ↦ ⟨hP p hp, hW.le.trans_lt (hrough p hp)⟩) S hS hlevel
  have hZ : Deep7.rowSites w H a = Z := by
    simp only [Deep7.rowSites, Deep7.smallPr, Brun18.Deep.avoid, hW, Int.modEq_zero_iff_dvd, Z]
  have hV : Deep7.SV w = Third10.fullV W := congrArg Third10.fullV hW
  have hrow (m : ℕ) : Deep7.rowError w H a m = BinKernel1.discrepancy Z (H * Third10.fullV W) m := by
    unfold Deep7.rowError BinKernel1.discrepancy
    rw [hZ, hV]
  calc _ ≤ ε * H * Real.log w * (Deep7.SV w)^2 := by
         simpa only [hrow, BinKernel1.err, Frontier1.lcmOf] using ht
       _ = (ε * H) * (Real.log w * (Deep7.SV w)^2) := mul_assoc ..
       _ ≤ ε * H * Third10.fullV w := mul_le_mul_of_nonneg_left
         (volume_price ((by decide : 1 ≤ (2 : ℕ)^128).trans hw)) (mul_nonneg hε.le (Nat.cast_nonneg _))

end Erdos970.FarLink10
