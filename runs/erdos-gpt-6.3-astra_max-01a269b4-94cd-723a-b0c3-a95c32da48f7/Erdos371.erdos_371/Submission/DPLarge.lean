import Submission.DPBasic
import Submission.VanDerCorput

/-!
# Large frequencies of the centered divisor sum

Apply the logarithmic phase estimate uniformly to all scales between `N^b` and
`N`. For each divisor both the multiples and the main term then cost `N/d`
times the same power saving. Summation loses only a harmonic factor.
-/

noncomputable section
namespace ET.DP
open Finset Real Filter

private lemma uniform (b : ℝ) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℝ in atTop,
      ∀ t : ℤ, N ^ (b/4) ≤ |(t : ℝ)| → |(t : ℝ)| ≤ N →
      ∀ M : ℝ, N ^ b ≤ M → M ≤ N → ∀ z : ℂ, ‖z‖ = 1 →
        ‖∑ n ∈ dyad M, z^n * chi t n‖ ≤ M * N ^ (-a) := by
  obtain ⟨c, hc, h⟩ := logPhaseSaving (b/4) b⁻¹ (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  refine ⟨b*c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hb).eventually_ge_atTop R]
    with N hN hR'
  intro t ht ht' M h₁ h₂ z hz
  have hN₀ : 0 < N := by linarith
  have hM := (rpow_pos_of_pos hN₀ b).trans_le h₁
  have hlo := (rpow_le_rpow hM.le h₂ (by positivity : 0 ≤ b/4)).trans ht
  have hhi : |(t : ℝ)| ≤ M ^ b⁻¹ := by
    calc
      _ ≤ N := ht'
      _ = (N ^ b) ^ b⁻¹ := (rpow_rpow_inv hN₀.le hb.ne').symm
      _ ≤ _ := rpow_le_rpow (by positivity) h₁ (by positivity)
  refine (hR M (hR'.trans h₁) t hlo hhi z hz).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  rw [← mul_neg, rpow_mul hN₀.le]
  exact rpow_le_rpow_of_nonpos (by positivity) h₁ (neg_nonpos.mpr hc.le)

private lemma mass_le {N : ℝ} (hN : 1 ≤ N) {s : Finset ℕ}
    (hs : ∀ d ∈ s, 0 < d ∧ (d : ℝ) ≤ N) : mass s ≤ 1 + log N := by
  have hsub : s ⊆ Icc 1 ⌊N⌋₊ := fun d hd ↦
    mem_Icc.mpr ⟨(hs d hd).1, Nat.le_floor (hs d hd).2⟩
  refine le_trans ?_ (harmonic_floor_le_one_add_log N hN)
  simp only [mass, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

lemma large (b : ℝ) (hb : 0 < b) (hb' : b < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℝ in atTop,
      ∀ s : Finset ℕ, (∀ d ∈ s, 0 < d ∧ (d : ℝ) ≤ N ^ (1-b)) →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℤ, N ^ (b/4) ≤ |(t : ℝ)| → |(t : ℝ)| ≤ N →
        (∑ d ∈ s, ‖part N z t d‖) ≤ 2 * (1 + log N) * (N * N ^ (-a)) := by
  obtain ⟨a, ha, h⟩ := uniform b hb
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), h] with N hN h
  intro s hs z hz t ht ht'
  have hN₀ : 0 < N := by linarith
  have hbN : N ^ b ≤ N := (rpow_le_rpow_of_exponent_le hN hb'.le).trans_eq (rpow_one N)
  have hD : N ^ (1-b) ≤ N :=
    (rpow_le_rpow_of_exponent_le hN (sub_le_self 1 hb.le)).trans_eq (rpow_one N)
  have hm : mass s ≤ 1 + log N := mass_le hN fun d hd ↦ ⟨(hs d hd).1, (hs d hd).2.trans hD⟩
  have hn := h t ht ht' N hbN le_rfl z hz
  have hterm (d : ℕ) (hd : d ∈ s) :
      ‖part N z t d‖ ≤ 1 / (d : ℝ) * (2 * (N * N ^ (-a))) := by
    obtain ⟨hd, hdN⟩ := hs d hd
    have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
    have hlo : N ^ b ≤ N / d := by
      rw [le_div_iff₀ hd']
      calc
        _ ≤ N ^ b * N ^ (1-b) := mul_le_mul_of_nonneg_left hdN (by positivity)
        _ = N := by rw [← rpow_add hN₀, add_sub_cancel, rpow_one]
    have hhi := div_le_self hN₀.le (Nat.one_le_cast.mpr hd : (1:ℝ) ≤ d)
    have hm' := h t ht ht' (N / d) hlo hhi (z^d) (by rw [norm_pow, hz, one_pow])
    rw [part_eq hN₀.le hd]
    calc
      _ ≤ (N / d) * N ^ (-a) + (N * N ^ (-a)) / d := by
        refine norm_sub_le_of_le ?_ ?_
        · rw [norm_mul, norm_chi, one_mul]; exact hm'
        · rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right hn hd'.le
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ s, 1 / (d : ℝ) * (2 * (N * N ^ (-a))) := sum_le_sum hterm
    _ = mass s * (2 * (N * N ^ (-a))) := by rw [← sum_mul, mass]
    _ ≤ (1 + log N) * (2 * (N * N ^ (-a))) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

end ET.DP
