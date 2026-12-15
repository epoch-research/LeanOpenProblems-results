import Submission.DPBasic

/-!
# Small frequencies of the centered divisor sum

For a nontrivial twist the sums over all integers and over multiples are both
bounded by `q`: coprimality ensures the twist on multiples is still nontrivial.
For the trivial twist the two counts agree up to rounding. Summation by parts
against `chi` therefore costs only `O(q(1 + |t|))` per divisor.
-/

noncomputable section
namespace ET.DP
open Finset Real

private lemma geom_le {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) (hzq : z^q = 1)
    (hz' : z ≠ 1) (k : ℕ) : ‖∑ i ∈ range k, z^i‖ ≤ q := by
  have he : ∑ i ∈ range k, z^i = ∑ i ∈ range (k % q), z^i := by
    rw [geom_sum_eq hz', geom_sum_eq hz', pow_eq_pow_mod k hzq]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simpa [norm_pow, hz] using (Nat.cast_le (α := ℝ)).mpr (Nat.mod_lt k hq).le

private lemma count_le (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ‖((n/d+1 : ℕ) : ℂ) - ((n+1 : ℕ) : ℂ) / d‖ ≤ 1 := by
  have h : n+1 ≤ (n/d+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n hd
  rw [← mul_div_cancel_right₀ ((n/d+1 : ℕ) : ℂ) (Nat.cast_ne_zero.mpr hd.ne'),
    ← sub_div, ← Nat.cast_mul, ← Nat.cast_sub h, norm_div, Complex.norm_natCast,
    Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr hd), Nat.cast_le, Nat.succ_mul]
  have := Nat.div_mul_le_self n d
  omega

private lemma partial_le {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hc : Nat.Coprime d q)
    {z : ℂ} (hz : ‖z‖ = 1) (hzq : z^q = 1) (n : ℕ) :
    ‖∑ i ∈ range (n+1), coeff d z i‖ ≤ 2 * (q : ℝ) := by
  have h (m : ℕ) : m ∈ range (n/d+1) ↔ d*m ∈ range (n+1) := by
    rw [mem_range, mem_range, Nat.lt_succ_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, mul_comm]
  have he := sum_coeff hd h z (fun _ ↦ 1)
  simp only [one_mul, mul_one, pow_mul] at he
  rw [he]
  by_cases hz' : z = 1
  · subst z
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact (count_le n hd).trans (by linarith [(Nat.one_le_cast.mpr hq : (1:ℝ) ≤ q)])
  have hzd : z^d ≠ 1 := fun he ↦ hz' <| orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_of_pow_eq_one hzq)
  have hzdq : (z^d)^q = 1 := by rw [pow_right_comm, hzq, one_pow]
  rw [two_mul]
  refine norm_sub_le_of_le (geom_le hq (by rw [norm_pow, hz, one_pow]) hzdq hzd _) ?_
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.mpr hd)).trans (geom_le hq hz hzq hz' _)

private lemma chi_step {N : ℝ} (hN : 0 < N) {i : ℕ} (hi : N ≤ (i : ℝ)) (t : ℤ) :
    ‖chi t (i+1) - chi t i‖ ≤ |(t : ℝ)| / N := by
  have hi₀ := hN.trans_le hi
  have h₁ : 1 ≤ ((i:ℝ)+1) / i := (one_le_div hi₀).mpr (le_add_of_nonneg_right zero_le_one)
  let x := (t:ℝ) * log (((i:ℝ)+1) / i)
  have he : chi t (i+1) - chi t i = (wave x - 1) * chi t i := by
    dsimp only [chi, x]
    rw [sub_mul, one_mul, ← wave_add, Nat.cast_add_one,
      log_div (by positivity) hi₀.ne', mul_sub, sub_add_cancel]
  rw [he, norm_mul, norm_chi, mul_one, wave, mul_comm]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  dsimp only [x]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (log_nonneg h₁)]
  calc
    _ ≤ |(t:ℝ)| * (((i:ℝ)+1) / i - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (abs_nonneg _)
    _ = |(t:ℝ)| / i := by rw [add_div, div_self hi₀.ne', add_sub_cancel_left, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hN hi

private lemma by_parts {N : ℝ} (hN : 1 ≤ N) (t : ℤ) (g : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ n, ‖∑ i ∈ range (n+1), g i‖ ≤ B) :
    ‖∑ i ∈ dyad N, chi t i * g i‖ ≤ B + B + 2 * |(t:ℝ)| * B := by
  have hN₀ : 0 < N := by linarith
  have hlt : ⌊N⌋₊ < ⌊2*N⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add_one]
    linarith [Nat.floor_le hN₀.le]
  have hboundary (k n : ℕ) : ‖chi t k * (∑ i ∈ range (n+1), g i)‖ ≤ B := by
    rw [norm_mul, norm_chi, one_mul]
    exact hg n
  have hv (i : ℕ) (hi : i ∈ Ioc ⌊N⌋₊ (⌊2*N⌋₊-1)) :
      ‖(chi t (i+1) - chi t i) * (∑ j ∈ range (i+1), g j)‖ ≤ |(t:ℝ)| / N * B := by
    have hi' := (Nat.floor_lt hN₀.le).mp (mem_Ioc.mp hi).1
    rw [norm_mul]
    exact mul_le_mul (chi_step hN₀ hi'.le t) (hg i) (norm_nonneg _) (by positivity)
  have hcard : ((Ioc ⌊N⌋₊ (⌊2*N⌋₊-1)).card : ℝ) ≤ 2*N := by
    rw [Nat.card_Ioc]
    refine (Nat.cast_le.mpr ?_).trans (Nat.floor_le (by positivity))
    omega
  have h := sum_Ioc_by_parts (chi t) g hlt
  simp only [smul_eq_mul] at h
  rw [dyad, box, h]
  refine norm_sub_le_of_le (norm_sub_le_of_le (hboundary _ _) (hboundary _ _)) ?_
  refine (norm_sum_le_of_le _ hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ 2*N * (|(t:ℝ)| / N * B) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

lemma small {b N : ℝ} (hb : 0 < b) (hN : 1 ≤ N) {q : ℕ} (hq : 0 < q)
    {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d ∧ (d : ℝ) ≤ N ^ (1-b) ∧ Nat.Coprime d q)
    {z : ℂ} (hz : ‖z‖ = 1) (hzq : z^q = 1) (t : ℤ) (ht : |(t:ℝ)| ≤ N ^ (b/4)) :
    (∑ d ∈ s, ‖part N z t d‖) ≤ 8 * (q : ℝ) * (N * N ^ (-(3*b/4))) := by
  have hN₀ : 0 < N := by linarith
  have hsub : s ⊆ Ioc 0 ⌊N ^ (1-b)⌋₊ := fun d hd ↦
    mem_Ioc.mpr ⟨(hs d hd).1, Nat.le_floor (hs d hd).2.1⟩
  have hcard : (s.card : ℝ) ≤ N ^ (1-b) := by
    have h := card_le_card hsub
    rw [Nat.card_Ioc, tsub_zero] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hX : 1 ≤ N ^ (b/4) := one_le_rpow hN (by positivity)
  have hterm (d : ℕ) (hd : d ∈ s) : ‖part N z t d‖ ≤ 8 * (q : ℝ) * N ^ (b/4) := by
    obtain ⟨hd, -, hc⟩ := hs d hd
    refine (by_parts hN t (coeff d z) (by positivity : 0 ≤ 2 * (q : ℝ))
      (partial_le hq hd hc hz hzq)).trans ?_
    have hq₀ : (0:ℝ) ≤ q := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hX hq₀, mul_le_mul_of_nonneg_right ht hq₀]
  calc
    _ ≤ ∑ _d ∈ s, 8 * (q : ℝ) * N ^ (b/4) := sum_le_sum hterm
    _ = (s.card:ℝ) * (8 * q * N ^ (b/4)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (1-b) * (8 * q * N ^ (b/4)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 8 * q * (N ^ (1-b) * N ^ (b/4)) := by ring
    _ = _ := by
      rw [← rpow_add hN₀, show 1-b + b/4 = 1 + -(3*b/4) by ring, rpow_add hN₀, rpow_one]

end ET.DP
