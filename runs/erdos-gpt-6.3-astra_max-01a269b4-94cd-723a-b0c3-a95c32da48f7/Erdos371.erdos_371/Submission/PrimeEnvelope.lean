import Submission.PEFourier

/-!
# A nonnegative Fourier envelope for primes

We take the squarefree-divisor weight of `PEBase` at level `D = ⌊P^(1/14)⌋`.
The untwisted moment estimate from `PEMean` bounds its mass. Given an accuracy
parameter `T`, take `Q` to be the product of the primes at most `T²`. Away
from `z^Q = 1`, we remove all terms indexed by multiples of a suitable prime
`q > T²`. By `PEResonance` and `PEFourier` the remaining sum has a power
saving, while the discarded terms cost only a factor `O(1/T)` of the mass.
-/

noncomputable section
namespace ET
open Finset Filter
namespace PE

/-- A common estimate for the full family (`u = 1`) and for multiples of a
large prime (`u = T²`). -/
lemma scaled_mean_le {D P : ℕ} (hD : 0 < D) (hP : D^14 ≤ P) {s : Finset ℕ}
    (hs : s ⊆ sieve D) {u : ℝ} (hu : 0 ≤ u) (huD : u ≤ (D : ℝ)^2)
    (hn : u * normal s ≤ normal (sieve D)) :
    u * (∑ n ∈ Ioc 0 (2*P), (score s n)^2) ≤ 3 * P * normal (sieve D) := by
  have herr : u * (D : ℝ)^4 ≤ P * normal (sieve D) := by
    calc
      _ ≤ (D : ℝ)^2 * (D : ℝ)^4 := mul_le_mul_of_nonneg_right huD (by positivity)
      _ = (D : ℝ)^6 := by ring
      _ ≤ (P : ℝ) := by exact_mod_cast (Nat.pow_le_pow_right hD (by decide : 6 ≤ 14)).trans hP
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_normal hD)
  calc
    _ ≤ u * (↑(2*P) * normal s + (D : ℝ)^4) :=
      mul_le_mul_of_nonneg_left (sum_score_sq_le hs _) hu
    _ = 2 * P * (u * normal s) + u * (D : ℝ)^4 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_left_comm u]
    _ ≤ 2 * P * normal (sieve D) + P * normal (sieve D) :=
      add_le_add (mul_le_mul_of_nonneg_left hn (by positivity)) herr
    _ = _ := by ring

lemma mean_le {D P : ℕ} (hD : 0 < D) (hP : D^14 ≤ P) {s : Finset ℕ} (hs : s ⊆ sieve D) :
    ∑ n ∈ Ioc 0 (2*P), (score s n)^2 ≤ 3 * P * normal (sieve D) := by
  have h : (1 : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 D hD
  simpa only [one_mul] using scaled_mean_le hD hP hs zero_le_one h (by simpa using normal_mono hs)

/-- At cost `1/T`, the discarded terms and the nonresonant main sum are
simultaneously under control. -/
lemma scaled_quadSum_le {D P T : ℕ} (hT : 0 < T) (hTD : T ≤ D) (hP : D^14 ≤ P)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hfar : 2 * (primorial (T^2) : ℝ) < (D : ℝ)^2 * gap z (primorial (T^2))) :
    (T : ℝ) * ‖quadSum (sieve D) (2*P) z‖ ≤ 11 * P * normal (sieve D) := by
  have hD := hT.trans_le hTD
  obtain ⟨q, hq, hgap⟩ := nonresonant_subfamily hD hz hfar
  have hs₀ : withoutFactor (sieve D) q ⊆ sieve D := filter_subset _ _
  have hs₁ : withFactor (sieve D) q ⊆ sieve D := filter_subset _ _
  have hmain : (T : ℝ) * ‖quadSum (withoutFactor (sieve D) q) (2*P) z‖ ≤
      2 * P * normal (sieve D) := by
    calc
      _ ≤ (T : ℝ) * (2 * (D : ℝ)^12) :=
        mul_le_mul_of_nonneg_left (quadSum_nonresonant_le hs₀ _ hz hgap) (by positivity)
      _ ≤ (D : ℝ) * (2 * (D : ℝ)^12) := by gcongr
      _ = 2 * (D : ℝ)^13 := by ring
      _ ≤ 2 * (P : ℝ) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Nat.pow_le_pow_right hD (by decide : 13 ≤ 14)).trans hP) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_normal hD)
  have hnormal : (T : ℝ)^2 * normal (withFactor (sieve D) q) ≤ normal (sieve D) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq.le) (normal_nonneg _)).trans
      (normal_withFactor D (Nat.zero_lt_of_lt hq))
  have hrest := scaled_mean_le hD hP hs₁ (sq_nonneg (T : ℝ)) (by gcongr) hnormal
  have hdiff := (quadSum_sub_le (sieve D) q (2*P) hz (Nat.cast_nonneg T)).trans
    (add_le_add (add_le_add (mean_le hD hP Subset.rfl) (mean_le hD hP hs₀)) hrest)
  have htri := mul_le_mul_of_nonneg_left (norm_sub_norm_le (quadSum (sieve D) (2*P) z)
    (quadSum (withoutFactor (sieve D) q) (2*P) z)) (Nat.cast_nonneg T)
  linarith only [htri, hdiff, hmain]

lemma sum_weight_le {P : ℕ} (hP : 0 < P) :
    ∑ n ∈ Ioc 0 (2*P), weight P n ≤ 3 * scale * P := by
  have hn : 0 < normal (sieve (level P)) := one_pos.trans_le (one_le_normal (level_pos hP))
  simp only [weight, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mean_le (level_pos hP) (level_pow_le P) Subset.rfl)
    (div_nonneg scale_pos.le hn.le)).trans_eq ?_
  field_simp

lemma scaled_weight_le {P T : ℕ} (hT : 0 < T) (hTD : T ≤ level P)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hfar : 2 * (primorial (T^2) : ℝ) < (level P : ℝ)^2 * gap z (primorial (T^2))) :
    (T : ℝ) * ‖∑ n ∈ Ioc 0 (2*P), (weight P n : ℂ) * z^n‖ ≤ 11 * scale * P := by
  have hn : 0 < normal (sieve (level P)) := one_pos.trans_le (one_le_normal (hT.trans_le hTD))
  have heq : ∑ n ∈ Ioc 0 (2*P), (weight P n : ℂ) * z^n =
      ((scale / normal (sieve (level P)) : ℝ) : ℂ) * quadSum (sieve (level P)) (2*P) z := by
    simp only [weight, quadSum, twist, Complex.ofReal_mul, mul_sum, mul_assoc]
  rw [heq, norm_mul, Complex.norm_of_nonneg (div_nonneg scale_pos.le hn.le), mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (scaled_quadSum_le hT hTD (level_pow_le P) hz hfar)
    (div_nonneg scale_pos.le hn.le)).trans_eq ?_
  field_simp

end PE

/-- A nonnegative majorant of `log P` on the primes in `(P,2P]`, with mass
`O(P)` and an arbitrarily small Fourier bound off fixed roots of unity. -/
theorem prime_envelope : ∃ (C : ℝ) (W : ℕ → ℕ → ℝ), 0 < C ∧
    (∀ P n, 0 ≤ W P n) ∧
    (∀ᶠ P : ℕ in atTop, (∀ p ∈ Ioc P (2*P), Nat.Prime p → Real.log P ≤ W P p) ∧
      ∑ n ∈ Ioc 0 (2*P), W P n ≤ C*P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, Q ≠ 0 ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ P : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → δ ≤ ‖z^Q - 1‖ →
        ‖∑ n ∈ Ioc 0 (2*P), (W P n : ℂ) * z^n‖ ≤ ε*P) := by
  refine ⟨3 * PE.scale, PE.weight, mul_pos (by norm_num) PE.scale_pos, PE.weight_nonneg, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with P hP
    exact ⟨fun p hp hpr ↦ PE.log_le_weight hP (mem_Ioc.mp hp).1 hpr, PE.sum_weight_le hP⟩
  · intro ε hε
    obtain ⟨T, hTε⟩ := exists_nat_gt (11 * PE.scale / ε)
    have hT : 0 < T := Nat.cast_pos.mp
      ((div_pos (mul_pos (by norm_num) PE.scale_pos) hε).trans hTε)
    refine ⟨primorial (T^2), primorial_ne_zero _, ?_⟩
    intro δ hδ
    obtain ⟨U, hUδ⟩ := exists_nat_gt (2 * (primorial (T^2) : ℝ) / δ)
    filter_upwards [PE.tendsto_level.eventually (eventually_ge_atTop T),
      PE.tendsto_level.eventually (eventually_ge_atTop U)] with P hTD hUD
    intro z hz hgap
    have hfar : 2 * (primorial (T^2) : ℝ) < (PE.level P : ℝ)^2 * PE.gap z (primorial (T^2)) := by
      have hu : U ≤ (PE.level P)^2 := hUD.trans (Nat.le_self_pow (by decide) _)
      exact ((div_lt_iff₀ hδ).mp hUδ).trans_le
        (mul_le_mul (by exact_mod_cast hu) hgap hδ.le (by positivity))
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)).mp
    calc
      _ ≤ 11 * PE.scale * P := PE.scaled_weight_le hT hTD hz hfar
      _ ≤ ((T : ℝ) * ε) * P :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hTε).le (by positivity)
      _ = _ := mul_assoc _ _ _

end ET
