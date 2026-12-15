import Submission.DivisorCut
import Submission.Weights

namespace Erdos1057
open Finset

private lemma primeFactor_count {P d : ℕ} (hd : 0 < d) (hd' : 1 + Real.log d ≤ (P : ℝ)) :
    (d.primeFactors.card : ℝ) ≤ 2 * P := by
  have hpow : 2 ^ d.primeFactors.card ≤ d := calc
    _ = ∏ _p ∈ d.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p := prod_le_prod' fun _ hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ d.primeFactors.card)
    (show (2 : ℝ) ^ d.primeFactors.card ≤ d by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [hd', hlog, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg d.primeFactors.card)]

/-- Every discarded rough integer is a large prime factor of `d` times a cofactor
at most `A`. Counting all such pairs can only increase their reciprocal sum. -/
private lemma rough_bad_reciprocals {P A d : ℕ} (hP : 10 ≤ P) (hd : 0 < d)
    (ha : 1 + Real.log A ≤ (P : ℝ)) (hd' : 1 + Real.log d ≤ (P : ℝ))
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ≤ A ∧ Rough (P^200) a ∧ ¬Nat.Coprime a d) :
    ∑ a ∈ S, (a : ℝ)⁻¹ ≤ (P : ℝ)^2 / (P : ℝ)^200 * P := by
  have hP0 : 0 < P := by omega
  let Q := d.primeFactors.filter fun p => P^200 < p
  have hcover : S ⊆ (Q ×ˢ Icc 1 A).image (fun z => z.1 * z.2) := by
    intro a haS
    obtain ⟨haA, hr, hbad⟩ := hS a haS
    obtain ⟨p, hp, hpa, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hpQ : p ∈ Q := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩, hr.2 p hp hpa⟩
    obtain ⟨b, rfl⟩ := hpa
    have hb : b ∈ Icc 1 A := mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left hr.pos, (Nat.le_mul_of_pos_left b hp.pos).trans haA⟩
    exact mem_image.mpr ⟨(p, b), mem_product.mpr ⟨hpQ, hb⟩, rfl⟩
  have hc : (Q.card : ℝ) ≤ (P : ℝ)^2 := calc
    _ ≤ (d.primeFactors.card : ℝ) := by exact_mod_cast (show Q.card ≤ _ from card_filter_le ..)
    _ ≤ 2 * P := primeFactor_count hd hd'
    _ ≤ (P : ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ P by omega)) (by positivity)
  have hQ : ∑ p ∈ Q, (p : ℝ)⁻¹ ≤ (P : ℝ)^2 / (P : ℝ)^200 := calc
    _ ≤ ∑ _p ∈ Q, ((P : ℝ)^200)⁻¹ := by
      refine sum_le_sum fun p hp => inv_anti₀ (by positivity) ?_
      exact_mod_cast (show P^200 < p from (mem_filter.mp hp).2).le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hh : ∑ b ∈ Icc 1 A, (b : ℝ)⁻¹ ≤ P := by
    refine le_trans ?_ ha
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log A
  refine (sum_le_sum_of_subset_of_nonneg hcover (by intros; positivity)).trans ?_
  refine (sum_image_le_of_nonneg (by intros; positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul hQ hh (by positivity) (by positivity))
  simp only [sum_product, Nat.cast_mul, mul_inv, sum_mul_sum, le_refl]

/-- Restricting a normalized rough weight to integers coprime to `d` loses little mass. -/
theorem rough_admissible {P A d : ℕ} (hP : 10 ≤ P) (hd : 0 < d)
    (ha : 1 + Real.log A ≤ (P : ℝ)) (hd' : 1 + Real.log d ≤ (P : ℝ))
    (f : ℕ → ℂ) (hf : ∀ a ∈ Ico 1 (A+1), f a ≠ 0 → Rough (P^200) a)
    (hm : ∑ a ∈ Ico 1 (A+1), f a / (a : ℂ) = 1)
    (h2 : (∑ a ∈ Ico 1 (A+1), ‖f a‖^2 / a) ≤ (P : ℝ)) :
    ‖admissibleMass A d f - 1‖ ≤ 1 / (P : ℝ)^80 := by
  classical
  have hP0 : 0 < P := by omega
  let S := (Ico 1 (A+1)).filter fun a => f a ≠ 0 ∧ ¬Nat.Coprime a d
  have he : 1 - admissibleMass A d f = ∑ a ∈ S, f a / (a : ℂ) := by
    unfold S
    rw [← hm, admissibleMass, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : Nat.Coprime a d
    · rw [if_pos h, sub_self, if_neg (fun h' => h'.2 h)]
    rw [if_neg h, sub_zero]
    by_cases h' : f a = 0 <;> simp [h, h']
  have hs := rough_bad_reciprocals hP hd ha hd' S (by
    intro a has
    obtain ⟨haI, hne, hbad⟩ := mem_filter.mp has
    exact ⟨Nat.le_of_lt_succ (mem_Ico.mp haI).2, hf a haI hne, hbad⟩)
  have h2s : (∑ a ∈ S, ‖f a‖^2 / a) ≤ (P : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)).trans h2
  rw [norm_sub_rev, he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div, Complex.norm_natCast]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ (∑ a ∈ S, ‖f a‖^2 / a) * ∑ a ∈ S, (a : ℝ)⁻¹ := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (by intros; positivity)
        (by intros; positivity) fun a _ => ?_
      exact le_of_eq (by simp only [div_eq_mul_inv]; ring)
    _ ≤ (P : ℝ) * ((P : ℝ)^2 / (P : ℝ)^200 * P) :=
      mul_le_mul h2s hs (by positivity) (by positivity)
    _ = (P : ℝ)^4 / (P : ℝ)^200 := by ring
    _ ≤ (1 / (P : ℝ)^80)^2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast hP0) (by decide)

theorem close_mass {P : ℕ} (hP : 10 ≤ P) {z w : ℂ}
    (hz : ‖z-1‖ ≤ 1/(P : ℝ)^80) (hw : ‖w-1‖ ≤ 1/(P : ℝ)^80) :
    ‖z*w-1‖ ≤ 1/(P : ℝ)^60 := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hP0 : (0 : ℝ) < P := zero_lt_one.trans_le hP1
  have hz' : ‖z‖ ≤ 2 := by
    have he : 1 / (P : ℝ)^80 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hP1)
    have h := norm_add_le (z-1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith only [h, hz, he]
  calc
    _ ≤ ‖z*w-z‖ + ‖z-1‖ := norm_sub_le_norm_sub_add_norm_sub _ z _
    _ ≤ 2 * (1 / (P : ℝ)^80) + 1 / (P : ℝ)^80 := by
      rw [← mul_sub_one, norm_mul]
      exact add_le_add (mul_le_mul hz' hw (norm_nonneg _) (by norm_num)) hz
    _ = 3 / (P : ℝ)^80 := by ring
    _ ≤ (P : ℝ) / (P : ℝ)^80 :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show 3 ≤ P by omega)) (by positivity)
    _ ≤ 1 / (P : ℝ)^60 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
      exact pow_le_pow_right₀ hP1 (by decide)

end Erdos1057
