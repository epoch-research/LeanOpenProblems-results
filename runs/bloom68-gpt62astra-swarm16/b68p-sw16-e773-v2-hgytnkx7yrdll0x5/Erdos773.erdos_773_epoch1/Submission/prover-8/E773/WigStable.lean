import Submission.E773.WigCore

/-! Stability of finite Wigner peaks under changes of frequency, quadratic twists,
and parity restriction. All sums use the punctured signed `rootBox`. -/

noncomputable section
namespace E773.Wig
open Finset

/-- Multiply by a quadratic phase, without changing the support or modulus. -/
def twist (v : Wave) (a : ℝ) : Wave := fun z => v z * e (a * (z : ℝ)^2)

@[simp] theorem norm_twist (v : Wave) (a : ℝ) (z : ℤ) : ‖twist v a z‖ = ‖v z‖ := by
  simp only [twist, norm_mul, phase_norm, mul_one]

theorem supported_twist {Y : ℕ} {v : Wave} (hv : Supported Y v) (a : ℝ) :
    Supported Y (twist v a) := by
  intro z hz
  simp [twist, hv z hz]

theorem supported_twist_iff (Y : ℕ) (v : Wave) (a : ℝ) :
    Supported Y (twist v a) ↔ Supported Y v := by
  refine ⟨?_, fun hv => supported_twist hv a⟩
  intro hv z hz
  apply norm_eq_zero.mp
  rw [← norm_twist v a z, hv z hz, norm_zero]

@[simp] theorem massSq_twist (Y : ℕ) (v : Wave) (a : ℝ) :
    massSq Y (twist v a) = massSq Y v := by simp only [massSq, norm_twist]

/-- Exact dechirping identity before taking the norm. The surviving phase is independent of `z`. -/
theorem W_twist (Y : ℕ) (v : Wave) (a b : ℝ) (h : ℤ) :
    W Y (twist v a) h b = e (a * (h : ℝ)^2) * W Y v h (2*a*(h : ℝ) + b) := by
  unfold W mean
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  simp only [twist, star_mul, ← phase_neg, Int.cast_add]
  have hp : e (a * ((z : ℝ) + h)^2) * e (-(a * (z : ℝ)^2)) * e (b * (z : ℝ)) =
      e (a * (h : ℝ)^2) * e ((2*a*(h : ℝ) + b) * (z : ℝ)) := by
    rw [← phase_add, ← phase_add, ← phase_add]
    congr 1
    ring
  linear_combination (norm := ring) (v (z+h) * star (v z)) * hp

theorem norm_dechirp (Y : ℕ) (v : Wave) (a b : ℝ) (h : ℤ) :
    ‖W Y (twist v a) h b‖ = ‖W Y v h (2*a*(h : ℝ) + b)‖ := by
  rw [W_twist, norm_mul, phase_norm, one_mul]

theorem corr_twist_add (Y : ℕ) (v : Wave) (a c b : ℝ) :
    corr Y (twist v a) c b = corr Y v (a+c) b := by
  unfold corr mean
  congr 1
  refine sum_congr rfl fun z _ => ?_
  simp only [twist, chirp, mul_assoc, ← phase_add]
  congr 2
  ring

@[simp] theorem corr_twist (Y : ℕ) (v : Wave) (a b : ℝ) :
    corr Y (twist v a) 0 b = corr Y v a b := by rw [corr_twist_add, add_zero]

theorem flat_twist {Y : ℕ} {v : Wave} {η : ℝ} (hv : Flat Y v η) (a : ℝ) :
    Flat Y (twist v a) η := by
  intro c b
  rw [corr_twist_add]
  exact hv _ _

private lemma stable_phase_int (j : ℤ) : e (j : ℝ) = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

/-- Periodicity is exact for the complex Wigner sum, not just for its norm. -/
theorem W_add_int (Y : ℕ) (v : Wave) (h : ℤ) (b : ℝ) (j : ℤ) :
    W Y v h (b + (j : ℝ)) = W Y v h b := by
  unfold W mean
  congr 1
  refine sum_congr rfl fun z _ => ?_
  dsimp only
  rw [add_mul, phase_add, ← Int.cast_mul, stable_phase_int, mul_one]

theorem W_eq_of_sub_eq_int (Y : ℕ) (v : Wave) (h : ℤ) (t b : ℝ) (j : ℤ)
    (hj : t - b = (j : ℝ)) : W Y v h t = W Y v h b := by
  rw [show t = b + (j : ℝ) by linarith, W_add_int]

private lemma stable_phase_sub (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x-y| := by
  have hf : e x - e y = (e (x-y) - 1) * e y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [hf, norm_mul, phase_norm, mul_one]
  calc
    _ ≤ ‖2 * Real.pi * (x-y)‖ := by
      simpa only [e, mul_comm Complex.I] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x-y)))
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- Translating the summation box can only discard squared mass: outside the original box
`v` vanishes. This works also for negative `h` and when the origin enters the translate. -/
private lemma stable_shift_sum {Y : ℕ} {v : Wave} (hv : Supported Y v) (h : ℤ) :
    (∑ z ∈ rootBox Y, ‖v (z+h)‖^2) ≤ ∑ z ∈ rootBox Y, ‖v z‖^2 := by
  classical
  let T := (rootBox Y).image (· + h)
  calc
    _ = ∑ x ∈ T, ‖v x‖^2 := (sum_image (fun _ _ _ _ he => add_right_cancel he)).symm
    _ = ∑ x ∈ T ∩ rootBox Y, ‖v x‖^2 := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hout
      have hx' : x ∉ rootBox Y := fun hr => hout (mem_inter.mpr ⟨hx, hr⟩)
      simp [hv x hx']
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)

private lemma stable_product_sum {Y : ℕ} {v : Wave} (hv : Supported Y v) (h : ℤ) :
    (∑ z ∈ rootBox Y, ‖v (z+h)‖ * ‖v z‖) ≤ ∑ z ∈ rootBox Y, ‖v z‖^2 := by
  have hsum : (∑ z ∈ rootBox Y, 2 * (‖v (z+h)‖ * ‖v z‖)) ≤
      ∑ z ∈ rootBox Y, (‖v (z+h)‖^2 + ‖v z‖^2) := by
    apply sum_le_sum
    intro z _
    nlinarith [sq_nonneg (‖v (z+h)‖ - ‖v z‖)]
  rw [← Finset.mul_sum, sum_add_distrib] at hsum
  linarith [stable_shift_sum hv h]

/-- The frequency Lipschitz constant uses only the normalized squared mass, not a
pointwise bound on `v`. No positivity of the normalization is needed here. -/
theorem norm_W_sub_le {Y : ℕ} {v : Wave} (hv : Supported Y v) (h : ℤ) (t b : ℝ) :
    ‖W Y v h t - W Y v h b‖ ≤ 2 * Real.pi * rootN Y * massSq Y v * |t-b| := by
  let K := 2 * Real.pi * (rootN Y : ℝ) * |t-b|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hphase (z : ℤ) (hz : z ∈ rootBox Y) : ‖e (t*(z : ℝ)) - e (b*(z : ℝ))‖ ≤ K := by
    have hbound : |z| ≤ (rootN Y : ℤ) := abs_le.mpr (mem_Icc.mp (mem_of_mem_erase hz))
    have hR : |(z : ℝ)| ≤ (rootN Y : ℝ) := by exact_mod_cast hbound
    calc
      _ ≤ 2 * Real.pi * |t*(z : ℝ) - b*(z : ℝ)| := stable_phase_sub _ _
      _ = 2 * Real.pi * |(z : ℝ)| * |t-b| := by rw [← sub_mul, abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) (abs_nonneg _)
  let A (z : ℤ) := v (z+h) * star (v z)
  have hdiff : W Y v h t - W Y v h b =
      (∑ z ∈ rootBox Y, A z * (e (t*(z : ℝ)) - e (b*(z : ℝ)))) / (rootN Y : ℂ) := by
    simp only [W, mean, A, ← sub_div, ← sum_sub_distrib, mul_sub]
  rw [hdiff, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (∑ z ∈ rootBox Y, ‖v (z+h)‖ * ‖v z‖ * K) / (rootN Y : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
      dsimp only [A]
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hphase z hz) (by positivity)
    _ ≤ (∑ z ∈ rootBox Y, ‖v z‖^2) * K / (rootN Y : ℝ) := by
      rw [← Finset.sum_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (stable_product_sum hv h) hK)
        (Nat.cast_nonneg _)
    _ = _ := by dsimp [K, massSq]; ring

/-- A peak close modulo one to an affine frequency survives at the common frequency `b`
after the half-slope quadratic twist. `L` is real so no rounding of the height is needed. -/
theorem affine_height (Y : ℕ) (v : Wave) (L a b ξ : ℝ) (h : ℤ) (hv : Supported Y v)
    (hL : 0 < L) (hN : 0 < rootN Y) (hm : massSq Y v ≤ 1) (hs : 1/L ≤ ‖W Y v h ξ‖)
    (hnear : ∃ j : ℤ, |ξ - (a*(h : ℝ)+b) - j| ≤ 1/(16*L*rootN Y)) :
    1/(2*L) ≤ ‖W Y (twist v (a/2)) h b‖ := by
  let s := a*(h : ℝ) + b
  obtain ⟨j, hj⟩ := hnear
  change |ξ - s - (j : ℝ)| ≤ _ at hj
  have hdist := norm_W_sub_le hv h ξ (s + (j : ℝ))
  rw [W_add_int, sub_add_eq_sub_sub] at hdist
  have hcoef : 2 * Real.pi * (rootN Y : ℝ) * massSq Y v ≤ 8 * (rootN Y : ℝ) := calc
    _ ≤ 2 * Real.pi * (rootN Y : ℝ) * 1 := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (Nat.cast_nonneg _)
  have hclose := mul_le_mul hcoef hj (abs_nonneg _) (by positivity : 0 ≤ 8 * (rootN Y : ℝ))
  have hNR : (rootN Y : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcancel : 8 * (rootN Y : ℝ) * (1 / (16*L*rootN Y)) = 1/(2*L) := by
    field_simp [hNR, hL.ne']
    norm_num
  rw [hcancel] at hclose
  rw [norm_dechirp, show 2*(a/2)*(h : ℝ)+b = s by dsimp [s]; ring]
  have hhalf : 1/(2*L) + 1/(2*L) = 1/L := by field_simp [hL.ne']; ring
  linarith [(norm_sub_norm_le (W Y v h ξ) (W Y v h s)).trans (hdist.trans hclose)]

/-- Keep exactly the sites with residue `k` modulo two. With this convention the
noncanonical labels (`k ≠ 0,1`) give the zero wave. -/
def parPart (v : Wave) (k : ℤ) : Wave := fun z => if z % 2 = k then v z else 0

theorem supported_parPart {Y : ℕ} {v : Wave} (hv : Supported Y v) (k : ℤ) :
    Supported Y (parPart v k) := by
  intro z hz
  simp [parPart, hv z hz]

theorem parPart_add (v : Wave) : parPart v 0 + parPart v 1 = v := by
  funext z
  rcases Int.emod_two_eq_zero_or_one z with hz | hz <;> simp [parPart, hz]

theorem massSq_parPart (Y : ℕ) (v : Wave) (k : ℤ) : massSq Y (parPart v k) =
    (∑ z ∈ (rootBox Y).filter (fun z => z % 2 = k), ‖v z‖^2) / (rootN Y : ℝ) := by
  unfold massSq
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z % 2 = k <;> simp [parPart, hz]

theorem massSq_parPart_le (Y : ℕ) (v : Wave) (k : ℤ) :
    massSq Y (parPart v k) ≤ massSq Y v := by
  rw [massSq_parPart, massSq]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem massSq_parPart_add (Y : ℕ) (v : Wave) :
    massSq Y (parPart v 0) + massSq Y (parPart v 1) = massSq Y v := by
  unfold massSq
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rcases Int.emod_two_eq_zero_or_one z with hz | hz <;> simp [parPart, hz]

/-- A signed integer half-frequency phase, including at negative sites. -/
private lemma stable_e_half (z : ℤ) : e ((z : ℝ)/2) = (z.negOnePow : ℂ) := by
  rw [Int.cast_negOnePow, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  unfold e
  congr 1
  push_cast
  ring

private lemma stable_half_sign (z : ℤ) :
    e ((z : ℝ)/2) = if z % 2 = 0 then 1 else -1 := by
  rw [stable_e_half]
  split_ifs with hz
  · rw [Int.negOnePow_even _ (Int.even_iff.mpr hz)]
    norm_num
  · rw [Int.negOnePow_odd _ (Int.odd_iff.mpr (by omega))]
    norm_num

private lemma stable_par_multiplier (k z : ℤ) (hk : k = 0 ∨ k = 1) :
    1 + e ((k : ℝ)/2) * e ((z : ℝ)/2) = (if z % 2 = k then 2 else (0 : ℂ)) := by
  rw [stable_half_sign, stable_half_sign]
  rcases hk with rfl | rfl <;> rcases Int.emod_two_eq_zero_or_one z with hz | hz <;> norm_num [hz]

/-- The parity projection is the average of two frequency translates, with a unit sign. -/
theorem corr_parPart (Y : ℕ) (v : Wave) (k : ℤ) (α β : ℝ) (hk : k = 0 ∨ k = 1) :
    corr Y (parPart v k) α β =
      (corr Y v α β + e ((k : ℝ)/2) * corr Y v α (β+1/2)) / 2 := by
  have hc (z : ℤ) : chirp α (β+1/2) z = chirp α β z * e ((z : ℝ)/2) := by
    unfold chirp
    rw [← phase_add]
    congr 1
    ring
  have hterm (z : ℤ) : parPart v k z * chirp α β z * 2 =
      v z * chirp α β z + e ((k : ℝ)/2) * (v z * chirp α (β+1/2) z) := by
    rw [hc, parPart]
    have hp := stable_par_multiplier k z hk
    split_ifs at hp ⊢ with hz <;> linear_combination (norm := ring) -(v z * chirp α β z) * hp
  unfold corr mean
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), div_mul_eq_mul_div, ← mul_div_assoc,
    ← add_div, Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun z _ => hterm z

/-- Restricting to a parity class preserves the flatness parameter without any loss. -/
theorem flat_parPart {Y : ℕ} {v : Wave} {η : ℝ} (hv : Flat Y v η) (k : ℤ) :
    Flat Y (parPart v k) η := by
  intro α β
  by_cases hk : k = 0 ∨ k = 1
  · rw [corr_parPart Y v k α β hk, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ ‖corr Y v α β‖ + ‖e ((k : ℝ)/2) * corr Y v α (β+1/2)‖ := norm_add_le _ _
      _ = ‖corr Y v α β‖ + ‖corr Y v α (β+1/2)‖ := by rw [norm_mul, phase_norm, one_mul]
      _ ≤ η + η := add_le_add (hv _ _) (hv _ _)
      _ = _ := by ring
  · have hz (z : ℤ) : z % 2 ≠ k := by
      intro he
      exact hk (he ▸ Int.emod_two_eq_zero_or_one z)
    have hη : 0 ≤ η := (norm_nonneg _).trans (hv 0 0)
    simpa [corr, mean, parPart, hz] using hη

end E773.Wig
