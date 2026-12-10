import Submission.Proof.Work6.Defs

/-! # Volume and subset-mass estimates for a weighted sieve block -/

namespace LocalBrun6
open Finset

lemma mass_nonneg (g : ℕ → ℝ) (J : Finset ℕ) (hg : ∀ p ∈ J, 0 ≤ g p) :
    0 ≤ mass g J := prod_nonneg hg

lemma volume_nonneg (g : ℕ → ℝ) (B : Finset ℕ) (hg' : ∀ p ∈ B, g p ≤ 3 / 4) :
    0 ≤ volume g B := by
  refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
  linarith [hg' p hp]

private lemma exp_neg_four_mul_le {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 3 / 4) :
    Real.exp (-(4 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 ≤ (1 - x) * (4 * x + 1) := by
      nlinarith [mul_nonneg hx (show 0 ≤ 3 - 4 * x by linarith)]
    _ ≤ (1 - x) * Real.exp (4 * x) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

lemma exp_neg_sixtyfour_le_volume (g : ℕ → ℝ) (B : Finset ℕ)
    (hg : ∀ p ∈ B, 0 ≤ g p) (hg' : ∀ p ∈ B, g p ≤ 3 / 4)
    (hB : (∑ p ∈ B, g p) ≤ 16) : Real.exp (-64) ≤ volume g B := calc
  Real.exp (-64) ≤ Real.exp (-(4 * ∑ p ∈ B, g p)) := Real.exp_le_exp.mpr (by linarith)
  _ = ∏ p ∈ B, Real.exp (-(4 * g p)) := by rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  _ ≤ volume g B :=
    prod_le_prod (fun p _ => (Real.exp_pos _).le) (fun p hp => exp_neg_four_mul_le (hg p hp) (hg' p hp))

private lemma sum_card_lt (B : Finset ℕ) (r : ℕ) (f : Finset ℕ → ℝ) :
    ∑ j ∈ range r, ∑ J ∈ B.powersetCard j, f J =
      ∑ J ∈ B.powerset with J.card < r, f J := by
  simpa only [powersetCard_eq_filter, mem_range] using
    sum_fiberwise_eq_sum_filter B.powerset (range r) card f

/-- Bound the subset-mass generating polynomial at a nonnegative argument. -/
private lemma weighted_mass_le (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0 ≤ g p)
    (hB : (∑ p ∈ B, g p) ≤ 16) (c : ℝ) (hc : 0 ≤ c) :
    ∑ J ∈ B.powerset, c ^ J.card * mass g J ≤ Real.exp (c * 16) := calc
  _ = ∏ p ∈ B, (1 + c * g p) := by
    simp only [prod_one_add, prod_mul_distrib, prod_const, mass]
  _ ≤ ∏ p ∈ B, Real.exp (c * g p) := by
    refine prod_le_prod (fun p hp => add_nonneg zero_le_one (mul_nonneg hc (hg p hp))) fun p _ => ?_
    simpa only [add_comm] using Real.add_one_le_exp (c * g p)
  _ = Real.exp (c * ∑ p ∈ B, g p) := by rw [mul_sum, Real.exp_sum]
  _ ≤ Real.exp (c * 16) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hc)

private lemma mass_nonneg_of_mem (g : ℕ → ℝ) (B : Finset ℕ) (hg : ∀ p ∈ B, 0 ≤ g p)
    {J : Finset ℕ} (hJ : J ∈ B.powerset) : 0 ≤ mass g J :=
  mass_nonneg g J fun p hp => hg p ((mem_powerset.mp hJ) hp)

lemma sum_powersetCard_mass_le_exp_sixteen (g : ℕ → ℝ) (B : Finset ℕ) (r : ℕ)
    (hg : ∀ p ∈ B, 0 ≤ g p) (hB : (∑ p ∈ B, g p) ≤ 16) :
    ∑ j ∈ range (r + 1), ∑ J ∈ B.powersetCard j, mass g J ≤ Real.exp 16 := calc
  _ = ∑ J ∈ B.powerset with J.card < r + 1, mass g J := sum_card_lt B (r + 1) (mass g)
  _ ≤ ∑ J ∈ B.powerset, mass g J :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hJ _ => mass_nonneg_of_mem g B hg hJ
  _ ≤ Real.exp 16 := by simpa only [one_pow, one_mul] using weighted_mass_le g B hg hB 1 zero_le_one

/-- On the tail `r ≤ J.card`, the generating polynomial at two gives a factor `2 ^ r`. -/
private lemma tail_mass_le (g : ℕ → ℝ) (B : Finset ℕ) (r : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ B.powerset) (hr : ∀ J ∈ F, r ≤ J.card)
    (hg : ∀ p ∈ B, 0 ≤ g p) (hB : (∑ p ∈ B, g p) ≤ 16) :
    ∑ J ∈ F, mass g J ≤ Real.exp 32 / 2 ^ r := by
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ r)).mpr
  rw [mul_comm (∑ J ∈ F, mass g J), mul_sum]
  calc
    _ ≤ ∑ J ∈ F, (2 : ℝ) ^ J.card * mass g J := by
      refine sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (mass_nonneg_of_mem g B hg (hF hJ))
      exact pow_le_pow_right₀ (by norm_num) (hr J hJ)
    _ ≤ ∑ J ∈ B.powerset, (2 : ℝ) ^ J.card * mass g J := by
      exact sum_le_sum_of_subset_of_nonneg hF fun _ hJ _ =>
        mul_nonneg (by positivity) (mass_nonneg_of_mem g B hg hJ)
    _ ≤ Real.exp 32 := by
      simpa only [show (2 : ℝ) * 16 = 32 by norm_num] using weighted_mass_le g B hg hB 2 (by norm_num)

lemma powersetCard_mass_le (g : ℕ → ℝ) (B : Finset ℕ) (r : ℕ)
    (hg : ∀ p ∈ B, 0 ≤ g p) (hB : (∑ p ∈ B, g p) ≤ 16) :
    ∑ J ∈ B.powersetCard r, mass g J ≤ Real.exp 32 / 2 ^ r := by
  refine tail_mass_le g B r _ ?_ ?_ hg hB
  · exact fun J hJ => mem_powerset.mpr (mem_powersetCard.mp hJ).1
  · exact fun J hJ => (mem_powersetCard.mp hJ).2.ge

lemma abs_psum_sub_volume_le (g : ℕ → ℝ) (B : Finset ℕ) (r : ℕ)
    (hg : ∀ p ∈ B, 0 ≤ g p) (hB : (∑ p ∈ B, g p) ≤ 16) :
    |psum r B (mass g) - volume g B| ≤ Real.exp 32 / 2 ^ r := by
  let f : Finset ℕ → ℝ := fun J => (-1 : ℝ) ^ J.card * mass g J
  have hv : volume g B = ∑ J ∈ B.powerset, f J := by
    simpa only [volume, f, mass, prod_const_one, mul_one] using
      prod_sub (fun _ : ℕ => (1 : ℝ)) g B
  have hp : psum r B (mass g) = ∑ J ∈ B.powerset with J.card < r, f J := calc
    _ = ∑ j ∈ range r, ∑ J ∈ B.powersetCard j, f J := by
      unfold psum
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      simp only [f, (mem_powersetCard.mp hJ).2]
    _ = _ := sum_card_lt B r f
  have hsplit : (∑ J ∈ B.powerset with J.card < r, f J) +
      (∑ J ∈ B.powerset with r ≤ J.card, f J) = ∑ J ∈ B.powerset, f J := by
    simpa only [not_lt] using sum_filter_add_sum_filter_not B.powerset (fun J => J.card < r) f
  rw [hp, hv, ← hsplit, sub_add_cancel_left, abs_neg]
  calc
    _ ≤ ∑ J ∈ B.powerset with r ≤ J.card, |f J| := abs_sum_le_sum_abs f _
    _ = ∑ J ∈ B.powerset with r ≤ J.card, mass g J := by
      refine sum_congr rfl fun J hJ => ?_
      simp only [f, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mass_nonneg_of_mem g B hg (mem_filter.mp hJ).1)]
    _ ≤ _ := tail_mass_le g B r _ (filter_subset _ _) (fun J hJ => (mem_filter.mp hJ).2) hg hB

end LocalBrun6
