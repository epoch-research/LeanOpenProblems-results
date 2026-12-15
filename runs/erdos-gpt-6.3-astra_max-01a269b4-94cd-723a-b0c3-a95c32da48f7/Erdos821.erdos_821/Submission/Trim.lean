import Submission.Inputs

/-! Divisor weights and the cost of clipping the marked fields. -/
namespace E821
open Finset

theorem jdv_bound {M : ℝ} (hm : 0 ≤ M) (D S : Finset ℕ) (A : ℕ → ℂ) (i : ℕ)
    (ha : ∀ d ∈ D, ‖A d‖ ≤ M * tau d^i) (n : ℕ) (hn : 0 < n) :
    ‖jdv D A S n‖ ≤ M * tau n^(i+2) := by
  let T := (D ×ˢ S).filter fun p => p.1 * p.2 ∣ n
  have hs : T ⊆ n.divisors ×ˢ n.divisors := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans h, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans h, hn.ne'⟩⟩
  rw [jdv, ← sum_product', ← sum_filter]
  calc
    _ ≤ ∑ _p ∈ T, M * tau n^i := by
      refine norm_sum_le_of_le _ fun p hp => ?_
      exact (ha p.1 (mem_product.mp (mem_filter.mp hp).1).1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _)
          (tau_dvd (Nat.mem_divisors.mp (mem_product.mp (hs hp)).1).1 hn) i) hm)
    _ ≤ ∑ _p ∈ n.divisors ×ˢ n.divisors, M * tau n^i :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg hm (pow_nonneg (tau_nonneg n) i)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, pow_add, tau]; ring

theorem jden_bound {M : ℝ} {X J : ℕ} (hm : Moments M X 500) (D S : Finset ℕ) (A : ℕ → ℂ)
    (hd : D ⊆ Icc 1 X) (hs : S ⊆ dy J) (ha : ∀ d ∈ D, ‖A d‖ ≤ M * tau d^4)
    (q : ℕ) : ‖jden D A S q‖ ≤ M^2 := by
  have hM := zero_le_one.trans hm.pos
  have hj : ∑ j ∈ S, (j:ℝ)⁻¹ ≤ 1 := by
    calc
      _ ≤ ∑ j ∈ dy J, (j:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
      _ ≤ ∑ _j ∈ dy J, (J:ℝ)⁻¹ := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
        have : 0 < J := by omega
        exact inv_anti₀ (by positivity) (Nat.cast_le.mpr h₁)
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, dy_card]; exact mul_inv_le_one
  rw [jden, sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm.harm X le_rfl 4 (by decide)) hM)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd fun _ _ _ => by positivity)
  refine norm_sum_le_of_le _ fun d h => ?_
  rw [← mul_div_assoc]
  calc
    _ ≤ ∑ j ∈ S, M * tau d^4 / d * (j:ℝ)⁻¹ := by
      refine norm_sum_le_of_le _ fun j _ => ?_
      split
      · rw [norm_div, Complex.norm_natCast, Nat.cast_mul, ← div_eq_mul_inv, div_div]
        exact div_le_div_of_nonneg_right (ha d h) (by positivity)
      · rw [norm_zero]; positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hj

namespace Band
variable (b : Band) {P M : ℝ} {Z J G Y t l m L B : ℕ}

private lemma trim_error (o : b.Room P M Z J G Y t l m L B) (i : ℕ) (hi : i ≤ l+m)
    (F : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖F n‖ ≤ M * tau n^6) (n : ℕ) (hn : 0 < n) :
    ‖b.field i (clip P F) n - b.field i F n‖ ≤ tau n^180 / P^100 := by
  have hp : 0 < P := by linarith [o.big]
  have hm : 0 < M := by linarith [o.mid]
  have hb : 0 < (B:ℝ) := hm.trans_le o.slow
  have ht : 0 < tau n := zero_lt_one.trans_le (tau_one_le hn)
  have hc : ‖clip P F n - F n‖ ≤ ‖F n‖^30 / P^(4*29) := by
    unfold clip
    split
    · rw [sub_self, norm_zero]; positivity
    · rename_i h
      rw [zero_sub, norm_neg, le_div_iff₀ (by positivity), pow_mul, pow_succ' _ 29]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _) (norm_nonneg _)
  rw [field, field, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (b.mark_nn ..)]
  calc
    _ ≤ (B:ℝ) * ((M * tau n^6)^30 / P^(4*29)) := by
      refine mul_le_mul (o.mark_bound b i hi n) (hc.trans ?_) (norm_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf n hn) _) (by positivity)
    _ ≤ _ := by grow [o.slow, o.fast, show 1 ≤ P by linarith [o.big]]

theorem merge_close (o : b.Room P M Z J G Y t l m L B) (i : ℕ) (hi : i ≤ l+m)
    (F : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖F n‖ ≤ M * tau n^6) (N : ℕ) (hn : N ≤ 16*Z^2) :
    (∑ n ∈ Icc 1 N, ‖b.field i (clip P F) n - (b.approx i t n:ℂ) * F n‖) ≤ (N:ℝ)/P^90 := by
  have hp : 0 < P := by linarith [o.big]
  have hm : 0 < M := by linarith [o.mid]
  have hmp := o.slow.trans (o.B_le b)
  have hc : (i.factorial:ℝ) * 2^i / b.L^i ≤ P :=
    (div_le_self (by positivity) (one_le_pow₀ b.mass)).trans ((o.bound i hi).trans (o.B_le b))
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (tau n^180 / P^100 + tau n^180 / P^100) := by
      refine sum_le_sum fun n h => ?_
      have hn' : 0 < n := (mem_Icc.mp h).1
      have ht : 0 < tau n := zero_lt_one.trans_le (tau_one_le hn')
      refine (norm_sub_le_norm_sub_add_norm_sub _ (b.field i F n) _).trans
        (add_le_add (b.trim_error o i hi F hf n hn') ?_)
      rw [field, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ P * tau n^2 / 2^t * (M * tau n^6) := by
          refine mul_le_mul ((b.mark_error i t n hn').trans ?_) (hf n hn') (norm_nonneg _) (by positivity)
          gcongr
        _ ≤ _ := by grow [o.huge, hmp, tau_one_le hn', show 1 ≤ P by linarith [o.big]]
    _ ≤ _ := by
      rw [sum_add_distrib, ← two_mul, ← sum_div]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (o.htau.sum N hn 180 (by decide)) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      grow [hmp, show 2 ≤ P by linarith [o.big]]

theorem clip_close (o : b.Room P M Z J G Y t l m L B) (F H : ℕ → ℂ)
    (hf : ∀ n, 0 < n → ‖F n‖ ≤ M * tau n^6) (hh : ∀ n, 0 < n → ‖H n‖ ≤ M * tau n^6)
    (x y h : ℕ) (hx : Z ≤ x) (hy : y ≤ 2*Z) (hhz : h ≤ Z) :
    ‖(∑ u ∈ Ico x y, b.field l F u * b.field l H (u+h)) -
      (∑ u ∈ Ico x y, b.field l (clip P F) u * b.field l (clip P H) (u+h))‖ ≤ (Z:ℝ)/P^40 := by
  have hz : 0 < Z := o.hZ
  have hp : 0 < P := by linarith [o.big]
  have hm : 0 < M := by linarith [o.mid]
  have hmp := o.slow.trans (o.B_le b)
  have hl := Nat.le_add_right l m
  have hfield (f : ℕ → ℂ) (n : ℕ) (hn : 0 < n) (ha : ‖f n‖ ≤ M * tau n^6) :
      ‖b.field l f n‖ ≤ P^2 * tau n^180 := by
    rw [field, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.mark_nn ..), pow_two P, mul_assoc]
    exact mul_le_mul ((o.mark_bound b l hl n).trans (o.B_le b))
      (ha.trans (mul_le_mul hmp (pow_le_pow_right₀ (tau_one_le hn) (by decide)) (by positivity) hp.le))
      (norm_nonneg _) hp.le
  -- Both translates of the interval fit in [1, 3Z].
  have hsum (k : ℕ) (hk : k ≤ Z) :
      ∑ u ∈ Ico x y, tau (u+k)^360 ≤ ((3*Z:ℕ):ℝ) * M := by
    have hsub : (Ico x y).image (· + k) ⊆ Icc 1 (3*Z) := by
      intro n hn
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hu
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    refine le_trans ?_ (o.htau.sum (3*Z) (by nlinarith) 360 (by decide))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    rw [sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ Ico x y, (tau u^360 + tau (u+h)^360) / P^98 := by
      refine norm_sum_le_of_le _ fun u hu => ?_
      have hu' : 0 < u := hz.trans_le (hx.trans (mem_Ico.mp hu).1)
      have hv : 0 < u+h := by omega
      calc
        _ ≤ tau u^180 / P^100 * (P^2 * tau (u+h)^180) +
            P^2 * tau u^180 * (tau (u+h)^180 / P^100) := by
          refine (norm_sub_le_norm_sub_add_norm_sub _
            (b.field l (clip P F) u * b.field l H (u+h)) _).trans (add_le_add ?_ ?_)
          · rw [← sub_mul, norm_mul, norm_sub_rev]
            exact mul_le_mul (b.trim_error o l hl F hf u hu') (hfield H _ hv (hh _ hv))
              (norm_nonneg _) (by positivity)
          · rw [← mul_sub, norm_mul, norm_sub_rev]
            exact mul_le_mul (hfield (clip P F) _ hu' ((clip_le ..).trans (hf _ hu')))
              (b.trim_error o l hl H hh _ hv) (norm_nonneg _) (by positivity)
        _ = 2 * tau u^180 * tau (u+h)^180 / P^98 := by field_simp; ring
        _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [show 360 = 180 * 2 by rfl, pow_mul, pow_mul]
          exact two_mul_le_add_sq _ _
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib]
      refine (div_le_div_of_nonneg_right (add_le_add (hsum 0 (Nat.zero_le _)) (hsum h hhz))
        (by positivity)).trans ?_
      rw [← two_mul]; push_cast
      grow [hmp, show 2 ≤ P by linarith [o.big], show 3 ≤ P by linarith [o.big]]

end Band
end E821
