import Submission.Mellin
import Submission.Vdc

/-! Drift of Mellin characters on dyadic boxes and their residue classes. -/
noncomputable section
namespace E821
open Finset Real

private lemma drift_phase {P : ℝ} (m : ℤ) {a H c t q : ℕ} (hp : 1 ≤ P)
    (ha : 0 < a) (hh : 0 < H) (hc : c ∈ dy H) (ht : t ≤ a*q) :
    ‖mch P m (a*c+t) - mch P m (a*c)‖ ≤ 8 * |(m:ℝ)| * q / H := by
  have chord (x y : ℝ) : ‖e x - e y‖ ≤ 8 * |x-y| := by
    rcases le_total y x with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact Vdc.chord_sub h
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact Vdc.chord_sub h
  have hhc := (mem_Ico.mp hc).1
  have hc' := hh.trans_le hhc
  have hd : |log (↑(a*c+t)) - log (↑(a*c))| ≤ (q:ℝ) / H := by
    rw [Nat.cast_add, abs_of_nonneg (sub_nonneg.mpr (log_le_log (by positivity)
      (le_add_of_nonneg_right (by positivity)))), ← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div, div_self (by positivity), add_sub_cancel_left]
    refine (div_le_div₀ (by positivity) (Nat.cast_le.mpr ht) (by positivity)
      (Nat.cast_le.mpr (Nat.mul_le_mul_left a hhc))).trans_eq ?_
    push_cast
    field_simp
  have hm : |(m:ℝ) / P| ≤ |(m:ℝ)| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < P)]
    exact div_le_self (abs_nonneg _) hp
  unfold mch
  refine (chord _ _).trans ?_
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hm hd (abs_nonneg _) (abs_nonneg _))
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

private lemma drift_blocks (a H : ℕ) (v : ℕ → ℂ) :
    ∑ n ∈ dy (a*H), v n = ∑ r ∈ range a, ∑ c ∈ dy H, v (a*c+r) := by
  rw [sum_comm, dy, dy, sum_Ico_eq_sub _ (by omega), show 2*(a*H) = a*(2*H) by ring,
    ← sum_Ico_sub (fun c => ∑ n ∈ range (a*c), v n) (by omega : H ≤ 2*H)]
  simp only [Nat.mul_succ, sum_range_add, add_sub_cancel_left]

private lemma drift_residue {q : ℕ} (hq : 0 < q) (b c : ℕ) (z : ℂ) :
    (∑ r ∈ range q, if (c+r) % q = b % q then z else 0) = z := by
  have h := Vdc.telescope (fun n => if n % q = b % q then z else 0) (Nat.zero_le q) c
  simp only [Nat.Ico_zero_eq_range, Nat.add_mod_left, Nat.zero_add, sub_self, sum_const_zero,
    sum_sub_distrib, sub_eq_zero, Nat.add_comm _ c] at h
  rw [h]
  trans ∑ r ∈ range q, if r = b % q then z else 0
  · exact sum_congr rfl fun r hr => by rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
  · simp [Nat.mod_lt b hq]

private lemma drift_avg {N : ℕ} (hn : 0 < N) {z : ℂ} {f : ℕ → ℂ} {C : ℝ}
    (h : ∀ i ∈ range N, ‖z - f i‖ ≤ C) : ‖z - (N:ℂ)⁻¹ * ∑ i ∈ range N, f i‖ ≤ C := by
  have he : z - (N:ℂ)⁻¹ * ∑ i ∈ range N, f i = (N:ℂ)⁻¹ * ∑ i ∈ range N, (z - f i) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  rw [he, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity : (0:ℝ) < N)]
  simpa [nsmul_eq_mul] using norm_sum_le_of_le _ h

private lemma drift_sum {H : ℕ} (hh : 0 < H) {f g : ℕ → ℂ} {K : ℝ}
    (h : ∀ c ∈ dy H, ‖f c - g c‖ ≤ K / H) :
    ‖(∑ c ∈ dy H, f c) - ∑ c ∈ dy H, g c‖ ≤ K := by
  rw [← sum_sub_distrib]
  simpa only [sum_const, dy_card, nsmul_eq_mul, mul_div_cancel₀ K (by positivity : (H:ℝ) ≠ 0)]
    using norm_sum_le_of_le _ h

theorem bal_low (P : ℝ) (m : ℤ) (a H q b : ℕ) (hp : 1 ≤ P) (ha : 0 < a) (hh : 0 < H)
    (hq : 0 < q) : ‖bal a H q b (mch P m)‖ ≤ 100*q*(1+|(m:ℝ)|) := by
  let S := ∑ c ∈ dy H, mch P m (a*c)
  let z (c : ℕ) := if c % q = b % q then mch P m (a*c) else 0
  have hav : S = ∑ r ∈ range q, ∑ c ∈ dy H,
      if (c+r) % q = b % q then mch P m (a*c) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun c _ => (drift_residue hq b c _).symm
  have hsel : ‖(∑ c ∈ dy H, z c) - (q:ℂ)⁻¹ * S‖ ≤ q * 2 + 8 * |(m:ℝ)| * q := by
    rw [hav]
    apply drift_avg hq
    intro r hr
    have hr' := (mem_range.mp hr).le
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ c ∈ dy H, z (c+r)) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev, ← sum_sub_distrib]
      have hz (n : ℕ) : ‖z n‖ ≤ 1 := by unfold z; split <;> simp
      refine (Vdc.boundary z (r := r) (by omega : H ≤ 2*H) (fun n _ => hz n)).trans ?_
      rw [mul_one]
      gcongr
    · apply drift_sum hh
      intro c hc
      unfold z
      split
      · rw [Nat.mul_add]
        exact drift_phase m hp ha hh hc (Nat.mul_le_mul_left a hr')
      · rw [sub_self, norm_zero]; positivity
  have hsub : ‖S - (a:ℂ)⁻¹ * ∑ n ∈ dy (a*H), mch P m n‖ ≤ 8 * |(m:ℝ)| * q := by
    rw [drift_blocks]
    apply drift_avg ha
    intro r hr
    rw [norm_sub_rev]
    apply drift_sum hh
    exact fun c hc => drift_phase m hp ha hh hc
      ((mem_range.mp hr).le.trans (Nat.le_mul_of_pos_right a hq))
  rw [bal, slab, sum_filter, fill, mul_inv, mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((q:ℂ)⁻¹ * S) _).trans ?_
  have hq' : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  refine (add_le_add hsel ?_).trans (show _ + 8 * |(m:ℝ)| ≤ _ by nlinarith [abs_nonneg (m:ℝ)])
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity : (0:ℝ) < q)]
  exact hsub.trans_eq (by ring)

theorem fill_high (P : ℝ) (m : ℤ) (a H q : ℕ) (hp : 1000 ≤ P) (ha : 0 < a) (hh : 0 < H)
    (hq : 0 < q) (hm : m ≠ 0) (ht : |(m:ℝ)| ≤ (a:ℝ)*H) :
    ‖fill a H q (mch P m)‖ ≤ P^2 * H / |(m:ℝ)| := by
  have hp' : 0 < P := by linarith
  have hm' : 0 < |(m:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have hn := Nat.mul_pos ha hh
  have hu : 0 < |(m:ℝ) / P| := by rw [abs_div, abs_of_pos hp']; positivity
  have hs : 16 * |(m:ℝ) / P| / ↑(a*H) * ↑(1:ℕ) ≤ 1/2 := by
    rw [Nat.cast_one, mul_one, abs_div, abs_of_pos hp', Nat.cast_mul]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ a*H by positivity)]
  have hf := Vdc.log_control (m := 0) (C := 16) hn le_rfl le_rfl hu (by norm_num) (by norm_num)
  have hbound : ‖∑ n ∈ dy (a*H), mch P m n‖ ≤ 10 * 16 * ↑(a*H) / |(m:ℝ) / P| := by
    unfold mch
    calc
      _ = ‖∑ n ∈ dy (a*H), e (|(m:ℝ) / P| * log n)‖ := by
        rcases le_total 0 ((m:ℝ) / P) with h | h
        · rw [abs_of_nonneg h]
        · simp only [abs_of_nonpos h, neg_mul, e_neg, ← map_sum, Complex.norm_conj]
      _ ≤ _ := by
        simpa only [dy, Vdc.term, Nat.mod_one, if_true] using
          hf.first hn (by omega) hu (by norm_num) (q := 1) (by decide) hn 0 hs
  rw [fill, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < q*a)]
  refine hbound.trans ?_
  rw [abs_div, abs_of_pos hp', Nat.cast_mul]
  field_simp
  have hq' : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  nlinarith

end E821
