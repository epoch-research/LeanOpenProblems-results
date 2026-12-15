import Submission.Inputs

/-! Discrepancy of the divisor weights against rational phases on long intervals. -/
namespace E821
open Finset

private lemma long_single (x y m : ℕ) (hm : 0 < m) (a : ℂ) {Q : ℕ}
    (z : ℕ × ℕ) (hz : z ∈ freq Q) :
    ‖(∑ u ∈ Ico x y, ph z u * (if m ∣ u then a else 0)) -
      ((y-x:ℕ):ℂ) * (if z.1 ∣ m then a / (m:ℂ) else 0)‖ ≤ 4 * (z.1:ℝ) * ‖a‖ := by
  let T := m * z.1
  let f (u : ℕ) := ph z u * (if m ∣ u then a else 0)
  let c := if z.1 ∣ m then a / (m:ℂ) else 0
  have hT : 0 < T := Nat.mul_pos hm (freq_pos hz).1
  -- Only the q multiples of m contribute in one period.
  have hfil : {u ∈ range T | m ∣ u} = (range z.1).image (m * ·) := by
    ext u
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hu, b, rfl⟩
      exact ⟨b, (Nat.mul_lt_mul_left hm).mp hu, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hm).mpr hb, dvd_mul_right _ _⟩
  have hinj : Set.InjOn (m * ·) ↑(range z.1) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  have horth : ∑ b ∈ range z.1, ph z (m*b) = if z.1 ∣ m then (z.1:ℂ) else 0 := by
    simpa [ph, neg_mul, apply_ite] using congrArg (starRingEnd ℂ) (e_rat_orth Q z hz m)
  have hfull : ∑ u ∈ range T, f u = (T:ℂ)*c := by
    simp only [f, mul_ite, mul_zero, ← sum_filter, hfil, sum_image hinj, ← sum_mul, horth]
    unfold c T
    rw [Nat.cast_mul]
    split
    · have : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp
    · simp
  have hpart (r : ℕ) (hr : r ≤ T) : ‖∑ u ∈ range r, f u‖ ≤ (z.1:ℝ)*‖a‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (range_mono hr)
      (fun _ _ _ => norm_nonneg _)).trans_eq ?_)
    simp only [f, norm_mul, ph, norm_e, one_mul, apply_ite norm, norm_zero,
      ← sum_filter, hfil, sum_image hinj, sum_const, card_range, nsmul_eq_mul]
  have hf (u : ℕ) : f (T+u) = f u := by
    have he : ph z T = 1 := by
      rw [ph, neg_mul, e_neg, e_rat_mod z _ 0 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))]
      simp
    simp only [f, ph_add, he, one_mul, Nat.dvd_add_right (show m ∣ T from dvd_mul_right _ _)]
  -- The centered prefix sum is periodic, so only its remainder needs a bound.
  let F (n : ℕ) := (∑ u ∈ range n, f u) - (n:ℂ)*c
  have hper : Function.Periodic F T := by
    intro n
    simp only [F, add_comm n T, sum_range_add, hf, hfull, Nat.cast_add, add_mul,
      add_sub_add_left_eq_sub]
  have hbound (n : ℕ) : ‖F n‖ ≤ 2 * (z.1:ℝ) * ‖a‖ := by
    have hred := hper.nat_mul (n/T) (n%T)
    rw [Nat.cast_id, Nat.mul_comm (n/T), Nat.mod_add_div] at hred
    have hr := (Nat.mod_lt n hT).le
    rw [hred, two_mul, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hpart _ hr) ?_)
    have ht := hpart T le_rfl
    rw [hfull, norm_mul, Complex.norm_natCast] at ht
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (norm_nonneg _)).trans ht
  change ‖(∑ u ∈ Ico x y, f u) - ((y-x:ℕ):ℂ) * c‖ ≤ _
  rcases le_total x y with h | h
  · rw [sum_Ico_eq_sub _ h, Nat.cast_sub h, sub_mul, sub_sub_sub_comm]
    exact (norm_sub_le (F y) (F x)).trans ((add_le_add (hbound y) (hbound x)).trans_eq (by ring))
  · simp only [Ico_eq_empty_of_le h, Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul,
      sum_empty, sub_zero, norm_zero]
    positivity

theorem long_dv (P : ℝ) (Z J G Q x y : ℕ) (hp : 1000 ≤ P) (hg : P^200 ≤ G)
    (hQ : (Q:ℝ) ≤ P) (hZ : 1 ≤ Z) (hx : Z ≤ x) (D S : Finset ℕ) (A : ℕ → ℂ)
    (hd : ∀ d ∈ D, 0 < d ∧ 8*d*J*G ≤ Z) (hs : S ⊆ dy J) (hj : 1 ≤ J)
    (ha : ∀ N : ℕ, N ≤ 2*Z → (∑ d ∈ D ∩ Icc 1 N, ‖A d‖) ≤ P*N)
    (z : ℕ × ℕ) (hz : z ∈ freq Q) :
    ‖(∑ u ∈ Ico x y, ph z u * jdv D A S u) - ((y-x:ℕ):ℂ)*jden D A S z.1‖ ≤ (Z:ℝ)/P^100 := by
  have _ := hZ.trans hx -- The discrepancy estimate holds for every starting point.
  have hp1 : 1 ≤ P := by linarith
  have hG : 0 < G := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hg)
  let N := Z / (8*J*G)
  have hD : D ⊆ Icc 1 N := by
    intro d h
    refine mem_Icc.mpr ⟨(hd d h).1, (Nat.le_div_iff_mul_le (by positivity : 0 < 8*J*G)).mpr ?_⟩
    rw [show d*(8*J*G) = 8*d*J*G by ring]
    exact (hd d h).2
  have hA := ha N ((Nat.div_le_self _ _).trans (by omega))
  rw [inter_eq_left.mpr hD] at hA
  have hS : S.card ≤ J := (card_le_card hs).trans_eq (by rw [dy, Nat.card_Ico]; omega)
  have hq : (z.1:ℝ) ≤ P := (Nat.cast_le.mpr (freq_pos hz).2).trans hQ
  calc
    _ ≤ ∑ d ∈ D, ∑ _j ∈ S, 4 * (z.1:ℝ) * ‖A d‖ := by
      simp only [jdv, jden, mul_sum]
      rw [sum_comm]
      simp_rw [sum_comm (s := Ico x y) (t := S), ← sum_sub_distrib]
      refine norm_sum_le_of_le _ fun d hdD => norm_sum_le_of_le _ fun j hjS => ?_
      exact long_single x y _ (Nat.mul_pos (hd d hdD).1 (dy_pos (hs hjS))) (A d) z hz
    _ = S.card * (4 * (z.1:ℝ) * ∑ d ∈ D, ‖A d‖) := by
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ J * (4 * P * (P*N)) := by gcongr
    _ ≤ (Z:ℝ)/P^100 := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = 4*(J:ℝ)*P^102*N := by ring
        _ ≤ 8*(J:ℝ)*G*N := by
          have h := (pow_le_pow_right₀ hp1 (by decide : 102 ≤ 200)).trans hg
          gcongr
          norm_num
        _ ≤ Z := by exact_mod_cast Nat.mul_div_le Z (8*J*G)

end E821
