import Submission.Plane

/-! The constant mode of the pole and the averaged contribution of the other modes. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical
variable {a : Frame} {N M R H c : ℕ}

lemma harm_le (a : Frame) : harm a.S ≤ 1 := by
  calc
    _ ≤ ∑ j ∈ dy a.J, (j:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg a.block fun _ _ _ => by positivity
    _ ≤ ∑ _j ∈ dy a.J, (a.J:ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => inv_anti₀ (Nat.cast_pos.mpr a.jpos) ?_
      exact Nat.cast_le.mpr (mem_Ico.mp hj).1
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, dy_card]; exact mul_inv_le_one

lemma tail_dvd (s : a.Span N M R H c) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : a.Tail N c D f) (q : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ D with q ∣ d, (d:ℝ)⁻¹) ≤ (a.K:ℝ) / q := by
  have sub : {d ∈ D | q ∣ d} ⊆ (Icc 1 (a.X^2)).image (q * ·) := by
    intro d hd
    obtain ⟨hd, n, rfl⟩ := mem_filter.mp hd
    refine mem_image.mpr ⟨n, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hf.good _ hd).1.1, ?_⟩, rfl⟩
    calc
      n ≤ q*n := Nat.le_mul_of_pos_left _ hq
      _ ≤ 2*N*(q*n) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.np)
      _ ≤ 2*N*(q*n)*a.U := Nat.le_mul_of_pos_right _ a.upos
      _ ≤ c*N^2 := hf.size _ hd
      _ ≤ 16*(c*N^2) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ _ := s.hiZ
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans ?_
  rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hq e)]
  simp only [Nat.cast_mul, mul_inv_rev, ← sum_mul]
  rw [← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [pow_zero, one_div] using
    a.moments.harm (a.X^2) (Nat.pow_le_pow_right a.xpos (by decide)) 0 (by decide)

theorem density_bound (s : a.Span N M R H c) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : a.Tail N c D f) (q : ℕ) (hq : 1 ≤ q) :
    |a.density D f q| ≤ (a.K:ℝ)^3 / q := by
  have hb := (exp_pos _).le.trans a.b.main_bounds.1
  have hs : 0 ≤ harm a.S := by unfold harm; positivity
  rw [density, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hs, ← sum_filter]
  refine (mul_le_of_le_one_right (by positivity) a.harm_le).trans ?_
  refine (mul_le_of_le_one_left (abs_nonneg _) a.b.main_bounds.2).trans ?_
  calc
    _ ≤ ∑ d ∈ D with q ∣ d, (a.K:ℝ)^2 * (d:ℝ)⁻¹ := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hf.bound _ (mem_filter.mp hd).1) (by positivity)
    _ ≤ (a.K:ℝ)^2 * (a.K / (q:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_dvd s D f hf q hq) (by positivity)
    _ = _ := by rw [← mul_div_assoc, ← pow_succ]

private lemma ram_sum (H q : ℕ) (hq : 0 < q) :
    (∑ h ∈ Icc 1 H, ‖ram q h‖) ≤ (H:ℝ) * tau q := by
  calc
    _ ≤ ∑ h ∈ Icc 1 H, ∑ d ∈ q.divisors, if d ∣ h then (d:ℝ) else 0 := by
      refine sum_le_sum fun h hh => ?_
      have hp : 0 < h := (mem_Icc.mp hh).1
      rw [← sum_filter]
      refine (ram_bound q h hq hp).trans_eq (sum_congr ?_ fun _ _ => rfl)
      ext d
      simp [Nat.mem_divisors, hp.ne', hq.ne', and_comm]
    _ ≤ ∑ _d ∈ q.divisors, (H:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [← sum_filter, show Icc 1 H = Ioc 0 H from Icc_succ_left_eq_Ioc _ _,
        sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      exact_mod_cast Nat.div_mul_le_self H d
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- Away from the constant mode, roughness saves a power of the cutoff. -/
private lemma density_sq (s : a.Span N M R H c) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : a.Tail N c D f) {q : ℕ} (hq : 1 ≤ q) (hne : q ≠ 1) :
    |a.density D f q|^2 ≤ 1 / (a.K:ℝ)^3901 / q := by
  rcases lt_or_ge (a.K^4000) q with h | h
  · have hk := a.kr
    have h' : (a.K:ℝ)^4000 ≤ q := by exact_mod_cast h.le
    refine (pow_le_pow_left₀ (abs_nonneg _) (density_bound s D f hf q hq) 2).trans ?_
    grow [a.k2, h']
  · obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hne
    have hz : a.density D f q = 0 := by
      rw [density, sum_eq_zero, mul_zero, zero_mul]
      exact fun d hd => if_neg fun hdq => (hf.good _ hd).1.2 p hp
        ((Nat.le_of_dvd hq hpq).trans h) (hpq.trans hdq)
    rw [hz, abs_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem base_sum (s : a.Span N M R H c) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : a.Tail N c D f) :
    (∑ h ∈ Icc 1 H, |a.base D f h - (a.density D f 1)^2|) ≤ (H:ℝ)/a.K^3900 := by
  have h1 : 1 ∈ Icc 1 a.Q := mem_Icc.mpr ⟨le_rfl, a.qpos⟩
  have hy : a.Q ≤ a.Y := a.qj.le.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans a.jy)
  have hx : a.Q ≤ a.X^8 := hy.trans (a.yu'.trans (a.ux'.trans (Nat.le_pow (by decide))))
  have ht : (∑ q ∈ Icc 1 a.Q, tau q / (q:ℝ)) ≤ a.K := by
    simpa only [pow_one] using a.moments.harm a.Q hx 1 (by decide)
  calc
    _ ≤ ∑ h ∈ Icc 1 H, ∑ q ∈ (Icc 1 a.Q).erase 1, ‖ram q h‖ * |a.density D f q|^2 := by
      refine sum_le_sum fun h _ => ?_
      simp only [base, pole_sum, capped, ← Complex.ofReal_mul, Complex.re_sum,
        Complex.re_mul_ofReal, sq]
      rw [← sum_erase_add _ _ h1, ram_one, Complex.one_re, one_mul, add_sub_cancel_right]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
    _ ≤ (H:ℝ)/a.K^3901 * ∑ q ∈ Icc 1 a.Q, tau q / (q:ℝ) := by
      rw [sum_comm, mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
        fun q _ _ => mul_nonneg (by positivity) (div_nonneg (tau_nonneg q) (by positivity)))
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      have hp := (mem_Icc.mp hq).1
      rw [← sum_mul]
      refine (mul_le_mul (ram_sum H q hp) (density_sq s D f hf hp hne)
        (sq_nonneg _) (mul_nonneg (by positivity) (tau_nonneg _))).trans_eq ?_
      ring
    _ ≤ (H:ℝ)/a.K^3901 * a.K := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [pow_succ _ 3900, ← div_div, div_mul_cancel₀ _ a.kr.ne']

theorem base_bound (s : a.Span N M R H c) (D : Finset ℕ) (f : ℕ → ℝ)
    (hf : a.Tail N c D f) (h : ℕ) (hh : h ∈ Icc 1 H) :
    |a.base D f h| ≤ (a.K:ℝ)^12010 := by
  have he : |a.base D f h - (a.density D f 1)^2| ≤ (a.K:ℝ)^12000 := by
    refine le_trans ?_ ((base_sum s D f hf).trans ?_)
    · exact single_le_sum (f := fun k => |a.base D f k - (a.density D f 1)^2|)
        (fun _ _ => abs_nonneg _) hh
    · exact (div_le_self (by positivity) (one_le_pow₀ a.moments.pos)).trans (by exact_mod_cast s.hhi)
  have hk := a.kr
  have hd : |a.density D f 1| ≤ (a.K:ℝ)^3 := by simpa using density_bound s D f hf 1 le_rfl
  have hd' : |a.density D f 1|^2 ≤ (a.K:ℝ)^12000 :=
    (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (by grow [a.k2])
  have ht := abs_sub_le (a.base D f h) ((a.density D f 1)^2) 0
  rw [sub_zero, sub_zero, abs_pow] at ht
  refine ht.trans ((add_le_add he hd').trans ?_)
  rw [← two_mul]
  grow [a.k2]

end E821.Frame
