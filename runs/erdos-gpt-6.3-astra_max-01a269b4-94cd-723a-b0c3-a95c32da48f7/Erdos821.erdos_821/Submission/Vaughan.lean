import Submission.Survey

/-! Vaughan's identity with cutoff `U` and the bilinear form of its remainder. -/
namespace E821.Frame
open Finset Real
open scoped ArithmeticFunction Classical

private lemma low_divisors (a : Frame) {m : ℕ} (hm : 0 < m) :
    {d ∈ Icc 1 a.U | d ∣ m} = {d ∈ m.divisors | d ≤ a.U} := by
  ext d
  rw [mem_filter, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨Nat.mem_divisors.mpr ⟨h.2, hm.ne'⟩, h.1.2⟩,
    fun h => ⟨⟨Nat.pos_of_mem_divisors h.1, h.2⟩, Nat.dvd_of_mem_divisors h.1⟩⟩

private lemma muLow_small (a : Frame) {m : ℕ} (hm : 0 < m) (hu : m ≤ a.U) :
    a.muLow m = if m = 1 then 1 else 0 := by
  rw [muLow, ← sum_filter, a.low_divisors hm, ← mu_sum]
  exact sum_congr (filter_eq_self.mpr fun d hd => (Nat.divisor_le hd).trans hu) fun _ _ => rfl

/-- For each fixed `d`, subtracting the small divisors from `log (n/d)` leaves
only the von Mangoldt terms with `e > U`. -/
private lemma vaughan_row (a : Frame) {n d : ℕ} (hn : 0 < n) :
    (∑ e ∈ Icc 1 a.U, if d*e ∣ n then mainCoeff d e else 0) * Real.log n -
      (∑ e ∈ Icc 1 a.U, if d*e ∣ n then subCoeff d e else 0) =
    ∑ e ∈ n.divisors, if d*e ∣ n ∧ a.U < e then mu d * Λ e else 0 := by
  by_cases hd : d ∣ n
  case neg =>
    have h (e : ℕ) : ¬ d*e ∣ n := fun h => hd ((dvd_mul_right d e).trans h)
    simp [h]
  have hd₀ := Nat.pos_of_dvd_of_pos hd hn
  have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hd₀
  have main : (∑ e ∈ (n/d).divisors with e ≤ a.U, mainCoeff d e) = mu d :=
    sum_ite_eq_of_mem' _ 1 (fun _ => mu d)
      (mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.ne', a.upos⟩)
  simp only [← Nat.dvd_div_iff_mul_dvd hd, ← sum_filter, a.low_divisors hm, subCoeff,
    sum_add_distrib, ← sum_mul, ← mul_sum]
  rw [main, sub_add_eq_sub_sub, ← mul_sub, ← mul_sub,
    ← Real.log_div (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hd₀.ne'),
    ← Nat.cast_div_charZero hd, ← ArithmeticFunction.vonMangoldt_sum,
    ← sum_filter_add_sum_filter_not _ (· ≤ a.U), add_sub_cancel_left]
  simp only [← Nat.divisors_filter_dvd_of_dvd hn.ne' (Nat.div_dvd_of_dvd hd),
    filter_filter, not_le]

theorem vaughan (a : Frame) (n : ℕ) (hn : a.U < n) :
    Λ n = a.light mainCoeff n * Real.log n - a.light subCoeff n - a.rest n := by
  have hn₀ := a.upos.trans hn
  rw [eq_sub_iff_add_eq]
  symm
  unfold light
  rw [sum_mul, ← sum_sub_distrib]
  simp_rw [a.vaughan_row hn₀]
  rw [sum_comm]
  calc
    _ = ∑ e ∈ n.divisors, if a.U < e then Λ e * a.muLow (n/e) else 0 := by
      refine sum_congr rfl fun e he => ?_
      by_cases h : a.U < e
      · rw [if_pos h, muLow, mul_comm, sum_mul]
        refine sum_congr rfl fun d _ => ?_
        simp [h, Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors he), mul_comm e d, ite_mul]
      · simp [h]
    _ = Λ n + a.rest n := by
      rw [rest, ← sum_ite_eq_of_mem' n.divisors n (fun e => Λ e) (Nat.mem_divisors_self n hn₀.ne'),
        ← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      by_cases heq : e = n
      · subst e
        simp [Nat.div_self hn₀, a.muLow_small Nat.one_pos a.upos, hn, a.upos.ne']
      by_cases h : a.U < n/e
      · simp [heq, h]
      have hne : n/e ≠ 1 := by
        intro h1
        apply heq
        simpa [h1] using Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
      have hp := Nat.div_pos (Nat.divisor_le he) (Nat.pos_of_mem_divisors he)
      simp [heq, h, a.muLow_small hp (le_of_not_gt h), hne]

/-- Group the two large factors in `wide` by their product in the patch. -/
theorem rest_wide (a : Frame) (D : Finset ℕ) :
    (∑ n ∈ a.patch, a.rest n * a.delta D n) = a.wide D (fun n => Λ n) a.muLow := by
  rw [wide, ← sum_product', ← sum_filter,
    ← sum_fiberwise_eq_sum_filter _ a.patch (fun p : ℕ × ℕ => p.1 * p.2)]
  refine sum_congr rfl fun n hn => ?_
  rw [rest, ← Nat.sum_divisorsAntidiagonal (fun e m =>
    if a.U < e ∧ a.U < m then Λ e * a.muLow m else 0), ← sum_filter, sum_mul]
  refine sum_congr ?_ fun p hp => ?_
  · have hz := (mem_filter.mp hn).1
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le
      (a.upos.trans (a.zone_u hz)).ne' (a.zone_x hz).le]
    ext ⟨e, m⟩
    simp only [mem_filter, mem_product, mem_Ioc]
    omega
  · rw [(mem_filter.mp hp).2]

end E821.Frame
