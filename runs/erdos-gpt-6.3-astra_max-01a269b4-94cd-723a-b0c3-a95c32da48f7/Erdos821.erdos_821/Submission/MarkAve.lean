import Submission.Mark

/-! The divisor average of a factorial marker, compared to the Euler product. -/
noncomputable section
namespace E821.Band
open Finset Real
variable (b : Band)

private lemma sum_inv_pr : (∑ p : b.Pr, (p.val : ℝ)⁻¹) = b.L := by
  simpa only [attach_eq_univ, L] using sum_attach b.P (fun p : ℕ => (p : ℝ)⁻¹)

theorem main_bounds : Real.exp (-b.L) ≤ b.main ∧ b.main ≤ 1 := by
  have lower (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) : exp (-x) ≤ 1 - x / 2 := by
    rw [exp_neg, ← one_div]
    refine (one_div_le_one_div_of_le (by positivity) (add_one_le_exp x)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hp (p : b.Pr) : exp (-(p.val : ℝ)⁻¹) ≤ 1 - 1 / (2 * (p.val : ℝ)) := by
    rw [one_div, mul_inv_rev, ← div_eq_mul_inv]
    exact lower _ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (b.pr p).one_lt.le))
  unfold main
  rw [← b.sum_inv_pr, ← sum_neg_distrib, exp_sum]
  exact ⟨prod_le_prod (fun _ _ => (exp_pos _).le) (fun p _ => hp p),
    prod_le_one (fun p _ => (exp_pos _).le.trans (hp p))
      (fun _ _ => sub_le_self _ (by positivity))⟩

private lemma subset_product (x : ℝ) :
    ∑ S : Finset b.Pr, x ^ S.card / b.cardP S = ∏ p : b.Pr, (1 + x / p.val) := by
  rw [prod_one_add, powerset_univ]
  simp only [prod_div_distrib, prod_const, cardP, Nat.cast_prod]

private def aveTerm (i : ℕ) (S : Finset b.Pr) := b.score i S.card / b.cardP S
private def fullAve (i : ℕ) := ∑ S : Finset b.Pr, b.aveTerm i S

private lemma fullAve_zero : b.fullAve 0 = b.main := by
  simp only [fullAve, aveTerm, score, Nat.descFactorial_zero, Nat.cast_one, pow_zero,
    div_one, one_mul, Nat.sub_zero, b.subset_product, main]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [div_div, neg_div, sub_eq_add_neg]

private lemma subset_mass :
    ∑ S : Finset b.Pr, (2 : ℝ) ^ S.card / b.cardP S ≤ exp (2 * b.L) := by
  rw [b.subset_product, ← b.sum_inv_pr, mul_sum, exp_sum]
  refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
  rw [add_comm, div_eq_mul_inv]
  exact add_one_le_exp _

private lemma score_le_scale (i r : ℕ) : |b.score i r| ≤ (i.factorial : ℝ) * 2^i := by
  have := b.Lpos
  refine le_trans ?_ (div_le_self (by positivity) (one_le_pow₀ (show 1 ≤ b.L from b.mass) (n := i)))
  rw [score, abs_mul, abs_of_nonneg (by positivity), abs_pow,
    show |(-1/2 : ℝ)| = 2⁻¹ by norm_num, inv_pow, ← div_eq_mul_inv, div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast (Nat.choose_le_two_pow r i).trans
    (Nat.pow_le_pow_right (by decide) (show r ≤ i + (r-i) by omega))

/-- A single weighted estimate covers both discarded sets and repeated primes. -/
private lemma weighted_ave (i : ℕ) (A : Finset (Finset b.Pr)) (f : Finset b.Pr → ℝ)
    {z : ℝ} (hz : 0 ≤ z) (hf : ∀ S ∈ A, |f S| ≤ 2^S.card * z) :
    |∑ S ∈ A, b.aveTerm i S * f S| ≤ (i.factorial : ℝ) * 2^i * exp (2*b.L) * z := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ S ∈ A, (i.factorial : ℝ) * 2^i * (2^S.card / b.cardP S) * z := by
      refine sum_le_sum fun S hS => ?_
      rw [aveTerm, abs_mul, abs_div, Nat.abs_cast]
      refine (mul_le_mul (div_le_div_of_nonneg_right (b.score_le_scale i S.card) (Nat.cast_nonneg _))
        (hf S hS) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ ≤ ∑ S : Finset b.Pr, (i.factorial : ℝ) * 2^i * (2^S.card / b.cardP S) * z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      gcongr
      exact b.subset_mass

private lemma aveTerm_insert (i : ℕ) (S : Finset b.Pr) (p : b.Pr) (hp : p ∉ S) :
    b.aveTerm i S * b.law.w p = b.aveTerm (i+1) (insert p S) / (insert p S).card := by
  have hc : b.cardP (insert p S) = p.val * b.cardP S := prod_insert hp
  rw [aveTerm, aveTerm, card_insert_of_notMem hp, eq_div_iff (by positivity), hc, Nat.cast_mul,
    score, score, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.succ_sub_succ, pow_succ]
  simp only [law, div_eq_mul_inv, mul_inv]
  ring

/-- Insert a fresh prime and distinguish it. Each resulting set occurs once per member,
so the only discrepancy between successive orders comes from primes already present. -/
private lemma fullAve_diff (i : ℕ) :
    b.fullAve i - b.fullAve (i+1) = ∑ S : Finset b.Pr, b.aveTerm i S * ∑ p ∈ S, b.law.w p := by
  have step : (∑ S : Finset b.Pr, ∑ p ∈ univ \ S, b.aveTerm i S * b.law.w p) =
      b.fullAve (i+1) := by
    calc
      _ = ∑ T : Finset b.Pr, ∑ _p ∈ T, b.aveTerm (i+1) T / T.card := by
        rw [sum_sigma', sum_sigma']
        refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩)
          (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
        · simp
        · simp
        · rintro ⟨S, p⟩ hp
          simp at hp
          simp [erase_insert hp]
        · rintro ⟨T, p⟩ hp
          simp at hp
          simp [insert_erase hp]
        · rintro ⟨S, p⟩ hp
          exact b.aveTerm_insert i S p (by simpa using hp)
      _ = _ := by
        refine sum_congr rfl fun T _ => ?_
        rw [sum_const, nsmul_eq_mul]
        by_cases hT : T.card = 0
        · simp [aveTerm, score, hT]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hT)
  rw [← step, fullAve, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, sum_sdiff_eq_sub (subset_univ _), b.law.one]
  ring

private lemma fullAve_error (i Y : ℕ) (hy : 1 ≤ Y) (hmin : ∀ p ∈ b.P, Y ≤ p) :
    |b.fullAve i - b.main| ≤ (i : ℝ) * ((i.factorial : ℝ) * 2^i * exp (2*b.L) * (1/(Y:ℝ))) := by
  have hw (p : b.Pr) : b.law.w p ≤ 1 / (Y:ℝ) := by
    change (p.val : ℝ)⁻¹ / b.L ≤ _
    refine (div_le_self (by positivity) b.mass).trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmin _ p.property)
  have hf (S : Finset b.Pr) : |∑ p ∈ S, b.law.w p| ≤ 2^S.card * (1 / (Y:ℝ)) := by
    rw [abs_of_nonneg (sum_nonneg fun p _ => b.law.pos p)]
    refine (sum_le_sum (s := S) (fun p _ => hw p)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.lt_two_pow_self (n := S.card)).le
  rw [← b.fullAve_zero, ← sum_range_sub b.fullAve i]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range i, (i.factorial : ℝ) * 2^i * exp (2*b.L) * (1/(Y:ℝ)) := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_sub_comm, b.fullAve_diff]
      refine (b.weighted_ave j univ (fun S => ∑ p ∈ S, b.law.w p)
        (by positivity) (fun S _ => hf S)).trans ?_
      have hji := (mem_range.mp hj).le
      gcongr
      norm_num
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private lemma ave_tail (i t : ℕ) :
    |b.ave i t - b.fullAve i| ≤ (i.factorial : ℝ) * 2^i * exp (2*b.L) * (1/(2^t:ℝ)) := by
  rw [abs_sub_comm]
  change |(∑ S : Finset b.Pr, b.aveTerm i S) - ∑ S ∈ b.small t, b.aveTerm i S| ≤ _
  rw [← sum_sdiff_eq_sub (subset_univ _)]
  have h (S : Finset b.Pr) (hS : S ∈ univ \ b.small t) :
      |(1:ℝ)| ≤ 2^S.card * (1/(2^t:ℝ)) := by
    have hs : t < S.card := by simpa [small] using (mem_sdiff.mp hS).2
    rw [abs_one, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hs.le
  simpa only [mul_one] using b.weighted_ave i _ (fun _ => 1) (by positivity) h

theorem ave_error (i t Y : ℕ) (hy : 1 ≤ Y) (hmin : ∀ p ∈ b.P, Y ≤ p) :
    |b.ave i t - b.main| ≤ ((i:ℝ)+1) * (((i.factorial:ℝ)*2^i)+1) * Real.exp (2*b.L) *
      (1/(2^t:ℝ) + 1/(Y:ℝ)) := by
  refine (abs_sub_le _ (b.fullAve i) _).trans
    ((add_le_add (b.ave_tail i t) (b.fullAve_error i Y hy hmin)).trans ?_)
  rw [mul_add]
  apply add_le_add
  · gcongr ?_ * _ * _
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  · rw [← mul_assoc, ← mul_assoc]
    gcongr <;> linarith

end E821.Band
