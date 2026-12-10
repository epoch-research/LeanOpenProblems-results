import Submission.Proof.EdgeBoundaryFactors

/-! # Even mass on the oversieved side

Both prime factors are in `[p, exp(3h)p]`. Enlarge to the full ordered
square of this *closed* band only for an upper bound. Its harmonic mass
costs `(3h+C+1)/log p`, including a possible atom at the strict sieve cut.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real Parity
noncomputable section

private def factorBand (p : ℕ) (h : ℝ) := insert p (primeBand p (exp (3*h)*p))

private theorem mem_factorBand {q p : ℕ} {h : ℝ} (hq : q.Prime) (hpq : p ≤ q)
    (hqe : (q : ℝ) ≤ exp (3*h)*p) : q ∈ factorBand p h := by
  rcases eq_or_lt_of_le hpq with rfl | hpq
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_primeBand.mpr ⟨hq,Nat.cast_lt.mpr hpq,hqe⟩)

private theorem factorBand_recip {p : ℕ} {h : ℝ} (hp : p.Prime) (hh : 0 ≤ h) :
    (∑ q ∈ factorBand p h, (q : ℝ)⁻¹) ≤ (3*h+primeReciprocalConst+1)/log p := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hP := log_pos (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ))
  have he := (recipBand_exp_bounds (a := log p) (by rw [exp_log hp₀]; exact_mod_cast hp.two_le)
    (show log p ≤ log p + 3*h by linarith)).2
  simp only [exp_add, exp_log hp₀, mul_comm (p : ℝ) (exp _), add_sub_cancel_left,
    recipBand] at he
  have hsep : p ∉ primeBand p (exp (3*h)*p) := fun h => (mem_primeBand.mp h).2.1.false
  rw [factorBand, sum_insert hsep, add_div]
  have hpoint := one_div_le_one_div_of_le hP (log_le_self (Nat.cast_nonneg p))
  linarith only [he, hpoint, one_div (p : ℝ)]

private theorem factors_mem_band {h t : ℝ} {p q r n : ℕ} (hp : p.Prime) (hpt : sqrt t ≤ p)
    (hn : n ∈ targets (Nat.primesBelow p) h t) (hqr : n = q*r)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q) (hpr : p ≤ r) :
    q ∈ factorBand p h ∧ r ∈ factorBand p h := by
  have ht' := (sqrt_le_iff.mp hpt).2
  have H (a b : ℕ) (he : n = a*b) (hb : p ≤ b) : (a : ℝ) ≤ exp (3*h)*p := by
    apply le_of_mul_le_mul_right (a := (p : ℝ)) _ (Nat.cast_pos.mpr hp.pos)
    calc (a : ℝ) * p ≤ (a : ℝ) * b := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)
         _ = (n : ℝ) := by rw [he, Nat.cast_mul]
         _ ≤ exp (3*h)*t := (mem_targets.mp hn).2.1
         _ ≤ exp (3*h)*p^2 := mul_le_mul_of_nonneg_left ht' (exp_pos _).le
         _ = _ := by ring
  exact ⟨mem_factorBand hq hpq (H q r hqr hpr),
    mem_factorBand hr hpr (H r q (hqr.trans (Nat.mul_comm ..)) hpq)⟩

private theorem even_pair_le {q r : ℕ} {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    (hq : q.Prime) (hr : r.Prime) :
    parityWeight 1 h t (q*r) ≤ 2*t/h * ((q : ℝ)⁻¹ * (r : ℝ)⁻¹) := by
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have he : parityWeight 1 h t (q*r) = (2*t/h^3*(q : ℝ)⁻¹*(r : ℝ)⁻¹) *
      bump h (log (t/((q : ℝ)*r))) := by
    rw [parityWeight, trialWeight, lam_mul, lam_prime hq, lam_prime hr, Nat.cast_mul]; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (bump_le_sq hh.le _) (by positivity)).trans_eq ?_
  field_simp

/-- At the closed square and throughout oversieving. In particular this is
`O((h/log t) t/log t)` for `h ≥ 1`, since `log p ≥ (log t)/2`. -/
theorem even_exit_upper {p : ℕ} {h t : ℝ} (hp : p.Prime) (hh : 0 < h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hpt : sqrt t ≤ p) :
    (∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight 1 h t n) ≤
      2*t/h * ((3*h+primeReciprocalConst+1)/log p)^2 := by
  classical
  let D := factorBand p h
  let A := targets (Nat.primesBelow p) h t
  let f := parityWeight 1 h t
  let g := fun a : ℕ × ℕ => a.1 * a.2
  have ht₀ := zero_lt_one.trans ht
  have hf (n) : 0 ≤ f n := parityWeight_nonneg (by norm_num) hh.le ht₀.le n
  have hsub : A.filter (fun n => f n ≠ 0) ⊆ (D ×ˢ D).image g := by
    intro n hn
    obtain ⟨hn,hz⟩ := mem_filter.mp hn
    obtain ⟨q,r,hq,hr,hpq,hpr,he⟩ := even_target_factors hh.le ht hw hpt hn hz
    exact mem_image.mpr ⟨(q,r), mem_product.mpr (factors_mem_band hp hpt hn he hq hr hpq hpr), he.symm⟩
  have primeD {q} (hq : q ∈ D) : q.Prime := by
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact (mem_primeBand.mp hq).1
  have hd : 0 ≤ ∑ q ∈ D, (q : ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  calc
    _ = ∑ n ∈ A.filter (fun n => f n ≠ 0), f n := (sum_filter_ne_zero A).symm
    _ ≤ ∑ n ∈ (D ×ˢ D).image g, f n := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf n
    _ ≤ ∑ a ∈ D ×ˢ D, f (g a) := sum_image_le_of_nonneg fun n _ => hf n
    _ ≤ ∑ a ∈ D ×ˢ D, 2*t/h * ((a.1 : ℝ)⁻¹ * (a.2 : ℝ)⁻¹) := sum_le_sum fun a ha =>
      even_pair_le hh ht₀.le (primeD (mem_product.mp ha).1) (primeD (mem_product.mp ha).2)
    _ = 2*t/h * (∑ q ∈ D, (q : ℝ)⁻¹)^2 := by rw [← mul_sum, sum_product, sq, sum_mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (factorBand_recip hp hh.le) 2) (by positivity)

/-- Bound with just the length log in the denominator. This keeps the better
`1/(h log t)` relative term at very small widths. -/
theorem even_exit_length_bound {p : ℕ} {h t : ℝ} (hp : p.Prime) (hh : 0 < h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hpt : sqrt t ≤ p) :
    (∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight 1 h t n) ≤
      8*(3*h+primeReciprocalConst+1)^2/(h*log t) * (t/log t) := by
  have ht₀ := zero_lt_one.trans ht
  have hL := log_pos ht
  have hLP := log_le_log (sqrt_pos.mpr ht₀) hpt
  rw [log_sqrt ht₀.le] at hLP
  have hA : 0 ≤ 3*h+primeReciprocalConst+1 := by positivity [primeReciprocalConst_pos]
  have hdiv := div_le_div_of_nonneg_left hA (half_pos hL) hLP
  refine (even_exit_upper hp hh ht hw hpt).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity [hLP.trans_lt' (half_pos hL)]) hdiv 2) (by positivity)).trans_eq ?_)
  field_simp; ring

/-- Uniform leading-unit form for *all* positive widths. For `h ≥ 1` the
`1/h` term is unnecessary, as seen directly from `even_exit_length_bound`. -/
theorem even_exit_primary {p : ℕ} {h t : ℝ} (hp : p.Prime) (hh : 0 < h) (ht : 2 ≤ t)
    (hw : 6*h ≤ log t) (hpt : sqrt t ≤ p) :
    (∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight 1 h t n) ≤
      16*(4+primeReciprocalConst)^2 * (h/log t + 1/h) * (t/log t) := by
  have ht₁ := one_lt_two.trans_le ht
  have ht₀ := zero_lt_one.trans ht₁
  have hL₀ := log_pos ht₁
  have hL : 1/2 ≤ log t := by
    have ha := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at ha
    linarith only [ha, log_le_log (by norm_num : (0 : ℝ) < 2) ht]
  have hC := primeReciprocalConst_pos
  let K := 4+primeReciprocalConst
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : 0 ≤ 3*h+primeReciprocalConst+1 := by positivity
  refine (even_exit_length_bound hp hh ht₁ hw hpt).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases le_or_gt 1 h with h₁ | h₁
  · have ha : 3*h+primeReciprocalConst+1 ≤ K*h := by
      dsimp [K]; nlinarith only [h₁, mul_le_mul_of_nonneg_left h₁ hC.le]
    calc _ ≤ 8*(K*h)^2/(h*log t) := by gcongr
         _ = 8*K^2*(h/log t) := by field_simp
         _ ≤ 16*K^2*(h/log t+1/h) := mul_le_mul
           (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg K))
           (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  · have ha : 3*h+primeReciprocalConst+1 ≤ K := by dsimp [K]; linarith
    calc _ ≤ 8*K^2/(h*log t) := by gcongr
         _ ≤ 8*K^2/(h*(1/2)) := by gcongr
         _ = 16*K^2*(1/h) := by ring
         _ ≤ 16*K^2*(h/log t + 1/h) :=
           mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

end
end Erdos970.Research.Brun.Edge.Boundary
