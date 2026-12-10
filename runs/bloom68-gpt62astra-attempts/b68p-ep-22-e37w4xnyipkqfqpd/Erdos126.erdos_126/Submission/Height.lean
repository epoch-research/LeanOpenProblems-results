import Submission.Defs

/-! Height inequalities and log factorizations for the reduced sum and distance. -/

namespace Erdos126Aux

private theorem log_nat_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

private theorem log_nat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Real.log ((m * n : ℕ) : ℝ) = Real.log (m : ℝ) + Real.log (n : ℝ) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

private theorem gcd_dvd_dist (a b : ℕ) : a.gcd b ∣ Nat.dist a b :=
  dvd_add (Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
    (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))

theorem height_comm (a b : ℕ) : height a b = height b a := by
  rw [height, height, max_comm a b, Nat.gcd_comm a b]

theorem height_self (a : ℕ) : height a a = 0 := by
  simp [height]

theorem height_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ height a b :=
  sub_nonneg.mpr <| log_nat_mono (Nat.gcd_pos_of_pos_left b ha)
    ((Nat.gcd_le_right a hb).trans (le_max_right a b))

theorem log_two_le_height {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ height a b := by
  have hd := Nat.le_of_dvd (Nat.dist_pos_of_ne hab) (gcd_dvd_dist a b)
  rw [Nat.dist_eq_max_sub_min] at hd
  have hg := le_min (Nat.gcd_le_left b ha) (Nat.gcd_le_right a hb)
  have h : 2 * a.gcd b ≤ max a b := by omega
  have hgpos := Nat.gcd_pos_of_pos_left b ha
  have hlog := log_nat_mono (Nat.mul_pos (by decide : 0 < 2) hgpos) h
  rw [log_nat_mul (by decide) hgpos, Nat.cast_ofNat] at hlog
  exact le_sub_iff_add_le.mpr hlog

theorem height_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height a c ≤ height a b + height b c := by
  have hdvd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [Nat.mul_comm b a]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have hg₁ := Nat.gcd_pos_of_pos_left b ha
  have hg₂ := Nat.gcd_pos_of_pos_left c hb
  have hg₃ := Nat.gcd_pos_of_pos_left c ha
  have hg := log_nat_mono (Nat.mul_pos hg₁ hg₂) (Nat.le_of_dvd (Nat.mul_pos hb hg₃) hdvd)
  rw [log_nat_mul hg₁ hg₂, log_nat_mul hb hg₃] at hg
  have hm : max a c * b ≤ max a b * max b c := by
    rcases le_total a c with h | h
    · rw [max_eq_right h, Nat.mul_comm c b]
      exact Nat.mul_le_mul (le_max_right a b) (le_max_right b c)
    · rw [max_eq_left h]
      exact Nat.mul_le_mul (le_max_left a b) (le_max_left b c)
  have hm₁ := ha.trans_le (le_max_left a b)
  have hm₂ := hc.trans_le (le_max_right b c)
  have hm₃ := ha.trans_le (le_max_left a c)
  have hlog := log_nat_mono (Nat.mul_pos hm₃ hb) hm
  rw [log_nat_mul hm₃ hb, log_nat_mul hm₁ hm₂] at hlog
  unfold height
  linarith only [hg, hlog]

private theorem gcd_dvd_sum (a b : ℕ) : a.gcd b ∣ a + b :=
  dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

private theorem log_nat_div {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) :
    Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
  rw [Nat.cast_div h (by positivity), Real.log_div (by positivity) (by positivity)]

/-- The logarithmic contribution of `p` to `n` (zero outside its prime factors). -/
private noncomputable def logPart (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * Real.log p

private theorem sum_logPart_eq (S : Finset ℕ) (n : ℕ) (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, logPart n p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hs _ (by simp)]
  rfl

private theorem sum_logPart_le (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, logPart n p ≤ Real.log n := by
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, logPart n p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = _ := sum_logPart_eq _ _ Finset.subset_union_right

private theorem logPart_le {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    logPart n p ≤ Real.log n := by
  simpa only [logPart, Nat.cast_pow, Real.log_pow] using
    log_nat_mono (m := p ^ n.factorization p) (pow_pos hp.pos _) (Nat.ordProj_le p hn.ne')

/-- Removing the gcd from an integer divisible by it removes exactly the
common part of the two input valuations. -/
private theorem reduced_factorization {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a.gcd b ∣ n) (p : ℕ) :
    n.factorization p - min (a.factorization p) (b.factorization p) =
      (n / a.gcd b).factorization p := by
  rw [Nat.factorization_div h, Nat.factorization_gcd ha.ne' hb.ne']
  rfl

private theorem weight_eq_logPart {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    weight p a b = logPart ((a + b) / a.gcd b) p := by
  rw [weight, plusDepth, reduced_factorization ha hb (gcd_dvd_sum a b)]
  rfl

private theorem diffWeight_eq_logPart {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    diffWeight p a b = logPart (Nat.dist a b / a.gcd b) p := by
  rw [diffWeight, minusDepth, reduced_factorization ha hb (gcd_dvd_dist a b)]
  rfl

private theorem log_dist_div_le_height {a b : ℕ} (ha : 0 < a) (hab : a ≠ b) :
    Real.log ((Nat.dist a b / a.gcd b : ℕ) : ℝ) ≤ height a b := by
  have hd := Nat.dist_pos_of_ne hab
  rw [log_nat_div hd (Nat.gcd_pos_of_pos_left b ha) (gcd_dvd_dist a b), height]
  apply sub_le_sub_right (log_nat_mono hd _) _
  rw [Nat.dist_eq_max_sub_min]
  exact Nat.sub_le _ _

theorem diffWeight_le_height {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : diffWeight p a b ≤ height a b := by
  rw [diffWeight_eq_logPart ha hb]
  refine (logPart_le hp ?_).trans (log_dist_div_le_height ha hab)
  exact Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hab) (gcd_dvd_dist a b))
    (Nat.gcd_pos_of_pos_left b ha)

theorem weight_le_height_add {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    weight p a b ≤ height a b + Real.log 2 := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hs := add_pos ha hb
  have hd := gcd_dvd_sum a b
  have hpart := logPart_le hp (Nat.div_pos (Nat.le_of_dvd hs hd) hg)
  rw [log_nat_div hs hg hd] at hpart
  have hlog := log_nat_mono hs (show a + b ≤ 2 * max a b by omega)
  rw [log_nat_mul (by decide) (ha.trans_le (le_max_left a b)), Nat.cast_ofNat] at hlog
  rw [weight_eq_logPart ha hb, height]
  linarith only [hpart, hlog]

private theorem sum_weight_eq (S : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : (a + b).primeFactors ⊆ S) :
    ∑ p ∈ S, weight p a b = Real.log ((a + b : ℕ) : ℝ) - Real.log (a.gcd b : ℝ) := by
  have hd := gcd_dvd_sum a b
  have hsub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (add_pos ha hb).ne'
  simp_rw [weight_eq_logPart ha hb]
  rw [sum_logPart_eq S _ (hsub.trans hs), log_nat_div (add_pos ha hb) (Nat.gcd_pos_of_pos_left b ha) hd]

theorem height_le_sum_weight (S : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : (a+b).primeFactors ⊆ S) : height a b ≤ ∑ p ∈ S, weight p a b := by
  rw [height, sum_weight_eq S ha hb hs]
  exact sub_le_sub_right (log_nat_mono (ha.trans_le (le_max_left a b)) (by omega)) _

theorem half_height_le_sum_weight (S : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : (a+b).primeFactors ⊆ S) : height a b / 2 ≤ (∑ p ∈ S, weight p a b) - Real.log 2 := by
  have hgm : a.gcd b * max a b ≤ a * b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact Nat.mul_le_mul_right _ (Nat.gcd_le_left b ha)
    · rw [max_eq_left h, Nat.mul_comm a b]
      exact Nat.mul_le_mul_right _ (Nat.gcd_le_right a hb)
  have h : 2 ^ 2 * (a.gcd b * max a b) ≤ (a + b) ^ 2 :=
    (Nat.mul_le_mul_left 4 hgm).trans (by simpa only [Nat.mul_assoc] using four_mul_le_sq_add a b)
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hm := ha.trans_le (le_max_left a b)
  have hlog := log_nat_mono (Nat.mul_pos (by decide : 0 < 2 ^ 2) (Nat.mul_pos hg hm)) h
  rw [log_nat_mul (by decide) (Nat.mul_pos hg hm), log_nat_mul hg hm] at hlog
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  rw [height, sum_weight_eq S ha hb hs]
  linarith only [hlog]

theorem sum_kern_nonpos (S : Finset ℕ) {T : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hs : (a+b).primeFactors ⊆ S) : ∑ p ∈ S, kern T p a b ≤ 0 := by
  simp only [kern, if_neg hab, Finset.sum_sub_distrib, sub_nonpos]
  refine le_trans ?_ (height_le_sum_weight S ha hb hs)
  simp_rw [diffWeight_eq_logPart ha hb]
  exact (sum_logPart_le S _).trans (log_dist_div_le_height ha hab)

end Erdos126Aux
