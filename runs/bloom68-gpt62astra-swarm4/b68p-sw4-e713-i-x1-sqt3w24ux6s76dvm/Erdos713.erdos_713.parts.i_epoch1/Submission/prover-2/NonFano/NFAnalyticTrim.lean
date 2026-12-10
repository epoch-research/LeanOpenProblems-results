import Submission.NonFano.NFAnalyticCounts

/-! # Regularizing a near-extremal host

With `m = √n`, the hypothesis `t³*m ≥ 1` absorbs finite-size terms. A
second moment centered at `m` controls the *total degree* of vertices above
`(1+t)m`. The same centering, now in the trimmed graph, bounds its pair defect. -/

namespace NonFano.Geo.Analytic
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Sum of degrees, as a real number. -/
def mass : ℝ := ∑ x, (G.degree x : ℝ)

lemma mass_eq_twice_edges : mass G = 2 * (G.edgeFinset.card : ℝ) := by
  unfold mass; exact_mod_cast G.sum_degrees_eq_twice_card_edges

private def moment : ℝ := ∑ x, (G.degree x : ℝ)^2
private def variance (m : ℝ) : ℝ := ∑ x, ((G.degree x : ℝ) - m)^2
private def highMass (D : ℕ) : ℝ := ∑ x, if D < G.degree x then (G.degree x : ℝ) else 0

private lemma variance_eq (m : ℝ) : variance G m = moment G - 2*m*mass G + n*m^2 := by
  calc
    _ = ∑ x, ((G.degree x : ℝ)^2 - 2*m*G.degree x + m^2) :=
      sum_congr rfl fun x _ => by ring
    _ = _ := by simp [sum_add_distrib,sum_sub_distrib, ← mul_sum,mass,moment]

private lemma moment_upper : moment G ≤ (n : ℝ)^2 + excess G + mass G := by
  unfold moment mass; exact_mod_cast degree_sq_le G

private lemma defect_upper : (badMass G : ℝ) + moment G ≤ (n : ℝ)^2 + 4*excess G + 2*mass G := by
  unfold moment mass; exact_mod_cast badMass_add_degree_sq_le G

private lemma mass_trim (D : ℕ) : mass G ≤ mass (trim G D) + 2*highMass G D := by
  unfold mass highMass
  have h := (Nat.cast_le (α := ℝ)).mpr (degree_sum_trim G D)
  push_cast at h
  simpa only [Nat.cast_ite, Nat.cast_zero] using h

variable {m t : ℝ}

private lemma cube_le_self (ht : 0 ≤ t) (h1 : t ≤ 1) : t^3 ≤ t := by
  have h := pow_le_one₀ (n := 2) ht h1
  nlinarith only [mul_le_mul_of_nonneg_right h ht]

/-- No upper density hypothesis is needed here: the coefficient of the
first moment in the centered-square upper bound is `1-2*m ≤ 0`. -/
private lemma variance_bound (hn : (n : ℝ) = m^2) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hsize : 1 ≤ t^3*m) (he : (1-t^3)*m^3 ≤ mass G) (hx : (excess G : ℝ) ≤ t^3*m^4) :
    variance G m ≤ 4*t^3*m^4 := by
  have hM := moment_upper G
  rw [hn] at hM
  rw [variance_eq,hn]
  have hm0 : 0 ≤ m := by linarith
  have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*m-1 by linarith)
  have hs := mul_le_mul_of_nonneg_right hsize (pow_nonneg hm0 3)
  nlinarith only [hM,hx,hp,hs,mul_nonneg (pow_nonneg ht 3) (pow_nonneg hm0 3)]

/-- Each unit of degree at a high vertex costs at least `t²*m/2` in variance. -/
private lemma high_point {a : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (ha : (1+t)*m ≤ a) : t^2*m*a ≤ 2*(a-m)^2 := by
  have hd : t*m ≤ a-m := by linarith
  have hd0 : 0 ≤ a-m := (mul_nonneg ht hm).trans hd
  have h2 : t^2*m ≤ a-m := le_trans (by nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg ht hm)] : t^2*m ≤ t*m) hd
  nlinarith only [pow_le_pow_left₀ (mul_nonneg ht hm) hd 2, mul_le_mul_of_nonneg_right h2 hd0]

private lemma high_cost {D : ℕ} (hm : 0 ≤ m) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (hD : (1+t)*m ≤ D) : t^2*m*highMass G D ≤ 2*variance G m := by
  unfold highMass variance; rw [mul_sum, mul_sum]; apply sum_le_sum; intro x _
  by_cases hd : D < G.degree x
  · rw [if_pos hd]; exact high_point hm ht h1 (hD.trans (by exact_mod_cast hd.le))
  · rw [if_neg hd,mul_zero]; positivity

/-- The lower first moment after trimming and the centered-square inequality
recover missing pairs. Excess is monotone under edge deletion. -/
private lemma trimmed_defect (hn : (n : ℝ) = m^2) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (h1 : t ≤ 1) (hsize : 1 ≤ t*m) (he : (1-17*t)*m^3 ≤ mass G)
    (hx : (excess G : ℝ) ≤ t^3*m^4) : (badMass G : ℝ) ≤ 40*t*m^4 := by
  have hm0 : 0 ≤ m := by linarith
  have hM := defect_upper G
  rw [hn] at hM
  have hv : 0 ≤ variance G m := sum_nonneg fun x _ => sq_nonneg _
  rw [variance_eq,hn] at hv
  have h3 := mul_le_mul_of_nonneg_right (cube_le_self ht h1) (pow_nonneg hm0 4)
  have hs := mul_le_mul_of_nonneg_right hsize (pow_nonneg hm0 3)
  have hp := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*m-2 by linarith)
  nlinarith only [hM,hv,h3,hs,hx,hp,mul_nonneg ht (pow_nonneg hm0 3)]

/-- Finite trimming lemma, keeping `Fin n` as the label set. The degree
threshold is the ceiling of `(1+t)m`. Its rounding error is at most `t*m`.
The conclusion records the degree, retained density, and pair-mass budgets. -/
theorem regularize (hn : (n : ℝ) = m^2) (hm : 0 ≤ m) (ht : 0 < t) (h1 : t ≤ 1)
    (hsize : 1 ≤ t^3*m) (he : (1-t^3)*m^3 ≤ mass G) (hx : (excess G : ℝ) ≤ t^3*m^4) :
    ∃ (H : SimpleGraph (Fin n)) (D : ℕ), H ≤ G ∧ (∀ x, H.degree x ≤ D) ∧
      m ≤ D ∧ (D : ℝ) ≤ (1+2*t)*m ∧ (1-17*t)*m^3 ≤ mass H ∧
      (badMass H : ℝ) ≤ 40*t*m^4 := by
  let D := ⌈(1+t)*m⌉₊
  have hD : (1+t)*m ≤ D := Nat.le_ceil _
  have h3 := cube_le_self ht.le h1
  have htm : 1 ≤ t*m := hsize.trans (mul_le_mul_of_nonneg_right h3 hm)
  have hm1 : 1 ≤ m := htm.trans (by simpa using mul_le_mul_of_nonneg_right h1 hm)
  have hmp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hm1
  have hvar := variance_bound G hn hm1 ht.le hsize he hx
  have hh : highMass G D ≤ 8*t*m^3 := by
    apply le_of_mul_le_mul_left (a := t^2*m) _ (by positivity)
    calc t^2*m*highMass G D ≤ 2*variance G m := high_cost G hm ht.le h1 hD
         _ ≤ 2*(4*t^3*m^4) := by linarith only [hvar]
         _ = _ := by ring
  have hev : (1-17*t)*m^3 ≤ mass (trim G D) := by
    nlinarith only [he, hh, mass_trim G D, mul_le_mul_of_nonneg_right h3 (pow_nonneg hm 3)]
  have hx' : (excess (trim G D) : ℝ) ≤ t^3*m^4 := by
    apply le_trans _ hx; exact_mod_cast excess_mono G (trim_le G D)
  refine ⟨trim G D,D,trim_le G D,degree_trim_le G D,?_,?_,hev,
    trimmed_defect _ hn hm1 ht.le h1 htm hev hx'⟩
  · apply le_trans _ hD; nlinarith only [mul_nonneg ht.le hm]
  · have hround : (D : ℝ) < (1+t)*m+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hround,htm]

end
end NonFano.Geo.Analytic
