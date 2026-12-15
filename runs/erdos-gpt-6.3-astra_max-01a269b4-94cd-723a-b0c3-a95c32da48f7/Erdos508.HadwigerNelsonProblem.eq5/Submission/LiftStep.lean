import Submission.Prediction

/-!
# Lifting small angular observations through the Gaussian rotation

We measure a pair of angles in the Euclidean norm so that the rotation
preserves the bound. The unscaled observation distinguishes the correct
fifth roots at any subdivision with denominator prime to five.
-/

open Complex (I)
noncomputable section
namespace HN.Harm

/-- The observations have angle lifts of squared Euclidean length at most `r²`. -/
def Tight (z : A) (χ : X) (r : ℝ) : Prop :=
  ∃ a b : ℝ, a ^ 2 + b ^ 2 ≤ r ^ 2 ∧
    ev z χ = Complex.exp (a * I) ∧ ev (ii * z) χ = Complex.exp (b * I)

private lemma ev_arg (z : A) (χ : X) :
    ev z χ = Complex.exp ((ev z χ).arg * I) := by
  simpa only [ev_norm, Complex.ofReal_one, one_mul] using
    (Complex.norm_mul_exp_arg_mul_I (ev z χ)).symm

/-- Principal arguments give small lifts uniformly for observations near `(1, 1)`. -/
lemma tight_small (z : A) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ : X, dist (obs z χ) (1, 1) < δ → Tight z χ r := by
  have hc := Complex.continuousAt_arg Complex.one_mem_slitPlane
  have h₁ : ContinuousAt (fun p : Obs => p.1.arg) (1, 1) := hc.comp_of_eq continuousAt_fst rfl
  have h₂ : ContinuousAt (fun p : Obs => p.2.arg) (1, 1) := hc.comp_of_eq continuousAt_snd rfl
  have h : ContinuousAt (fun p : Obs => p.1.arg ^ 2 + p.2.arg ^ 2) (1, 1) :=
    (h₁.pow 2).add (h₂.pow 2)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (h.tendsto.eventually_lt_const (u := r ^ 2) (by simpa using pow_pos hr 2))
  exact ⟨δ, hδ, fun χ hχ => ⟨_, _, (hsmall hχ).le, ev_arg z χ, ev_arg (ii * z) χ⟩⟩

private lemma angle_dist (a : ℝ) : dist (Complex.exp (a * I)) 1 ≤ |a| := by
  rw [dist_eq_norm, mul_comm (a : ℂ), ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma Tight.dist_le {z : A} {χ : X} {r : ℝ} (h : Tight z χ r) (hr : 0 ≤ r) :
    dist (obs z χ) (1, 1) ≤ r := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  simp only [obs, Prod.dist_eq, ha, hb, max_le_iff]
  have ha' : a ^ 2 ≤ r ^ 2 := (le_add_of_nonneg_right (sq_nonneg b)).trans hab
  have hb' : b ^ 2 ≤ r ^ 2 := (le_add_of_nonneg_left (sq_nonneg a)).trans hab
  exact ⟨(angle_dist a).trans (abs_le_of_sq_le_sq ha' hr),
    (angle_dist b).trans (abs_le_of_sq_le_sq hb' hr)⟩

private lemma ev_nat_mul (n : ℕ) (z : A) (χ : X) :
    ev ((n : A) * z) χ = ev z χ ^ n := by
  rw [← nsmul_eq_mul, ev_nsmul]

private lemma angle_pow (n : ℕ) (a : ℝ) :
    Complex.exp (a * I) ^ n = Complex.exp (((n * a : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

lemma Tight.scale {z : A} {χ : X} {r : ℝ} (h : Tight z χ r) (d : ℕ) :
    Tight ((d : A) * z) χ (d * r) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  refine ⟨d * a, d * b, ?_, ?_, ?_⟩
  · simpa only [mul_pow, ← mul_add] using mul_le_mul_of_nonneg_left hab (sq_nonneg (d : ℝ))
  · rw [ev_nat_mul, ha, angle_pow]
  · rw [mul_left_comm ii, ev_nat_mul, hb, angle_pow]

/-- A fifth root this close to `1` has all its first five powers in the open
right half-plane. Thus their sum cannot vanish. -/
private lemma close_fifth_root {w : ℂ} (hw : w ^ 5 = 1) (hclose : ‖w - 1‖ ≤ 1 / 5) :
    w = 1 := by
  have hw₁ := Complex.norm_eq_one_of_pow_eq_one hw (by norm_num)
  rw [norm_sub_rev] at hclose
  have hpow (n : ℕ) : ‖1 - w ^ n‖ ≤ n * (1 / 5 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (norm_sub_mul_le' hw₁.le).trans (add_le_add ih hclose)
  have hpos : 0 < (∑ n ∈ Finset.range 5, w ^ n).re := by
    rw [Complex.re_sum]
    refine Finset.sum_pos ?_ (Finset.nonempty_range_iff.mpr (by norm_num))
    intro n hn
    have hn' : (n : ℝ) < 5 := by exact_mod_cast Finset.mem_range.mp hn
    have hle := (Complex.re_le_norm (1 - w ^ n)).trans (hpow n)
    rw [Complex.sub_re, Complex.one_re] at hle
    linarith only [hn', hle]
  by_contra hne
  simp [geom_sum_eq hne, hw] at hpos

/-- Two fifth roots agree if their `d`-th powers are both close to `1`:
first rule out a nontrivial quotient at scale `d`, then use coprimality. -/
private lemma eq_of_fifths (d : Den) {u v : ℂ} (hv : ‖v‖ = 1) (h : u ^ 5 = v ^ 5)
    (hu : dist (u ^ d.val) 1 < 1 / 100) (hv' : dist (v ^ d.val) 1 ≤ 1 / 100) :
    u = v := by
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have h5 : (u / v) ^ 5 = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hv₀)]
  have hd : (u / v) ^ d.val = 1 := by
    apply close_fifth_root
    · rw [pow_right_comm, h5, one_pow]
    · rw [div_pow, div_sub_one (pow_ne_zero _ hv₀), norm_div, norm_pow, hv, one_pow,
        div_one, ← dist_eq_norm]
      exact (dist_triangle_right _ _ 1).trans ((add_le_add hu.le hv').trans (by norm_num))
  apply (div_eq_one_iff_eq hv₀).mp
  exact orderOf_eq_one_iff.mp <|
    (d.property.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hd)).eq_one_of_dvd
      (orderOf_dvd_of_pow_eq_one h5)

private lemma pick_angle {w : A} {χ : X} {a r : ℝ} (d : Den) (hr : 0 < r)
    (hr' : r ≤ 1 / 100) (ha : a ^ 2 ≤ (r / (d.val : ℝ)) ^ 2)
    (h5 : ev (w / (d.val : A)) χ ^ 5 = Complex.exp (a * I) ^ 5)
    (hn : dist (ev w χ) 1 < 1 / 100) :
    ev (w / (d.val : A)) χ = Complex.exp (a * I) := by
  apply eq_of_fifths d (Complex.norm_exp_ofReal_mul_I a) h5
  · rwa [← ev_nat_mul, mul_div_cancel₀ _ (den_ne d)]
  · have hd : (d.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp (den_ne d))
    rw [angle_pow]
    refine (angle_dist _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq ha (by positivity))
      (Nat.cast_nonneg d.val)).trans ?_
    rwa [mul_div_cancel₀ _ hd]

/-- Multiplication by `5 * rho` is an integral combination of the two directions. -/
private lemma rotated_fifth {u : A} {χ : X} {a b : ℝ}
    (ha : ev u χ = Complex.exp (a * I)) (hb : ev (ii * u) χ = Complex.exp (b * I)) :
    ev (rho * u) χ ^ 5 = Complex.exp ((((3 * a + 4 * b) / 5 : ℝ) : ℂ) * I) ^ 5 := by
  have hlin : ((5 : ℕ) : A) * (rho * u) = ((3 : ℕ) : A) * u + ((4 : ℕ) : A) * (ii * u) := by
    push_cast
    rw [← mul_assoc, rho_mul, add_mul, mul_assoc]
  rw [← ev_nat_mul, hlin, ev_add, ev_nat_mul, ev_nat_mul, ha, hb]
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Propagate the angular bound at scale `1/d` using only the next unscaled observation. -/
lemma tight_step {z : A} {χ : X} {r : ℝ} (d : Den) (hr : 0 < r) (hr' : r ≤ 1 / 100)
    (h : Tight (z / (d.val : A)) χ (r / (d.val : ℝ)))
    (hn : dist (obs (rho * z) χ) (1, 1) < (1 / 100 : ℝ)) :
    Tight (rho * z / (d.val : A)) χ (r / (d.val : ℝ)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  let x := (3 * a + 4 * b) / 5
  let y := (3 * b + 4 * (-a)) / 5
  have hxy : x ^ 2 + y ^ 2 ≤ (r / (d.val : ℝ)) ^ 2 := by
    calc
      _ = a ^ 2 + b ^ 2 := by dsimp [x, y]; ring
      _ ≤ _ := hab
  simp only [obs, Prod.dist_eq, max_lt_iff] at hn
  refine ⟨x, y, hxy, ?_, ?_⟩
  · refine pick_angle d hr hr' ((le_add_of_nonneg_right (sq_nonneg y)).trans hxy) ?_ hn.1
    rw [mul_div_assoc]
    exact rotated_fifth ha hb
  · rw [← mul_div_assoc ii]
    refine pick_angle d hr hr' ((le_add_of_nonneg_left (sq_nonneg x)).trans hxy) ?_ hn.2
    have hneg : ev (ii * (ii * (z / (d.val : A)))) χ = Complex.exp (((-a : ℝ) : ℂ) * I) := by
      rw [← mul_assoc, ii_mul, neg_one_mul, ev_neg, ha, ← Complex.exp_conj]
      simp
    rw [mul_left_comm ii rho z, mul_div_assoc, mul_div_assoc]
    exact rotated_fifth hb hneg

end HN.Harm
