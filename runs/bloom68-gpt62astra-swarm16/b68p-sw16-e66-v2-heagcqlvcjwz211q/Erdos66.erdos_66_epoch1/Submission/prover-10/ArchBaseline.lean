import FormalConjecturesUtil

/-! # The archimedean density for a logarithmic representation function

The normalized central binomial coefficients are positive, have size
`(n+1) ^ (-1/2)`, and have identically one Cauchy square. This lets us obtain
the scale and the constant for slowly logarithmically weighted coefficients
without invoking an improper Riemann-sum theorem.
-/

namespace Erdos66.Arch

open Filter Finset
open scoped Topology BigOperators

/-- The coefficients of `(1-X)^(-1/2)`. -/
noncomputable def arc (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

@[simp] theorem arc_zero : arc 0 = 1 := by simp [arc]

theorem arc_pos (n : ℕ) : 0 < arc n := by
  unfold arc
  have hc : 0 < n.centralBinom := Nat.centralBinom_pos _
  positivity

theorem arc_succ_rec (n : ℕ) : ((n : ℝ) + 1) * arc (n+1) = ((n : ℝ) + 1/2) * arc n := by
  have h : ((n:ℝ)+1) * ((n+1).centralBinom : ℝ) = 2 * (2*(n:ℝ)+1) * n.centralBinom :=
    mod_cast Nat.succ_mul_centralBinom_succ n
  unfold arc
  rw [pow_succ]
  field_simp
  linear_combination 2*h

theorem arc_succ (n : ℕ) : arc (n+1) = ((n:ℝ) + 1/2)/((n:ℝ)+1) * arc n := by
  apply (mul_right_inj' (by positivity : ((n:ℝ)+1) ≠ 0)).1
  rw [arc_succ_rec]
  field_simp

theorem arc_antitone : Antitone arc := by
  apply antitone_nat_of_succ_le
  intro n
  rw [arc_succ]
  conv_rhs => rw [← one_mul (arc n)]
  apply mul_le_mul_of_nonneg_right _ (arc_pos n).le
  exact (div_le_one (by positivity : (0:ℝ) < n+1)).2 (by linarith)

/-- Upper Wallis-type bound, in a form not involving irrational powers. -/
theorem arc_sq_mul_le_one (n : ℕ) : arc n ^ 2 * ((n:ℝ)+1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [arc_succ, Nat.cast_succ]
    calc
      _ ≤ arc n ^ 2 * ((n:ℝ)+1) := by
        have h : ((n:ℝ)+1/2)^2 * (n+1+1) ≤ (n+1:ℝ)^3 := by nlinarith [show (0:ℝ) ≤ n by positivity]
        have hn : (0:ℝ) ≤ n := by positivity
        field_simp
        nlinarith [mul_nonneg (sq_nonneg (arc n)) (sub_nonneg.mpr h)]
      _ ≤ 1 := ih

theorem arc_mul_sqrt_le_one (n : ℕ) : arc n * Real.sqrt (n+1:ℝ) ≤ 1 := by
  have h := arc_sq_mul_le_one n
  have h2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n+1)
  nlinarith [show (arc n * Real.sqrt (n+1:ℝ))^2 = arc n ^2 * ((n:ℝ)+1) by rw [mul_pow,h2],
    sq_nonneg (arc n * Real.sqrt (n+1:ℝ)-1)]

theorem arc_partial_sum (n : ℕ) : ∑ i ∈ range (n+1), arc i = (2*(n:ℝ)+1)*arc n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    linarith [arc_succ_rec n]

private theorem weighted_interchange (n : ℕ) :
    ∑ z ∈ antidiagonal n, (z.1:ℝ)*arc z.1 * arc z.2 =
      ∑ z ∈ antidiagonal n, (z.2:ℝ)*arc z.1*arc z.2 := by
  rw [← Finset.Nat.sum_antidiagonal_swap (f:=fun z : ℕ × ℕ => (z.1:ℝ)*arc z.1*arc z.2)]
  apply sum_congr rfl; intro z hz; simp [mul_assoc, mul_left_comm, mul_comm]

private theorem weighted_twice (n : ℕ) :
    (n : ℝ) * (∑ z ∈ antidiagonal n, arc z.1 * arc z.2) =
    2 * (∑ z ∈ antidiagonal n, (z.1:ℝ) * arc z.1 * arc z.2) := by
  rw [two_mul, weighted_interchange n] -- commute the two equal summands
  conv_rhs => lhs; rw [← weighted_interchange n]
  rw [mul_sum, ←sum_add_distrib]
  apply sum_congr rfl; intro z hz
  have hn : z.1 + z.2 = n := mem_antidiagonal.mp hz
  rw [← hn, Nat.cast_add]; ring

/-- Exact identity for the Cauchy square of the unweighted coefficients. -/
theorem arc_conv (n : ℕ) : ∑ z ∈ antidiagonal n, arc z.1 * arc z.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := weighted_twice (n+1)
    rw [Finset.Nat.sum_antidiagonal_succ (f:=fun z : ℕ × ℕ ↦ (z.1:ℝ)*arc z.1*arc z.2)] at h
    simp only [Nat.cast_zero, Nat.cast_succ,
      zero_mul, zero_add, arc_succ_rec] at h
    have h' := weighted_twice n
    have hsum : ∑ p ∈ antidiagonal n, ((p.1:ℝ) + 1 / 2) * arc p.1 * arc p.2 =
        ∑ p ∈ antidiagonal n, (p.1:ℝ) * arc p.1 * arc p.2 +
          (1/2) * ∑ p ∈ antidiagonal n, arc p.1 * arc p.2 := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro _ _; ring
    rw [hsum, ih] at h
    rw [ih] at h'
    nlinarith [show (0:ℝ) ≤ n by positivity]

/-- A reverse Wallis-type bound, valid away from the zeroth coefficient. -/
theorem one_le_four_mul_arc_sq {n : ℕ} (hn : 0 < n) : 1 ≤ 4 * n * arc n ^ 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => norm_num [arc,Nat.centralBinom,Nat.choose]
  | succ k ih =>
    clear hn
    have h : (k.succ:ℝ) * ((k.succ:ℝ)+1)^2 ≤ ((k.succ:ℝ)+1)*((k.succ:ℝ)+1/2)^2 := by
      nlinarith [show (0:ℝ) ≤ k.succ by positivity]
    calc
      _ ≤ 4 * k.succ * arc k.succ ^ 2 := ih (by omega)
      _ ≤ _ := by
        rw [arc_succ k.succ, Nat.cast_succ k.succ]
        field_simp
        nlinarith [mul_nonneg (sq_nonneg (arc k.succ)) (sub_nonneg.mpr h)]

theorem scaled_arc_mono : Monotone (fun n : ℕ ↦ (n:ℝ) * arc n) := by
  apply monotone_nat_of_le_succ; intro n
  simp only [Nat.cast_succ,arc_succ_rec]
  nlinarith [arc_pos n]

theorem arc_le_rescale {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    arc m ≤ ((n:ℝ)/m) * arc n := by
  have h := scaled_arc_mono hmn
  change (m:ℝ) * arc m ≤ n * arc n at h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rwa [div_mul_eq_mul_div, le_div_iff₀ hm', mul_comm (arc m)]

/-- Weight carried by the initial part of an antidiagonal. -/
noncomputable def endpointMass (n m : ℕ) : ℝ := ∑ i ∈ range (m+1), arc i * arc (n-i)

theorem endpointMass_nonneg (n m : ℕ) : 0 ≤ endpointMass n m :=
  sum_nonneg (fun _ _ ↦ mul_nonneg (arc_pos _).le (arc_pos _).le)

theorem endpointMass_le (n m : ℕ) : endpointMass n m ≤
    (2 * (m:ℝ) + 1) * arc m * arc (n-m) := by
  rw [←arc_partial_sum, sum_mul]
  apply sum_le_sum; intro i hi
  apply mul_le_mul_of_nonneg_left _ (arc_pos _).le
  apply arc_antitone
  have hi' := mem_range.mp hi
  omega

theorem endpointMass_mul_sqrt_le (n m : ℕ) :
    endpointMass n m * Real.sqrt ((n-m:ℕ)+1:ℝ) ≤ 2 * Real.sqrt (m+1:ℝ) := by
  calc
    _ ≤ (2 * (m:ℝ) + 1) * arc m * arc (n-m) * Real.sqrt _ := by
      exact mul_le_mul_of_nonneg_right (endpointMass_le n m) (Real.sqrt_nonneg _)
    _ = (2 * (m:ℝ) + 1) * arc m * (arc (n-m) * Real.sqrt ((n-m:ℕ)+1:ℝ)) := by ring
    _ ≤ (2 * (m:ℝ) + 1) * arc m * 1 := by
      apply mul_le_mul_of_nonneg_left (arc_mul_sqrt_le_one _) (by positivity [arc_pos m])
    _ ≤ (2 * ((m:ℝ) + 1)) * arc m := by nlinarith [arc_pos m]
    _ = 2 * Real.sqrt ((m:ℝ)+1) * (arc m * Real.sqrt ((m:ℝ)+1)) := by
      linear_combination -2 * arc m * Real.sq_sqrt (by positivity : (0:ℝ) ≤ m+1)
    _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg (m+1:ℝ)) (sub_nonneg.mpr (arc_mul_sqrt_le_one m))]

theorem endpointMass_div_le {n q : ℕ} (hq : 2 ≤ q) (hn : q ≤ n) :
    endpointMass n (n / q) ≤ 4 / Real.sqrt q := by
  let m := n / q
  have hmq : m*q ≤ n := Nat.div_mul_le_self ..
  have hm : 1 ≤ m := (Nat.one_le_div_iff (by omega : 0 < q)).2 hn
  have h2m : 2*m ≤ n := by simpa [Nat.mul_comm] using (Nat.mul_le_mul_left m hq).trans hmq
  have hmn : m ≤ n := by omega
  have he := endpointMass_mul_sqrt_le n m
  let x := endpointMass n m
  have hx : 0 ≤ x := endpointMass_nonneg ..
  have he2 : x ^ 2 * ((n:ℝ) - m + 1) ≤ 4*((m:ℝ)+1) := by
    change x * Real.sqrt ((n-m:ℕ)+1:ℝ) ≤ 2 * Real.sqrt (m+1:ℝ) at he
    have hh := pow_le_pow_left₀ (mul_nonneg hx (Real.sqrt_nonneg _)) he 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Nat.cast_sub hmn] at hh
    linarith
  have hq' : (0:ℝ) < q := by positivity
  apply (le_div_iff₀ (Real.sqrt_pos.2 hq')).2
  have hmq' : (m:ℝ) * q ≤ n := by exact_mod_cast hmq
  have h2m' : 2*(m:ℝ) ≤ n := by exact_mod_cast h2m
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  change x * Real.sqrt q ≤ 4
  have hq4 : (m+1:ℝ)*q ≤ 4*((n:ℝ)-m+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hm') hq'.le]
  have h4 : x^2*q ≤ 16 := by
    by_contra! h
    have hnm : 0 < (n:ℝ)-m+1 := by linarith [show (m:ℝ) ≤ n by exact_mod_cast hmn]
    nlinarith [mul_lt_mul_of_pos_right h hnm, mul_le_mul_of_nonneg_right he2 hq'.le]
  nlinarith [show (x*Real.sqrt q)^2 = x^2*q by rw [mul_pow,Real.sq_sqrt hq'.le],
    sq_nonneg (x * Real.sqrt q-4)]

/-- Use a smooth baseline comparable to `√(log n / n)`. -/
noncomputable def intensity (n : ℕ) : ℝ := arc n * Real.sqrt (Real.log n)

theorem intensity_nonneg (n : ℕ) : 0 ≤ intensity n := mul_nonneg (arc_pos _).le (Real.sqrt_nonneg _)

theorem intensity_sq_mul_le (n : ℕ) : intensity n ^ 2 * ((n:ℝ)+1) ≤ Real.log n := by
  unfold intensity
  rw [mul_pow,Real.sq_sqrt (Real.log_natCast_nonneg _)]
  nlinarith [mul_nonneg (Real.log_natCast_nonneg n) (sub_nonneg.mpr (arc_sq_mul_le_one n))]

theorem log_le_four_mul_intensity_sq {n : ℕ} (hn : 0 < n) : Real.log n ≤ 4*n*intensity n^2 := by
  unfold intensity
  rw [mul_pow,Real.sq_sqrt (Real.log_natCast_nonneg _)]
  nlinarith [mul_nonneg (Real.log_natCast_nonneg n) (sub_nonneg.mpr (one_le_four_mul_arc_sq hn))]

/-- The expected weighted ordered-pair count. -/
noncomputable def baseline (n : ℕ) : ℝ := ∑ z ∈ antidiagonal n, intensity z.1 * intensity z.2

theorem log_mono_nat {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

theorem baseline_le (n : ℕ) : baseline n ≤ Real.log n := by
  calc
    _ ≤ ∑ z ∈ antidiagonal n, arc z.1 * arc z.2 * Real.log n := by
      apply sum_le_sum
      intro z hz
      have h := mem_antidiagonal.mp hz
      have ha := Real.sqrt_le_sqrt (log_mono_nat (show z.1 ≤ n by omega))
      have hb := Real.sqrt_le_sqrt (log_mono_nat (show z.2 ≤ n by omega))
      unfold intensity
      rw [mul_mul_mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity [arc_pos z.1,arc_pos z.2])
      convert mul_le_mul ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) using 1
      rw [Real.mul_self_sqrt (Real.log_natCast_nonneg _)]
    _ = _ := by rw [←sum_mul,arc_conv,one_mul]

private theorem split_mass (n m : ℕ) (hm : m ≤ n) :
    ∑ z ∈ antidiagonal n, (if z.1 ≤ m then arc z.1 * arc z.2 else 0) = endpointMass n m := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ if i ≤ m then arc i * arc j else 0),
    ←sum_filter]
  unfold endpointMass
  congr 1
  ext i
  simp
  omega

private theorem split_mass_snd (n m : ℕ) (hm : m ≤ n) :
    ∑ z ∈ antidiagonal n, (if z.2 ≤ m then arc z.1 * arc z.2 else 0) = endpointMass n m := by
  rw [←Finset.Nat.sum_antidiagonal_swap]
  simpa [mul_comm] using split_mass n m hm

theorem baseline_ge {n q : ℕ} (hq : 2 ≤ q) (hn : q ≤ n) :
    (Real.log n - Real.log q) * (1 - 8 / Real.sqrt q) ≤ baseline n := by
  let L := Real.log n - Real.log q
  let m := n / q
  have hm : m ≤ n := Nat.div_le_self ..
  have hL : 0 ≤ L := sub_nonneg.mpr (log_mono_nat hn)
  have hq' : 0 < (q:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLm (i : ℕ) (hi : m < i) : L ≤ Real.log i := by
    have h : n < i*q := Nat.lt_mul_of_div_lt hi (by omega)
    have hnq : (n:ℝ) / q ≤ i := (div_le_iff₀ hq').2 (by exact_mod_cast h.le)
    simpa [L,Real.log_div hn'.ne' hq'.ne'] using Real.log_le_log (div_pos hn' hq') hnq
  let a (z : ℕ×ℕ) := arc z.1 * arc z.2
  have hcomp (z : ℕ×ℕ) : L * a z ≤ intensity z.1 * intensity z.2 + L *
      ((if z.1 ≤ m then a z else 0) + (if z.2 ≤ m then a z else 0)) := by
    have hz₀ : 0 ≤ a z := mul_nonneg (arc_pos _).le (arc_pos _).le
    have hz₁ : 0 ≤ intensity z.1 * intensity z.2 := mul_nonneg (intensity_nonneg _) (intensity_nonneg _)
    by_cases hi : z.1 ≤ m
    · rw [if_pos hi]; split_ifs <;> nlinarith [mul_nonneg hL hz₀]
    rw [if_neg hi, zero_add]
    by_cases hj : z.2 ≤ m
    · rw [if_pos hj]; linarith
    rw [if_neg hj, mul_zero,add_zero]
    change L * (arc z.1 * arc z.2) ≤ _
    rw [mul_comm L, intensity, intensity, mul_mul_mul_comm]
    apply mul_le_mul_of_nonneg_left _ hz₀
    have h := mul_le_mul (Real.sqrt_le_sqrt (hLm _ (lt_of_not_ge hi)))
      (Real.sqrt_le_sqrt (hLm _ (lt_of_not_ge hj))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simpa [Real.mul_self_sqrt hL] using h
  have hsum := sum_le_sum (fun z (_ : z ∈ antidiagonal n) ↦ hcomp z)
  simp only [sum_add_distrib, ←mul_sum] at hsum
  dsimp only [a] at hsum
  rw [arc_conv, mul_one, split_mass n m hm,split_mass_snd n m hm] at hsum
  have he := endpointMass_div_le hq hn
  change endpointMass n m ≤ 4/Real.sqrt q at he
  change L * (1 - 8 / Real.sqrt q) ≤ baseline n
  unfold baseline
  have he' : 2 * endpointMass n m ≤ 8 / Real.sqrt q := by linarith [show 8 / Real.sqrt q = 2*(4 / Real.sqrt q) by ring]
  linarith [mul_le_mul_of_nonneg_left he' hL]

/-- The slowly logarithmically tilted central-binomial kernel has asymptotic
ordered-pair count `log n`, with leading coefficient exactly one. -/
theorem baseline_asymp : Tendsto (fun n : ℕ ↦ baseline n / Real.log n) atTop (𝓝 1) := by
  have log_inf : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have sqrt_inf : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_order.2
  constructor
  · intro c hc
    have hs := tendsto_order.1 (sqrt_inf.const_div_atTop 8)
    obtain ⟨q,hq,hqc⟩ := ((eventually_ge_atTop 2).and (hs.2 (1-c) (sub_pos.mpr hc))).exists
    let C := 1 - 8/Real.sqrt q
    have hcC : c < C := by dsimp [C]; linarith
    have hn := ((tendsto_const_nhds (x:= (1:ℝ))).sub (log_inf.const_div_atTop (Real.log q))).mul_const C
    simp only [sub_zero, one_mul] at hn
    have hgt : ∀ᶠ n : ℕ in atTop, c < (1 - Real.log q / Real.log n) * C :=
      (tendsto_order.1 hn).1 _ hcC
    filter_upwards [hgt, eventually_ge_atTop q] with n hv hn
    apply hv.trans_le
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [le_div_iff₀ hl]
    convert! baseline_ge hq hn using 1
    dsimp [C]; field_simp
  · intro c hc
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (div_le_one (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).2 (baseline_le n) |>.trans_lt hc

end Erdos66.Arch
