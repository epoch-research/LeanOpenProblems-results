import FormalConjecturesUtil

/-!
# Numerical scales for owned-spoke reservoirs

This file contains only arithmetic estimates for the doubly-exponential scales
used in the owned-spoke construction. No graph decomposition theorem is assumed.
-/

namespace OwnedSpokeScales

noncomputable section

/-- The exponent defining the original degree bins. -/
def exponent (j : ℕ) : ℕ := 2 ^ (j + 20)

/-- The upper degree bound in bin `j`. -/
def degreeBound (j : ℕ) : ℕ := 2 ^ exponent j

/-- The probability of retaining a terminal in pool `j`. -/
def density (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 ^ (j + 17))

/-- The basic owned-bank reserve. -/
def reserve (j : ℕ) : ℕ := 2 ^ (2 ^ (j + 18))

/-- The small-degree threshold in comparable-bin graphs. -/
def threshold (j : ℕ) : ℕ := 2 ^ (2 ^ (j + 10))

lemma two_pow_shift_succ (j c : ℕ) :
    2 ^ (j + 1 + c) = 2 ^ (j + c) * 2 := by
  rw [show j + 1 + c = (j + c) + 1 by omega, Nat.pow_succ]

@[simp] theorem exponent_succ (j : ℕ) : exponent (j + 1) = exponent j * 2 := by
  exact two_pow_shift_succ j 20

@[simp] theorem degreeBound_succ (j : ℕ) :
    degreeBound (j + 1) = degreeBound j ^ 2 := by
  simp only [degreeBound, exponent_succ, pow_mul]

@[simp] theorem density_succ (j : ℕ) : density (j + 1) = density j ^ 2 := by
  simp only [density, two_pow_shift_succ, pow_mul]

@[simp] theorem reserve_succ (j : ℕ) : reserve (j + 1) = reserve j ^ 2 := by
  simp only [reserve, two_pow_shift_succ, pow_mul]

@[simp] theorem threshold_succ (j : ℕ) : threshold (j + 1) = threshold j ^ 2 := by
  simp only [threshold, two_pow_shift_succ, pow_mul]

theorem density_pos (j : ℕ) : 0 < density j := by
  exact pow_pos (by norm_num) _

theorem density_nonneg (j : ℕ) : 0 ≤ density j := (density_pos j).le

theorem density_le_one (j : ℕ) : density j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- A useful estimate without evaluating any of the huge degree-bin bounds. -/
lemma half_pow_mul_two_pow_le_half {a b : ℕ} (hab : b + 1 ≤ a) :
    (1 / 2 : ℝ) ^ a * 2 ^ b ≤ 1 / 2 := by
  calc
    (1 / 2 : ℝ) ^ a * 2 ^ b ≤ (1 / 2 : ℝ) ^ (b + 1) * 2 ^ b :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) (by positivity)
    _ = 1 / 2 := by
      rw [pow_succ]
      calc
        (1 / 2 : ℝ) ^ b * (1 / 2) * 2 ^ b =
            ((1 / 2 : ℝ) ^ b * 2 ^ b) * (1 / 2) := by ring
        _ = 1 / 2 := by rw [← mul_pow]; norm_num

/-- The elementary geometric-tail estimate used by all pool costs. -/
theorem sum_range_le_two_mul_of_halving (f : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ f j) (hstep : ∀ j, f (j + 1) ≤ f j / 2) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j ≤ 2 * f 0 := by
  have h : ∀ N, (∑ j ∈ Finset.range N, f j) + 2 * f N ≤ 2 * f 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        have hs := hstep N
        linarith
  have hh := h N
  have hp := hpos N
  linarith

theorem sum_finset_le_two_mul_of_halving (f : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ f j) (hstep : ∀ j, f (j + 1) ≤ f j / 2)
    (I : Finset ℕ) : ∑ j ∈ I, f j ≤ 2 * f 0 := by
  obtain ⟨N, hN⟩ := I.exists_nat_subset_range
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN (fun i _ _ => hpos i)).trans
    (sum_range_le_two_mul_of_halving f hpos hstep N)

theorem square_sequence_le_half (f : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ f j) (hstep : ∀ j, f (j + 1) = (f j) ^ 2)
    (hzero : f 0 ≤ 1 / 2) (j : ℕ) : f j ≤ 1 / 2 := by
  induction j with
  | zero => exact hzero
  | succ j ih =>
      rw [hstep]
      have hp := hpos j
      nlinarith

theorem sum_finset_le_one_of_squaring (f : ℕ → ℝ)
    (hpos : ∀ j, 0 ≤ f j) (hstep : ∀ j, f (j + 1) = (f j) ^ 2)
    (hzero : f 0 ≤ 1 / 2) (I : Finset ℕ) : ∑ j ∈ I, f j ≤ 1 := by
  have hhalf : ∀ j, f (j + 1) ≤ f j / 2 := by
    intro j
    rw [hstep]
    have hj := square_sequence_le_half f hpos hstep hzero j
    have hp := hpos j
    nlinarith
  have hsum := sum_finset_le_two_mul_of_halving f hpos hhalf I
  linarith

/-- Expected comparable-token weight of one pool vertex. -/
def comparableWeight (j : ℕ) : ℝ := density j * (threshold j : ℝ) ^ 2

/-- Expected far-token weight, reindexed so that its pool has index `j + 6`. -/
def farWeight (j : ℕ) : ℝ := density (j + 6) * (degreeBound j : ℝ) ^ 2

/-- Expected reverse-profile weight of one pool vertex. -/
def profileWeight (j : ℕ) : ℝ := density j * (2 * (exponent j : ℝ) + 1) ^ 2

theorem comparableWeight_nonneg (j : ℕ) : 0 ≤ comparableWeight j := by
  exact mul_nonneg (density_nonneg j) (sq_nonneg _)

theorem comparableWeight_succ (j : ℕ) :
    comparableWeight (j + 1) = comparableWeight j ^ 2 := by
  simp only [comparableWeight, density_succ, threshold_succ, Nat.cast_pow]
  ring

theorem comparableWeight_le_half (j : ℕ) : comparableWeight j ≤ 1 / 2 := by
  unfold comparableWeight density threshold
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  apply half_pow_mul_two_pow_le_half
  have he : 2 ^ (j + 17) = 2 ^ (j + 10) * 128 := by
    calc
      2 ^ (j + 17) = 2 ^ ((j + 10) + 7) := by rfl
      _ = 2 ^ (j + 10) * 2 ^ 7 := Nat.pow_add _ _ _
      _ = 2 ^ (j + 10) * 128 := by norm_num
  rw [he]
  have hp : 0 < 2 ^ (j + 10) := Nat.pow_pos (by decide)
  omega

theorem sum_comparableWeight_le_one (I : Finset ℕ) :
    ∑ j ∈ I, comparableWeight j ≤ 1 :=
  sum_finset_le_one_of_squaring comparableWeight comparableWeight_nonneg
    comparableWeight_succ (comparableWeight_le_half 0) I

theorem farWeight_nonneg (j : ℕ) : 0 ≤ farWeight j := by
  exact mul_nonneg (density_nonneg _) (sq_nonneg _)

theorem farWeight_succ (j : ℕ) : farWeight (j + 1) = farWeight j ^ 2 := by
  simp only [farWeight, show j + 1 + 6 = (j + 6) + 1 by omega,
    density_succ, degreeBound_succ, Nat.cast_pow]
  ring

theorem farWeight_le_half (j : ℕ) : farWeight j ≤ 1 / 2 := by
  unfold farWeight density degreeBound exponent
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  apply half_pow_mul_two_pow_le_half
  have he : 2 ^ (j + 6 + 17) = 2 ^ (j + 20) * 8 := by
    calc
      2 ^ (j + 6 + 17) = 2 ^ ((j + 20) + 3) := by rfl
      _ = 2 ^ (j + 20) * 2 ^ 3 := Nat.pow_add _ _ _
      _ = 2 ^ (j + 20) * 8 := by norm_num
  rw [he]
  have hp : 0 < 2 ^ (j + 20) := Nat.pow_pos (by decide)
  omega

theorem sum_farWeight_le_one (I : Finset ℕ) : ∑ j ∈ I, farWeight j ≤ 1 :=
  sum_finset_le_one_of_squaring farWeight farWeight_nonneg
    farWeight_succ (farWeight_le_half 0) I

theorem density_le_eighth (j : ℕ) : density j ≤ 1 / 8 := by
  have he : 3 ≤ 2 ^ (j + 17) := by
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ j + 17 by omega)
    norm_num at hh
    omega
  calc
    density j ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) he
    _ = 1 / 8 := by norm_num

theorem profileWeight_nonneg (j : ℕ) : 0 ≤ profileWeight j := by
  exact mul_nonneg (density_nonneg _) (sq_nonneg _)

theorem profileWeight_halves (j : ℕ) : profileWeight (j + 1) ≤ profileWeight j / 2 := by
  have hsq : (2 * (exponent (j + 1) : ℝ) + 1) ^ 2 ≤
      4 * (2 * (exponent j : ℝ) + 1) ^ 2 := by
    rw [exponent_succ, Nat.cast_mul, Nat.cast_ofNat]
    have he : 0 ≤ (exponent j : ℝ) := by positivity
    nlinarith
  have hp := density_le_eighth j
  calc
    profileWeight (j + 1) = density j ^ 2 *
        (2 * (exponent (j + 1) : ℝ) + 1) ^ 2 := by rw [profileWeight, density_succ]
    _ ≤ density j ^ 2 * (4 * (2 * (exponent j : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (4 * density j) * profileWeight j := by unfold profileWeight; ring
    _ ≤ (1 / 2) * profileWeight j :=
      mul_le_mul_of_nonneg_right (by linarith) (profileWeight_nonneg j)
    _ = profileWeight j / 2 := by ring

theorem profileWeight_zero_le_half : profileWeight 0 ≤ 1 / 2 := by
  have hf : (2 * (exponent 0 : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ 44 := by
    norm_num [exponent]
  calc
    profileWeight 0 ≤ density 0 * (2 : ℝ) ^ 44 :=
      mul_le_mul_of_nonneg_left hf (density_nonneg 0)
    _ ≤ 1 / 2 := half_pow_mul_two_pow_le_half (by norm_num)

theorem sum_profileWeight_le_one (I : Finset ℕ) : ∑ j ∈ I, profileWeight j ≤ 1 := by
  have h := sum_finset_le_two_mul_of_halving profileWeight profileWeight_nonneg
    profileWeight_halves I
  have h0 := profileWeight_zero_le_half
  linarith

/-- The numerator in the uniform lower bound for an owner's expected bank size. -/
def meanScale (j : ℕ) : ℕ := 2 ^ (3 * 2 ^ (j + 17))

lemma half_pow_mul_two_pow_add (a b : ℕ) :
    (1 / 2 : ℝ) ^ a * 2 ^ (a + b) = 2 ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

theorem exponent_eq_eight_mul (j : ℕ) : exponent j = 8 * 2 ^ (j + 17) := by
  unfold exponent
  calc
    2 ^ (j + 20) = 2 ^ ((j + 17) + 3) := by rfl
    _ = 2 ^ (j + 17) * 2 ^ 3 := Nat.pow_add _ _ _
    _ = 8 * 2 ^ (j + 17) := by norm_num; omega

theorem reserve_eq_two_pow (j : ℕ) : reserve j = 2 ^ (2 * 2 ^ (j + 17)) := by
  unfold reserve
  apply congrArg (fun n : ℕ => (2 : ℕ) ^ n)
  calc
    2 ^ (j + 18) = 2 ^ ((j + 17) + 1) := by rfl
    _ = 2 ^ (j + 17) * 2 := Nat.pow_succ _ _
    _ = 2 * 2 ^ (j + 17) := by omega

/-- The exact mean contributed by the lower boundary of the next degree bin. -/
theorem density_mul_previous (j : ℕ) :
    density (j + 1) * (degreeBound j : ℝ) = (meanScale (j + 1) : ℝ) := by
  have he : exponent j = 2 ^ (j + 1 + 17) + 3 * 2 ^ (j + 1 + 17) := by
    unfold exponent
    have hh : 2 ^ (j + 20) = 2 ^ (j + 18) * 4 := by
      calc
        2 ^ (j + 20) = 2 ^ ((j + 18) + 2) := by rfl
        _ = 2 ^ (j + 18) * 2 ^ 2 := Nat.pow_add _ _ _
        _ = 2 ^ (j + 18) * 4 := by norm_num
    rw [hh]
    change 2 ^ (j + 18) * 4 = 2 ^ (j + 18) + 3 * 2 ^ (j + 18)
    omega
  unfold density degreeBound meanScale
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, he]
  exact half_pow_mul_two_pow_add _ _

/-- Balanced orientation plus strict membership in a positive degree bin gives
    a slightly stronger mean lower bound than the factor `1/3` used in the paper argument. -/
theorem meanScale_half_le_mean {j d o : ℕ}
    (hd : degreeBound j < d) (ho : d ≤ 2 * o + 1) :
    (meanScale (j + 1) : ℝ) / 2 ≤ density (j + 1) * (o : ℝ) := by
  have ho' : degreeBound j ≤ 2 * o := by omega
  have hr : (degreeBound j : ℝ) ≤ 2 * (o : ℝ) := by exact_mod_cast ho'
  have hm := mul_le_mul_of_nonneg_left hr (density_nonneg (j + 1))
  rw [density_mul_previous] at hm
  linarith

/-- Only modest exponents are evaluated in this uniform scale estimate. -/
theorem sampling_exponent_ge_eight (j : ℕ) : 8 ≤ 2 ^ (j + 17) := by
  have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ j + 17 by omega)
  norm_num at h
  exact h

theorem thirty_two_reserve_le_meanScale (j : ℕ) : 32 * reserve j ≤ meanScale j := by
  rw [reserve_eq_two_pow, meanScale]
  have ha := sampling_exponent_ge_eight j
  calc
    32 * 2 ^ (2 * 2 ^ (j + 17)) = 2 ^ (5 + 2 * 2 ^ (j + 17)) := by
      rw [Nat.pow_add 2 5 (2 * 2 ^ (j + 17))]
    _ ≤ 2 ^ (3 * 2 ^ (j + 17)) :=
      Nat.pow_le_pow_right (by decide) (by omega)

theorem sixteen_exponent_le_meanScale (j : ℕ) : 16 * exponent j ≤ meanScale j := by
  rw [exponent_eq_eight_mul, meanScale]
  have ha := sampling_exponent_ge_eight j
  have hlinear : 2 ^ (j + 17) ≤ 2 ^ (2 ^ (j + 17)) := Nat.lt_two_pow_self.le
  have hfactor : 128 ≤ 2 ^ (2 * 2 ^ (j + 17)) := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide)
      (show 7 ≤ 2 * 2 ^ (j + 17) by omega)
    norm_num at h
    exact h
  calc
    16 * (8 * 2 ^ (j + 17)) = 128 * 2 ^ (j + 17) := by omega
    _ ≤ 2 ^ (2 * 2 ^ (j + 17)) * 2 ^ (2 ^ (j + 17)) :=
      Nat.mul_le_mul hfactor hlinear
    _ = 2 ^ (2 * 2 ^ (j + 17) + 2 ^ (j + 17)) := (Nat.pow_add _ _ _).symm
    _ = 2 ^ (3 * 2 ^ (j + 17)) :=
      congrArg (fun n : ℕ => (2 : ℕ) ^ n) (by omega)

/-- The bank-failure threshold `8 * reserve` is below half the sampling mean. -/
theorem bank_threshold_le_half_mean {j d o : ℕ}
    (hd : degreeBound j < d) (ho : d ≤ 2 * o + 1) :
    2 * (8 * (reserve (j + 1) : ℝ)) ≤ density (j + 1) * (o : ℝ) := by
  have hm := meanScale_half_le_mean hd ho
  have hb : 32 * (reserve (j + 1) : ℝ) ≤ (meanScale (j + 1) : ℝ) := by
    exact_mod_cast thirty_two_reserve_le_meanScale (j + 1)
  linarith

/-- Integer powers of two are bounded by the natural exponential without logarithms. -/
theorem degreeBound_le_exp_exponent (j : ℕ) :
    (degreeBound j : ℝ) ≤ Real.exp (exponent j : ℝ) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  unfold degreeBound
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℝ) ^ exponent j ≤ Real.exp 1 ^ exponent j :=
      pow_le_pow_left₀ (by norm_num) htwo _
    _ = Real.exp (exponent j : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

/-- The Chernoff failure factor pays the full original degree of every owner. -/
theorem degree_mul_exp_mean_le_one {j : ℕ} {d μ : ℝ}
    (hd : d ≤ degreeBound j) (hμ : (meanScale j : ℝ) / 2 ≤ μ) :
    d * Real.exp (-μ / 8) ≤ 1 := by
  have he : 16 * (exponent j : ℝ) ≤ (meanScale j : ℝ) := by
    exact_mod_cast sixteen_exponent_le_meanScale j
  calc
    d * Real.exp (-μ / 8) ≤ Real.exp (exponent j : ℝ) * Real.exp (-μ / 8) :=
      mul_le_mul_of_nonneg_right (hd.trans (degreeBound_le_exp_exponent j))
        (Real.exp_nonneg _)
    _ = Real.exp ((exponent j : ℝ) + -μ / 8) := (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

/-- Direct scalar hypotheses for the finite owned-spoke pool sampler. -/
theorem owner_sampling_bounds {j d o : ℕ}
    (hdlo : degreeBound j < d) (hdhi : d ≤ degreeBound (j + 1))
    (ho : d ≤ 2 * o + 1) :
    2 * (8 * (reserve (j + 1) : ℝ)) ≤ density (j + 1) * (o : ℝ) ∧
    (d : ℝ) * Real.exp (-(density (j + 1) * (o : ℝ)) / 8) ≤ 1 := by
  refine ⟨bank_threshold_le_half_mean hdlo ho, ?_⟩
  apply degree_mul_exp_mean_le_one
  · exact_mod_cast hdhi
  · exact meanScale_half_le_mean hdlo ho

/-- Far-token weight at the original pool index, zero for the first six bins. -/
def farPoolWeight (j : ℕ) : ℝ :=
  if 6 ≤ j then (degreeBound (j - 6) : ℝ) ^ 2 else 0

/-- The sum of all three costs per selected pool vertex. -/
def poolWeight (j : ℕ) : ℝ :=
  (threshold j : ℝ) ^ 2 + farPoolWeight j + (2 * (exponent j : ℝ) + 1) ^ 2

theorem farPoolWeight_nonneg (j : ℕ) : 0 ≤ farPoolWeight j := by
  unfold farPoolWeight
  split_ifs
  · exact sq_nonneg _
  · exact le_refl 0

theorem poolWeight_nonneg (j : ℕ) : 0 ≤ poolWeight j := by
  exact add_nonneg (add_nonneg (sq_nonneg _) (farPoolWeight_nonneg j)) (sq_nonneg _)

theorem sum_density_mul_farPoolWeight_le_one (I : Finset ℕ) :
    ∑ j ∈ I, density j * farPoolWeight j ≤ 1 := by
  let J := I.filter (fun j => 6 ≤ j)
  have hinj : Set.InjOn (fun j : ℕ => j - 6) (J : Set ℕ) := by
    intro a ha b hb hab
    have ha' : 6 ≤ a := (Finset.mem_filter.mp ha).2
    have hb' : 6 ≤ b := (Finset.mem_filter.mp hb).2
    change a - 6 = b - 6 at hab
    omega
  have he : ∑ j ∈ I, density j * farPoolWeight j = ∑ j ∈ J, farWeight (j - 6) := by
    rw [show J = I.filter (fun j => 6 ≤ j) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 6 ≤ j
    · simp only [farPoolWeight, hj, if_true, farWeight, Nat.sub_add_cancel hj]
    · simp only [farPoolWeight, hj, if_false, mul_zero]
  rw [he, ← Finset.sum_image hinj]
  exact sum_farWeight_le_one _

/-- All weighted expected pool costs have a joint coefficient at most three,
    uniformly over any finite set of bins. -/
theorem sum_density_mul_poolWeight_le_three (I : Finset ℕ) :
    ∑ j ∈ I, density j * poolWeight j ≤ 3 := by
  have hc := sum_comparableWeight_le_one I
  have hf := sum_density_mul_farPoolWeight_le_one I
  have hp := sum_profileWeight_le_one I
  have he : ∑ j ∈ I, density j * poolWeight j =
      (∑ j ∈ I, comparableWeight j) + (∑ j ∈ I, density j * farPoolWeight j) +
      ∑ j ∈ I, profileWeight j := by
    simp only [poolWeight, mul_add, Finset.sum_add_distrib, comparableWeight, profileWeight]
  rw [he]
  linarith

end

end OwnedSpokeScales
