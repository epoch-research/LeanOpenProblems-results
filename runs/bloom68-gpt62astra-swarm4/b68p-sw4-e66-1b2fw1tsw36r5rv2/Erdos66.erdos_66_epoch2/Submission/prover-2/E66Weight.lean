import FormalConjecturesUtil

/-!
# A logarithmic convolution for the ideal density in Erdős problem 66

The normalized central binomial coefficients give a probability kernel on every
antidiagonal. Wallis' product relates them to `1 / √(π n)`. Trimming a short
interval from either end of the antidiagonal then controls the logarithmic tilt.
The main results are `E66Weight.tendsto_w_convolution` (limit `π` for the original
weight), `E66Weight.tendsto_binomialW_convolution` (limit `1` for the binomial
weight), and `E66Weight.tendsto_w_endpoint_of_sublinear` (negligible ends).
These are statements about real weights, not about representations by a set.
-/

noncomputable section

open Filter Finset Real
open scoped Topology

namespace E66Weight

/-- Normalized central binomial coefficients. -/
def b (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

@[simp] theorem b_zero : b 0 = 1 := by simp [b]

theorem b_pos (n : ℕ) : 0 < b n :=
  div_pos (by exact_mod_cast n.centralBinom_pos) (by positivity)

theorem b_recurrence (n : ℕ) : ((n : ℝ) + 1) * b (n + 1) = (n + 1 / 2 : ℝ) * b n := by
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [b, pow_succ]
  field_simp
  linarith

theorem b_succ (n : ℕ) : b (n + 1) = ((2 * n + 1) / (2 * n + 2) : ℝ) * b n := by
  have h := b_recurrence n
  field_simp
  linarith

theorem b_antitone : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  rw [b_succ]
  exact mul_le_of_le_one_left (b_pos n).le ((div_le_one (by positivity)).2 (by linarith))

/-- The binomial kernel has total mass exactly one, even at `n = 0`. -/
theorem sum_b_mul_b (n : ℕ) : ∑ i ∈ range (n + 1), b i * b (n - i) = 1 := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => b i * b j)]
  induction n with
  | zero => simp
  | succ n ih =>
    let S := Finset.HasAntidiagonal.antidiagonal (n + 1)
    let T := Finset.HasAntidiagonal.antidiagonal n
    have split : ((n : ℝ) + 1) * (∑ p ∈ S, b p.1 * b p.2) =
        (∑ p ∈ S, ((p.1 : ℝ) * b p.1) * b p.2) + (∑ p ∈ S, b p.1 * ((p.2 : ℝ) * b p.2)) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have e : (p.1 : ℝ) + p.2 = n + 1 := by
        exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← e]; ring
    have left : (∑ p ∈ S, ((p.1 : ℝ) * b p.1) * b p.2) =
        ∑ p ∈ T, ((p.1 + 1 / 2 : ℝ) * b p.1) * b p.2 := by
      dsimp only [S, T]
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [b_recurrence]
    have right : (∑ p ∈ S, b p.1 * ((p.2 : ℝ) * b p.2)) =
        ∑ p ∈ T, b p.1 * ((p.2 + 1 / 2 : ℝ) * b p.2) := by
      dsimp only [S, T]
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp [b_recurrence]
    have combine : (∑ p ∈ T, (((p.1 + 1 / 2 : ℝ) * b p.1) * b p.2 +
        b p.1 * ((p.2 + 1 / 2 : ℝ) * b p.2))) = ((n : ℝ) + 1) * ∑ p ∈ T, b p.1 * b p.2 := by
      rw [mul_sum]; apply sum_congr rfl
      intro p hp
      have e : (p.1 : ℝ) + p.2 = n := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← e]; ring
    rw [left, right, ← sum_add_distrib, combine, show (∑ p ∈ T, b p.1 * b p.2) = 1 from ih] at split
    exact (mul_right_inj' (by positivity : (n : ℝ) + 1 ≠ 0)).1 split

/-- The one-sided partial sums also have a closed form. -/
theorem sum_b (m : ℕ) : ∑ i ∈ range m, b i = 2 * m * b m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    linarith [b_recurrence m]

/-- The regularized binomial weight is decreasing. -/
theorem regular_antitone : Antitone (fun n : ℕ => b n * √((n : ℝ) + 1)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Nat.cast_succ, b_succ]
  have h : ((2 * n + 1) / (2 * n + 2) : ℝ) * √((n : ℝ) + 1 + 1) ≤ √((n : ℝ) + 1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ = b n * (((2 * n + 1) / (2 * n + 2) : ℝ) * √((n : ℝ) + 1 + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (b_pos _).le

theorem regular_le_one (n : ℕ) : b n * √((n : ℝ) + 1) ≤ 1 := by
  simpa using regular_antitone (Nat.zero_le n)

theorem b_le_inv_sqrt (n : ℕ) : b n ≤ 1 / √((n : ℝ) + 1) :=
  (le_div_iff₀ (by positivity)).2 (regular_le_one n)

private theorem wallis_identity (n : ℕ) : b n ^ 2 * (2 * n + 1) * Real.Wallis.W n = 1 := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    rw [Real.Wallis.W_succ, b_succ, Nat.cast_succ]
    have h : (2 * ((n : ℝ) + 1) + 1) = 2 * n + 3 := by ring
    rw [h]
    calc
      _ = b n ^ 2 * (2 * n + 1) * Real.Wallis.W n := by field_simp
      _ = 1 := ih

/-- In particular `b n * √(n+1)` has a strictly positive finite limit, with its Wallis constant. -/
theorem tendsto_b_mul_sqrt :
    Tendsto (fun n : ℕ => b n * √((n : ℝ) + 1)) atTop (𝓝 ((√π)⁻¹)) := by
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * n + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := Stirling.tendsto_self_div_two_mul_self_add_one.const_sub 1
    convert h using 1
    · ext n; field_simp; ring
    · norm_num
  have he n : (b n * √((n : ℝ) + 1)) ^ 2 = (((n : ℝ) + 1) / (2 * n + 1)) / Real.Wallis.W n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h := wallis_identity n
    field_simp [ne_of_gt (Real.Wallis.W_pos n)]
    linear_combination h
  have hlim := (hr.div Real.Wallis.tendsto_W_nhds_pi_div_two (by positivity)).sqrt
  have hπ : ((1 / 2 : ℝ) / (π / 2)) = π⁻¹ := by ring
  rw [hπ, Real.sqrt_inv] at hlim
  refine hlim.congr (fun n => ?_)
  change √((((n : ℝ) + 1) / (2 * n + 1)) / Real.Wallis.W n) = _
  rw [← he, Real.sqrt_sq (mul_nonneg (b_pos _).le (Real.sqrt_nonneg _))]

/-- An effective lower bound complementary to `regular_le_one`. -/
theorem inv_sqrt_pi_le_regular (n : ℕ) : (√π)⁻¹ ≤ b n * √((n : ℝ) + 1) :=
  regular_antitone.le_of_tendsto tendsto_b_mul_sqrt n

/-- Mass of the first `m` summands of the normalized binomial kernel. -/
def leftMass (n m : ℕ) : ℝ := ∑ i ∈ range m, b i * b (n - i)

theorem leftMass_nonneg (n m : ℕ) : 0 ≤ leftMass n m :=
  sum_nonneg fun _ _ => mul_nonneg (b_pos _).le (b_pos _).le

/-- A uniform bound on the mass discarded at one end. The opposite end has the same mass. -/
theorem leftMass_le (n m : ℕ) : leftMass n m ≤ 2 * √((m : ℝ) / ((n - m : ℕ) + 1 : ℝ)) := by
  have hmb : (m : ℝ) * b m ≤ √(m : ℝ) := by
    have h : b m * √(m : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith : (m : ℝ) ≤ m + 1)) (b_pos _).le).trans (regular_le_one m)
    calc
      _ = √(m : ℝ) * (b m * √(m : ℝ)) := by rw [mul_left_comm, Real.mul_self_sqrt (by positivity), mul_comm]
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) h
  calc
    leftMass n m ≤ ∑ i ∈ range m, b i * b (n - m) := by
      apply sum_le_sum
      intro i hi
      have : i < m := mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (b_antitone (by omega)) (b_pos _).le
    _ = 2 * ((m : ℝ) * b m) * b (n - m) := by rw [← sum_mul, sum_b]; ring
    _ ≤ 2 * √(m : ℝ) * (1 / √((n - m : ℕ) + 1 : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hmb (by norm_num)) (b_le_inv_sqrt _) (b_pos _).le
      positivity
    _ = _ := by rw [Real.sqrt_div (by positivity)]; ring

private theorem eventually_small_endpoint {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, m n ≤ n ∧ ((n : ℝ) + 1) / 2 ≤ ((n - m n : ℕ) : ℝ) + 1 := by
  filter_upwards [hm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1] with n h hn
  have h' := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn : m n ≤ n := by exact_mod_cast (show (m n : ℝ) ≤ n by linarith)
  refine ⟨hmn, ?_⟩
  rw [Nat.cast_sub hmn]; linarith

/-- Every sublinear endpoint has vanishing binomial mass. -/
theorem tendsto_leftMass_of_sublinear {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n => leftMass n (m n)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => 2 * √(2 * ((m n : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using (hm.const_mul 2).sqrt.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (.of_forall fun _ => leftMass_nonneg _ _) ?_
  filter_upwards [eventually_small_endpoint hm] with n hn
  apply (leftMass_le _ _).trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  calc
    _ ≤ (m n : ℝ) / (((n : ℝ) + 1) / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hn.2
    _ = _ := by field_simp

/-- Prefix bound for a nonnegative increasing tilt. -/
theorem tilted_prefix_le {a : ℕ → ℝ} (ha : Monotone a) (h₀ : ∀ i, 0 ≤ a i) {n m : ℕ}
    (hm : m ≤ n + 1) :
    (∑ i ∈ range m, (b i * a i) * (b (n - i) * a (n - i))) ≤ leftMass n m * (a n) ^ 2 := by
  unfold leftMass
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have s : a i * a (n - i) ≤ (a n) ^ 2 := by
    rw [sq]; exact mul_le_mul (ha (by omega)) (ha (Nat.sub_le _ _)) (h₀ _) (h₀ _)
  rw [mul_mul_mul_comm (b i) (a i)]
  exact mul_le_mul_of_nonneg_left s (mul_nonneg (b_pos _).le (b_pos _).le)

private def leftTerm (n m i : ℕ) : ℝ := if i < m then b i * b (n - i) else 0

private theorem leftTerm_nonneg (n m i : ℕ) : 0 ≤ leftTerm n m i := by
  unfold leftTerm; split_ifs
  · exact mul_nonneg (b_pos _).le (b_pos _).le
  · exact le_rfl

private theorem sum_leftTerm {n m : ℕ} (hm : m ≤ n + 1) :
    ∑ i ∈ range (n + 1), leftTerm n m i = leftMass n m := by
  unfold leftTerm leftMass
  rw [← sum_filter]
  have : (range (n + 1)).filter (· < m) = range m := by ext i; simp; omega
  rw [this]

private theorem sum_rightTerm {n m : ℕ} (hm : m ≤ n + 1) :
    ∑ i ∈ range (n + 1), leftTerm n m (n - i) = leftMass n m := by
  rw [← sum_leftTerm hm]
  simpa using sum_range_reflect (leftTerm n m) (n + 1)

/-- Squeeze for any nonnegative increasing tilt of the kernel. The lower bound keeps
only the terms with both indices at least `m`. -/
theorem convolution_bounds {a : ℕ → ℝ} (ha : Monotone a) (h₀ : ∀ i, 0 ≤ a i) {n m : ℕ}
    (hm : m ≤ n + 1) :
    (1 - 2 * leftMass n m) * (a m) ^ 2 ≤
        (∑ i ∈ range (n + 1), (b i * a i) * (b (n - i) * a (n - i))) ∧
    (∑ i ∈ range (n + 1), (b i * a i) * (b (n - i) * a (n - i))) ≤ (a n) ^ 2 := by
  let q i := (b i * a i) * (b (n - i) * a (n - i))
  have hq i : 0 ≤ q i := mul_nonneg (mul_nonneg (b_pos _).le (h₀ _)) (mul_nonneg (b_pos _).le (h₀ _))
  constructor
  · have h : ∀ i ∈ range (n + 1), (b i * b (n - i)) * (a m) ^ 2 ≤
        q i + leftTerm n m i * (a m) ^ 2 + leftTerm n m (n - i) * (a m) ^ 2 := by
      intro i hi
      have h₁ := mul_nonneg (leftTerm_nonneg n m i) (sq_nonneg (a m))
      have h₂ := mul_nonneg (leftTerm_nonneg n m (n - i)) (sq_nonneg (a m))
      by_cases hl : i < m
      · rw [show leftTerm n m i = b i * b (n - i) from if_pos hl]
        linarith [hq i]
      by_cases hr : n - i < m
      · have eq : leftTerm n m (n - i) = b i * b (n - i) := by
          rw [leftTerm, if_pos hr, Nat.sub_sub_self (by simpa using hi), mul_comm]
        rw [eq]; linarith [hq i]
      have mid : (a m) ^ 2 ≤ a i * a (n - i) := by
        rw [sq]; exact mul_le_mul (ha (by omega)) (ha (by omega)) (h₀ _) (h₀ _)
      have hmid := mul_le_mul_of_nonneg_left mid (mul_nonneg (b_pos i).le (b_pos (n - i)).le)
      dsimp [q]; linarith
    have hs := sum_le_sum h
    simp only [sum_add_distrib, ← sum_mul, sum_b_mul_b, one_mul, sum_leftTerm hm, sum_rightTerm hm] at hs
    change (1 - 2 * leftMass n m) * (a m) ^ 2 ≤ ∑ i ∈ range (n + 1), q i
    linarith
  · simpa only [leftMass, sum_b_mul_b, one_mul] using tilted_prefix_le ha h₀ (n := n) le_rfl

/-- The shifted logarithm is strictly positive even at zero. -/
def logShift (n : ℕ) : ℝ := Real.log ((n : ℝ) + 2)

theorem logShift_pos (n : ℕ) : 0 < logShift n := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem logShift_mono : Monotone logShift := by
  intro i j hij
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)

private theorem tendsto_shift : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem tendsto_logShift : Tendsto logShift atTop atTop := Real.tendsto_log_atTop.comp tendsto_shift

private theorem tendsto_log_div_self : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- Trimming this many terms costs vanishing mass, but barely changes the logarithm. -/
def cutoff (n : ℕ) : ℕ := ⌊((n : ℝ) + 2) / logShift n⌋₊

private theorem cutoff_le (n : ℕ) : (cutoff n : ℝ) ≤ ((n : ℝ) + 2) / logShift n :=
  Nat.floor_le (div_nonneg (by positivity) (logShift_pos n).le)

theorem tendsto_cutoff_sublinear : Tendsto (fun n : ℕ => (cutoff n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n => 2 / logShift n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_logShift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (.of_forall fun _ => by positivity) (.of_forall fun n => ?_)
  calc
    _ ≤ (((n : ℝ) + 2) / logShift n) / ((n : ℝ) + 1) := div_le_div_of_nonneg_right (cutoff_le _) (by positivity)
    _ ≤ _ := by
      rw [div_div, div_le_div_iff₀ (mul_pos (logShift_pos _) (by positivity)) (logShift_pos _)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (logShift_pos n).le]

private theorem eventually_cutoff_le : ∀ᶠ n in atTop, cutoff n ≤ n :=
  (eventually_small_endpoint tendsto_cutoff_sublinear).mono fun _ h => h.1

theorem tendsto_cutoff : Tendsto cutoff atTop atTop := by
  have h : Tendsto (fun n : ℕ => logShift n / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_log_div_self.comp tendsto_shift, .of_forall fun n => div_pos (logShift_pos n) (by positivity)⟩
  have hi := tendsto_inv_nhdsGT_zero.comp h
  change Tendsto (fun n : ℕ => ⌊((n : ℝ) + 2) / logShift n⌋₊) atTop atTop
  simpa only [Function.comp_def, inv_div] using tendsto_nat_floor_atTop.comp hi

/-- A concrete shrinking endpoint whose full binomial mass tends to zero. -/
theorem tendsto_leftMass_cutoff : Tendsto (fun n => leftMass n (cutoff n)) atTop (𝓝 0) :=
  tendsto_leftMass_of_sublinear tendsto_cutoff_sublinear

theorem tendsto_logShift_cutoff_div : Tendsto (fun n => logShift (cutoff n) / logShift n) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 1 - Real.log (logShift n) / logShift n) atTop (𝓝 1) := by
    simpa using (tendsto_log_div_self.comp tendsto_logShift).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds (.of_forall fun n => ?_) ?_
  · have hfloor : ((n : ℝ) + 2) / logShift n ≤ (cutoff n : ℝ) + 2 := by
      have h := Nat.lt_floor_add_one (((n : ℝ) + 2) / logShift n)
      change ((n : ℝ) + 2) / logShift n < (cutoff n : ℝ) + 1 at h
      linarith
    have hlog := Real.log_le_log (div_pos (by positivity) (logShift_pos _)) hfloor
    rw [Real.log_div (by positivity) (logShift_pos _).ne'] at hlog
    calc
      1 - Real.log (logShift n) / logShift n = (logShift n - Real.log (logShift n)) / logShift n := by
        rw [sub_div, div_self (logShift_pos n).ne']
      _ ≤ _ := div_le_div_of_nonneg_right hlog (logShift_pos _).le
  · filter_upwards [eventually_cutoff_le] with n hn
    exact (div_le_one (logShift_pos n)).2 (logShift_mono hn)

private theorem tendsto_logShift_div_log : Tendsto (fun n : ℕ => logShift n / Real.log n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (logShift n - Real.log n) / Real.log n) atTop (𝓝 0) :=
    ((Real.tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h' := h.add_const 1
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  field_simp [hp.ne']; ring

/-- General logarithmic-tilt principle. The comparison with the central binomial kernel
uses only monotonicity and the asymptotic size of the tilt. -/
theorem tendsto_tilted_convolution {a : ℕ → ℝ} {C : ℝ} (ha : Monotone a) (h₀ : ∀ i, 0 ≤ a i)
    (hlim : Tendsto (fun n => a n ^ 2 / logShift n) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range (n + 1), (b i * a i) * (b (n - i) * a (n - i))) /
      Real.log n) atTop (𝓝 C) := by
  let s (n : ℕ) := ∑ i ∈ range (n + 1), (b i * a i) * (b (n - i) * a (n - i))
  have hcut : Tendsto (fun n => a (cutoff n) ^ 2 / logShift n) atTop (𝓝 C) := by
    have h := (hlim.comp tendsto_cutoff).mul tendsto_logShift_cutoff_div
    rw [mul_one] at h
    exact h.congr (fun n => div_mul_div_cancel₀ (logShift_pos (cutoff n)).ne')
  have hmass : Tendsto (fun n => 1 - 2 * leftMass n (cutoff n)) atTop (𝓝 1) := by
    simpa using (tendsto_leftMass_cutoff.const_mul 2).const_sub 1
  have hs : Tendsto (fun n => s n / logShift n) atTop (𝓝 C) := by
    have lower := hmass.mul hcut
    rw [one_mul] at lower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower hlim ?_ ?_
    · filter_upwards [eventually_cutoff_le] with n hn
      have h := (convolution_bounds ha h₀ (m := cutoff n) (n := n) (by omega)).1
      exact (mul_div_assoc _ _ _).symm.le.trans (div_le_div_of_nonneg_right h (logShift_pos _).le)
    · filter_upwards [eventually_cutoff_le] with n hn
      exact div_le_div_of_nonneg_right (convolution_bounds ha h₀ (m := cutoff n) (n := n) (by omega)).2
        (logShift_pos _).le
  have h := hs.mul tendsto_logShift_div_log
  rw [mul_one] at h
  exact h.congr (fun n => div_mul_div_cancel₀ (logShift_pos n).ne')

/-- The logarithmically tilted binomial weights. -/
def binomialW (n : ℕ) : ℝ := b n * √(logShift n)

theorem tendsto_binomialW_convolution :
    Tendsto (fun n : ℕ => (∑ i ∈ range (n + 1), binomialW i * binomialW (n - i)) / Real.log n)
      atTop (𝓝 1) := by
  apply tendsto_tilted_convolution (a := fun n => √(logShift n))
    (fun _ _ h => Real.sqrt_le_sqrt (logShift_mono h)) (fun _ => Real.sqrt_nonneg _)
  simpa only [Real.sq_sqrt (logShift_pos _).le, div_self (logShift_pos _).ne'] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

/-- The original ideal density `sqrt(log(n+2)/(n+1))`. -/
def w (n : ℕ) : ℝ := √(logShift n / ((n : ℝ) + 1))

theorem w_pos (n : ℕ) : 0 < w n := Real.sqrt_pos.2 (div_pos (logShift_pos n) (by positivity))

theorem w_le_one (n : ℕ) : w n ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).2
  unfold logShift
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 2)]

private def idealTilt (n : ℕ) : ℝ := √(logShift n) / (b n * √((n : ℝ) + 1))

private theorem idealTilt_nonneg (n : ℕ) : 0 ≤ idealTilt n :=
  div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (b_pos _).le (Real.sqrt_nonneg _))

private theorem idealTilt_mono : Monotone idealTilt := fun _ j hij =>
  div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (logShift_mono hij))
    (mul_pos (b_pos j) (Real.sqrt_pos.2 (by positivity))) (regular_antitone hij)

private theorem b_mul_idealTilt (n : ℕ) : b n * idealTilt n = w n := by
  rw [idealTilt, w, Real.sqrt_div (logShift_pos _).le]
  field_simp [(b_pos n).ne']

private theorem tendsto_idealTilt : Tendsto (fun n => (idealTilt n) ^ 2 / logShift n) atTop (𝓝 π) := by
  have h : Tendsto (fun n : ℕ => ((b n * √((n : ℝ) + 1))⁻¹) ^ 2) atTop (𝓝 π) := by
    simpa [Real.sq_sqrt Real.pi_pos.le] using (tendsto_b_mul_sqrt.inv₀ (by positivity)).pow 2
  refine h.congr (fun n => ?_)
  rw [idealTilt, div_pow, Real.sq_sqrt (logShift_pos n).le, inv_pow]
  field_simp [(logShift_pos n).ne']

/-- The normalized convolution of the ideal density tends to `π`. -/
theorem tendsto_w_convolution :
    Tendsto (fun n : ℕ => (∑ i ∈ range (n + 1), w i * w (n - i)) / Real.log n) atTop (𝓝 π) := by
  simpa only [b_mul_idealTilt] using tendsto_tilted_convolution idealTilt_mono idealTilt_nonneg tendsto_idealTilt

/-- Existential, nonzero-limit form. -/
theorem exists_nonzero_limit : ∃ C : ℝ, C ≠ 0 ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range (n + 1), w i * w (n - i)) / Real.log n) atTop (𝓝 C) :=
  ⟨π, Real.pi_ne_zero, tendsto_w_convolution⟩

/- Effective endpoint estimates for the two logarithmic weights. -/

/-- One-end estimate for the logarithmically tilted binomial kernel. -/
theorem binomialW_endpoint_le {n m : ℕ} (hm : m ≤ n + 1) :
    (∑ i ∈ range m, binomialW i * binomialW (n - i)) ≤
      2 * √((m : ℝ) / ((n - m : ℕ) + 1 : ℝ)) * logShift n := by
  have h := tilted_prefix_le (a := fun i => √(logShift i))
    (fun _ _ h => Real.sqrt_le_sqrt (logShift_mono h)) (fun _ => Real.sqrt_nonneg _) hm
  rw [Real.sq_sqrt (logShift_pos _).le] at h
  exact h.trans (mul_le_mul_of_nonneg_right (leftMass_le _ _) (logShift_pos _).le)

private theorem w_prefix_le {n m : ℕ} (hm : m ≤ n + 1) :
    (∑ i ∈ range m, w i * w (n - i)) ≤ leftMass n m * (π * logShift n) := by
  have h : idealTilt n ≤ √(logShift n) * √π := by
    simpa [idealTilt, div_inv_eq_mul] using div_le_div_of_nonneg_left (Real.sqrt_nonneg (logShift n))
      (inv_pos.2 (Real.sqrt_pos.2 Real.pi_pos)) (inv_sqrt_pi_le_regular n)
  have hs := (sq_le_sq₀ (idealTilt_nonneg n) (by positivity)).2 h
  rw [mul_pow, Real.sq_sqrt (logShift_pos _).le, Real.sq_sqrt Real.pi_pos.le, mul_comm (logShift n)] at hs
  calc
    _ ≤ leftMass n m * idealTilt n ^ 2 := by
      simpa only [b_mul_idealTilt] using tilted_prefix_le idealTilt_mono idealTilt_nonneg hm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (leftMass_nonneg _ _)

/-- One-end estimate for the original ideal density, uniform in `m` and `n`. -/
theorem w_endpoint_le {n m : ℕ} (hm : m ≤ n + 1) :
    (∑ i ∈ range m, w i * w (n - i)) ≤
      2 * √((m : ℝ) / ((n - m : ℕ) + 1 : ℝ)) * (π * logShift n) :=
  (w_prefix_le hm).trans (mul_le_mul_of_nonneg_right (leftMass_le _ _) (mul_nonneg Real.pi_pos.le (logShift_pos _).le))

/-- Every sublinear prefix of the original convolution is negligible on the `log n` scale. -/
theorem tendsto_w_endpoint_of_sublinear {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range (m n), w i * w (n - i)) / Real.log n) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => leftMass n (m n) * π * (logShift n / Real.log n)) atTop (𝓝 0) := by
    simpa using ((tendsto_leftMass_of_sublinear hm).mul_const π).mul tendsto_logShift_div_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hn))
  · filter_upwards [eventually_small_endpoint hm, eventually_ge_atTop 1] with n hn h₁
    have h := div_le_div_of_nonneg_right (w_prefix_le (m := m n) (n := n) (by omega))
      (Real.log_nonneg (by exact_mod_cast h₁) : 0 ≤ Real.log (n : ℝ))
    simpa only [mul_div_assoc, mul_assoc] using h

/-- Reflection transfers every prefix estimate above to the suffix of the same size. -/
theorem right_endpoint_eq_left (f : ℕ → ℝ) {n m : ℕ} (hm : m ≤ n + 1) :
    (∑ i ∈ Ico (n + 1 - m) (n + 1), f i * f (n - i)) = ∑ i ∈ range m, f i * f (n - i) := by
  have h := sum_Ico_reflect (fun i => f i * f (n - i)) 0 hm
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.sub_sub_self (by omega : i ≤ n), mul_comm]

end E66Weight
