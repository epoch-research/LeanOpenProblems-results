import Submission.Proof.EdgeBoundaryPrime

/-! # What can change sign or direction in a parity comparison?

A common profile in `log(t/n)` (even a nonconstant parity selector) is
compatible with exact division. This does **not** assert small seed error
for an arbitrary profile. The two signs spend the same prime budget.
An inward shift clips primes at the other end `p ≈ t` of the exit range:
we quantify the size of the leading cap on *actual* clipped child rows of
a square parent. A cap is not an attained unit-interval count.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real Parity
noncomputable section

/-- Common unsigned kernel and bounded variable parity selector, with a
separate conductor sign. The log-coordinate is unchanged by division. -/
def profileWeight (K σ : ℝ → ℝ) (ε t : ℝ) (n : ℕ) : ℝ :=
  t/n * K (log (t/n)) * (1 + ε * σ (log (t/n)) * lam n)

theorem profileWeight_mul (K σ : ℝ → ℝ) (ε t : ℝ) (d n : ℕ) :
    profileWeight K σ ε t (d*n) = profileWeight K σ (ε*lam d) (t/d) n := by
  simp only [profileWeight, Nat.cast_mul, div_mul_eq_div_div, lam_mul]; ring

theorem profileWeight_nonneg {K σ : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (hσ : ∀ u, |σ u| ≤ 1)
    {ε t : ℝ} (hε : |ε| ≤ 1) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ profileWeight K σ ε t n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [profileWeight]
  have he : |ε * σ (log (t/n)) * lam n| ≤ 1 := by
    simp only [abs_mul, abs_lam hn, mul_one]
    exact (mul_le_mul hε (hσ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact mul_nonneg (mul_nonneg (div_nonneg ht (Nat.cast_nonneg _)) (hK _)) (by linarith only [(abs_le.mp he).1])

/-- Any prime weight introduced on the even side is lost, one for one, from
the maximal odd prime weight. In fact the complementary-sum identity holds
at every target. -/
theorem profileWeight_pair (K σ : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    profileWeight K σ 1 t n + profileWeight K σ (-1) t n = 2*(t/n)*K (log (t/n)) := by
  unfold profileWeight; ring

theorem profileWeight_prime_trade (K σ : ℝ → ℝ) (t : ℝ) {q : ℕ} (hq : q.Prime) :
    profileWeight K σ 1 t q = profileWeight K (fun _ => 1) (-1) t q - profileWeight K σ (-1) t q := by
  simp only [profileWeight, lam_prime hq]; ring

/-- In particular, bounded variable parity selectors cannot raise the odd
prime contribution above that of the constant saturated selector. -/
theorem profile_prime_max {K σ : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (hσ : ∀ u, |σ u| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {q : ℕ} (hq : q.Prime) :
    profileWeight K σ (-1) t q ≤ profileWeight K (fun _ => 1) (-1) t q := by
  have he := profileWeight_nonneg hK hσ (by norm_num : |(1 : ℝ)| ≤ 1) ht q
  rw [profileWeight_prime_trade K σ t hq] at he
  exact sub_nonneg.mp he

/-- A signed extrapolation kernel negative at a sampled ratio is incompatible
with nonnegativity of *both* comparison weights there. -/
theorem kernel_nonneg_of_pair {K σ : ℝ → ℝ} {t : ℝ} {n : ℕ} (ht : 0 < t) (hn : 0 < n)
    (he : 0 ≤ profileWeight K σ 1 t n) (ho : 0 ≤ profileWeight K σ (-1) t n) :
    0 ≤ K (log (t/n)) := by
  have hpair := add_nonneg he ho
  rw [profileWeight_pair] at hpair
  exact nonneg_of_mul_nonneg_right hpair (mul_pos zero_lt_two (div_pos ht (Nat.cast_pos.mpr hn)))

/-- No rough integer strictly between `1` and the strict sieve cutoff. -/
theorem rough_below_cut_eq_one {n p : ℕ} (hn : 0 < n) (hlt : n < p)
    (hs : ∀ q ∈ Nat.primesBelow p, ¬q ∣ n) : n = 1 := by
  by_contra hne
  exact hs _ (Nat.mem_primesBelow.mpr ⟨(Nat.minFac_le hn).trans_lt hlt, Nat.minFac_prime hne⟩) (Nat.minFac_dvd _)

/-- An entirely inward pure-even profile cannot create square-root even
mass. The support assumption removes `1` and does not include the square
endpoint. No regularity or prime distribution hypothesis is used. -/
theorem inward_even_square_zero {h t : ℝ} {p : ℕ} (hp : sqrt t ≤ p) (w : ℕ → ℝ)
    (hw : ∀ n, w n ≠ 0 → 1 < n ∧ (n : ℝ) < t) :
    (∑ n ∈ targets (Nat.primesBelow p) h t, w n * (1 + lam n)) = 0 := by
  refine sum_eq_zero fun n hn => ?_
  by_cases hz : w n = 0
  · simp [hz]
  obtain ⟨hn₁,hnt⟩ := hw n hz
  have hs := (mem_targets.mp hn).2.2
  have hpq : p ≤ n.minFac := le_of_not_gt fun he => hs _ (Nat.mem_primesBelow.mpr
    ⟨he,Nat.minFac_prime hn₁.ne'⟩) (Nat.minFac_dvd _)
  have hcut : n < p^2 := by exact_mod_cast hnt.trans_le (sqrt_le_iff.mp hp).2
  have hprime : n.Prime := by
    by_contra hnp
    exact hcut.not_ge ((Nat.pow_le_pow_left hpq 2).trans (Nat.minFac_sq_le_self (by omega) hnp))
  simp [lam_prime hprime]

/-- Direct prime children of a square parent for which a slice displaced
inward by at least `a` lies strictly below the child sieve cutoff. -/
def clippedChildren (X a : ℝ) := primeBand (exp ((log X-a)/2)) (sqrt X)

theorem inward_child_zero {X a h : ℝ} (hX : 0 < X) {p : ℕ} (hp : p ∈ clippedChildren X a)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≠ 0 → 1 < n ∧ (n : ℝ) ≤ exp (-a)*(X/p)) :
    (∑ n ∈ targets (Nat.primesBelow p) h (X/p), w n) = 0 := by
  obtain ⟨hp, hcut, _⟩ := mem_primeBand.mp hp
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hP := (lt_log_iff_exp_lt hp₀).mpr hcut
  have he : exp (-a)*X < (p : ℝ)^2 := (log_lt_log_iff (mul_pos (exp_pos _) hX) (pow_pos hp₀ 2)).mp (by
    rw [log_mul (exp_pos _).ne' hX.ne', log_exp, log_pow]; norm_num; linarith only [hP])
  have hcl : exp (-a)*(X/p) < p := by rw [← mul_div_assoc, div_lt_iff₀ hp₀, ← sq]; exact he
  refine sum_eq_zero fun n hn => ?_
  by_contra hz
  obtain ⟨hn₁, he'⟩ := hw n hz
  exact hn₁.ne' (rough_below_cut_eq_one (mem_targets.mp hn).1 (by exact_mod_cast he'.trans_lt hcl)
    (mem_targets.mp hn).2.2)

/-- The sum of the nominal upper caps on those direct rows is at least
`(4-o(1)) a X/log² X` for `1 ≪ a ≪ log X` (with `a → ∞`, `a/log X → 0`).
Thus discarding them is not free in secondary units. This is a statement
about the cap budget, **not** a lower bound for the true child counts. -/
theorem inward_clipped_cap_lower {X a : ℝ} (hX : 1 < X) (ha : 0 ≤ a)
    (hcut : 2 ≤ exp ((log X-a)/2)) :
    4*X/(log X+a) * (a/log X - 2*primeReciprocalConst/(log X-a)) ≤
      ∑ p ∈ clippedChildren X a, 2*(X/p)/log (X/p) := by
  have hX₀ := zero_lt_one.trans hX
  have hL := log_pos hX
  have hL' : 0 < (log X-a)/2 := one_lt_exp_iff.mp (one_lt_two.trans_le hcut)
  have hLa : 0 < log X-a := by linarith
  have hplus : 0 < log X + a := add_pos_of_pos_of_nonneg hL ha
  have he := (recipBand_exp_bounds hcut (show (log X-a)/2 ≤ log X/2 by linarith)).1
  rw [exp_half (log X), exp_log hX₀,
    show (log X/2 - (log X-a)/2)/(log X/2) = a/log X by ring,
    show primeReciprocalConst/((log X-a)/2) = 2*primeReciprocalConst/(log X-a) by field_simp] at he
  calc
    _ ≤ 4*X/(log X+a) * recipBand (exp ((log X-a)/2)) (sqrt X) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = ∑ p ∈ clippedChildren X a, 4*X/(log X+a) * (p : ℝ)⁻¹ := by rw [recipBand, mul_sum]; rfl
    _ ≤ _ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp, hp₁, hp₂⟩ := mem_primeBand.mp hp
      have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hlow := (lt_log_iff_exp_lt hp₀).mpr hp₁
      have hhi := log_le_log hp₀ hp₂
      rw [log_sqrt hX₀.le] at hhi
      have hd : 0 < log (X/p) := by rw [log_div hX₀.ne' hp₀.ne']; linarith
      have hd' : log (X/p) ≤ (log X+a)/2 := by rw [log_div hX₀.ne' hp₀.ne']; linarith
      calc _ = 2*(X/p)/((log X+a)/2) := by field_simp; norm_num
           _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hd hd'

end
end Erdos970.Research.Brun.Edge.Boundary
