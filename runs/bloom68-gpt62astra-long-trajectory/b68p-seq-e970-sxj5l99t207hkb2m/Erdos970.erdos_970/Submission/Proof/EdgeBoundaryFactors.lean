import Submission.Proof.EdgeBoundaryPrime

/-! # Exact factor structure on the oversieved side

The strict sieve allows a factor equal to `p`, including the square `p²`.
If `6h ≤ log t`, any nonzero target is below `p³`; nonzero even targets
are products of two primes, and nonzero odd targets are just primes.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real Parity
noncomputable section

theorem window_of_weight_ne_zero {s h t : ℝ} {n : ℕ} (hh : 0 ≤ h) (ht : 0 < t)
    (hw : parityWeight s h t n ≠ 0) : t < (n : ℝ) ∧ (n : ℝ) < exp (3*h)*t :=
  ⟨lt_of_not_ge fun he => hw (by simp [parityWeight, trialWeight_zero_below hh he]),
   lt_of_not_ge fun he => hw (by simp [parityWeight, trialWeight_zero_above hh ht he])⟩

/-- The arithmetic part: a rough composite below `p³` is a semiprime. -/
theorem rough_cases {p n : ℕ} (hn : 1 < n) (hc : n < p^3)
    (hs : ∀ q ∈ Nat.primesBelow p, ¬q ∣ n) :
    n.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p ≤ q ∧ p ≤ r ∧ n = q*r := by
  by_cases hn' : n.Prime
  · exact Or.inl hn'
  have hrough {q : ℕ} (hq : q.Prime) (hd : q ∣ n) : p ≤ q :=
    le_of_not_gt fun h => hs q (Nat.mem_primesBelow.mpr ⟨h,hq⟩) hd
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hpq := hrough hq hd
  obtain ⟨r, he⟩ := hd
  have hr₀ : 0 < r := Nat.pos_of_mul_pos_left (show 0 < q*r by omega)
  have hr₁ : r ≠ 1 := by rintro rfl; simp only [mul_one] at he; exact hn' (he ▸ hq)
  have hdr : r ∣ n := he ▸ dvd_mul_left r q
  have hpr := hrough (Nat.minFac_prime hr₁) ((Nat.minFac_dvd r).trans hdr)
  by_cases hr : r.Prime
  · exact Or.inr ⟨q, r, hq, hr, hpq, hrough hr hdr, he⟩
  have hsq := (Nat.pow_le_pow_left hpr 2).trans (Nat.minFac_sq_le_self hr₀ hr)
  exact False.elim (hc.not_ge (calc p^3 = p * p^2 := by ring
                                     _ ≤ q*r := Nat.mul_le_mul hpq hsq
                                     _ = n := he.symm))

private theorem end_le_cube {p : ℕ} {h t : ℝ} (ht : 0 < t) (hw : 6*h ≤ log t)
    (hp : sqrt t ≤ p) : exp (3*h)*t ≤ (p : ℝ)^3 := by
  have he : exp (3*h) ≤ sqrt t := (le_log_iff_exp_le (sqrt_pos.mpr ht)).mp (by
    rw [log_sqrt ht.le]; linarith)
  have ht' := (sqrt_le_iff.mp hp).2
  calc _ ≤ (p : ℝ) * p^2 := mul_le_mul (he.trans hp) ht' ht.le (Nat.cast_nonneg _)
       _ = _ := by ring

private theorem window_cases {s h t : ℝ} {p n : ℕ} (hh : 0 ≤ h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hp : sqrt t ≤ p) (hn : n ∈ targets (Nat.primesBelow p) h t)
    (hn' : parityWeight s h t n ≠ 0) :
    n.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p ≤ q ∧ p ≤ r ∧ n = q*r := by
  have hwin := window_of_weight_ne_zero hh (zero_lt_one.trans ht) hn'
  apply rough_cases (by exact_mod_cast ht.trans hwin.1) _ (mem_targets.mp hn).2.2
  exact_mod_cast hwin.2.trans_le (end_le_cube (zero_lt_one.trans ht) hw hp)

/-- All nonzero even mass is on rough semiprimes; the primes need not be distinct. -/
theorem even_target_factors {h t : ℝ} {p n : ℕ} (hh : 0 ≤ h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hp : sqrt t ≤ p) (hn : n ∈ targets (Nat.primesBelow p) h t)
    (hn' : parityWeight 1 h t n ≠ 0) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p ≤ q ∧ p ≤ r ∧ n = q*r :=
  (window_cases hh ht hw hp hn hn').resolve_left fun hq => hn' (by simp [parityWeight, lam_prime hq])

/-- There is no uncounted odd contribution on the half interval. -/
theorem odd_exit_eq_prime_sum {h t : ℝ} {p : ℕ} (hh : 0 ≤ h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hp : sqrt t ≤ p) (hpt : (p : ℝ) ≤ t) :
    (∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight (-1) h t n) =
      ∑ q ∈ windowPrimes h t, parityWeight (-1) h t q := by
  symm; apply sum_subset (windowPrimes_subset_targets hpt)
  intro n hn hq
  by_contra hne
  rcases window_cases hh ht hw hp hn hne with ha | ⟨a,b,ha,hb,_,_,rfl⟩
  · have hwin := window_of_weight_ne_zero hh (zero_lt_one.trans ht) hne
    exact hq (mem_primeBand.mpr ⟨ha, hwin.1, hwin.2.le⟩)
  · exact hne (by simp [parityWeight, lam_mul, lam_prime ha, lam_prime hb])

/-- Outside this narrow strip every individual even weight vanishes. -/
theorem even_target_square_lt_end {h t : ℝ} {p n : ℕ} (hh : 0 ≤ h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hp : sqrt t ≤ p) (hn : n ∈ targets (Nat.primesBelow p) h t)
    (hn' : parityWeight 1 h t n ≠ 0) : (p : ℝ)^2 < exp (3*h)*t := by
  obtain ⟨q,r,_,_,hq,hr,he⟩ := even_target_factors hh ht hw hp hn hn'
  have hle : p^2 ≤ n := by rw [sq, he]; exact Nat.mul_le_mul hq hr
  exact (show (p : ℝ)^2 ≤ n by exact_mod_cast hle).trans_lt
    (window_of_weight_ne_zero hh (zero_lt_one.trans ht) hn').2

theorem even_exit_zero {h t : ℝ} {p : ℕ} (hh : 0 ≤ h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hp : sqrt t ≤ p) (hcut : exp (3*h)*t ≤ (p : ℝ)^2) :
    (∑ n ∈ targets (Nat.primesBelow p) h t, parityWeight 1 h t n) = 0 := by
  refine sum_eq_zero fun n hn => ?_
  by_contra hne
  exact hcut.not_gt (even_target_square_lt_end hh ht hw hp hn hne)

/-- In the child parameter `v = log t/log p`, even targets require `2-v < 6h/log t`. -/
theorem even_target_strip {h t : ℝ} {p n : ℕ} (hh : 0 ≤ h) (ht : 1 < t)
    (hw : 6*h ≤ log t) (hq : p.Prime) (hp : sqrt t ≤ p)
    (hn : n ∈ targets (Nat.primesBelow p) h t) (hn' : parityWeight 1 h t n ≠ 0) :
    2 - log t/log p < 6*h/log t := by
  have ht₀ := zero_lt_one.trans ht
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hq.pos
  have hP := log_pos (Nat.one_lt_cast.mpr hq.one_lt : 1 < (p : ℝ))
  have hcut := log_lt_log (pow_pos hp₀ 2) (even_target_square_lt_end hh ht hw hp hn hn')
  rw [log_pow, log_mul (exp_pos _).ne' ht₀.ne', log_exp] at hcut
  have hP' := log_le_log (sqrt_pos.mpr ht₀) hp
  rw [log_sqrt ht₀.le] at hP'
  have hr : 2 - log t/log p < 3*h/log p := by
    rw [sub_div' hP.ne', div_lt_div_iff_of_pos_right hP]
    norm_num at hcut; linarith only [hcut]
  refine hr.trans_le ?_
  rw [div_le_div_iff₀ hP (log_pos ht)]
  nlinarith only [mul_le_mul_of_nonneg_left hP' hh]

end
end Erdos970.Research.Brun.Edge.Boundary
