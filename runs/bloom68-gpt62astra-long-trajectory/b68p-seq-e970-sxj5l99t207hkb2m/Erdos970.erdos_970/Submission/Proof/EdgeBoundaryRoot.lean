import Submission.Proof.EdgeBoundaryPrime

/-! # Positive even mass strictly inside the square

Sieve inclusively through `z = t^(1/s)`, with `s > 2`. Use prime pairs
`z < q ≤ √t < r`, at cofactor scale `t/q`. Each pair lands on a different
raw target. Neither repeated factors nor an estimate for other rough targets
is needed for this lower bound.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real Filter Parity
noncomputable section

private theorem sqrt_le_cofactor {t : ℝ} {q : ℕ} (ht : 0 ≤ t) (hq : 0 < q) (hqt : (q : ℝ) ≤ sqrt t) :
    sqrt t ≤ t/q := (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr
      ((mul_le_mul_of_nonneg_left hqt (sqrt_nonneg _)).trans_eq (mul_self_sqrt ht))

/-- A disjoint semiprime subsum under the inclusive real cutoff. -/
theorem semiprime_subsum {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (z : ℝ) :
    (∑ q ∈ primeBand z (sqrt t), ∑ r ∈ windowPrimes h (t/q), parityWeight (-1) h (t/q) r) ≤
      ∑ n ∈ targets (Nat.primesLE ⌊z⌋₊) h t, parityWeight 1 h t n := by
  classical
  let A := primeBand z (sqrt t)
  let B := fun q : ℕ => windowPrimes h (t/q)
  let R := A.sigma B
  let g := fun i : (Σ _ : ℕ, ℕ) => i.1 * i.2
  have memR {q r : ℕ} (hi : ⟨q,r⟩ ∈ R) :
      q.Prime ∧ r.Prime ∧ z < (q : ℝ) ∧ (q : ℝ) ≤ sqrt t ∧ sqrt t < (r : ℝ) ∧
        (r : ℝ) ≤ exp (3*h)*(t/q) := by
    obtain ⟨hq,hr⟩ := mem_sigma.mp hi
    obtain ⟨hq, hqz, hqt⟩ := mem_primeBand.mp hq
    obtain ⟨hr, hrt, hre⟩ := mem_primeBand.mp hr
    exact ⟨hq,hr,hqz,hqt,(sqrt_le_cofactor ht.le hq.pos hqt).trans_lt hrt,hre⟩
  have hinj : Set.InjOn g R := by
    rintro ⟨q,r⟩ hi ⟨q',r'⟩ hj he
    obtain ⟨hq, _, _, hqt, _, _⟩ := memR hi
    obtain ⟨hq',hr',_,_,htr',_⟩ := memR hj
    change q*r = q'*r' at he
    have hd : q ∣ q'*r' := he ▸ dvd_mul_right q r
    rcases hq.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hq').mp h
      obtain rfl := Nat.eq_of_mul_eq_mul_left hq.pos he
      rfl
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr').mp h
      exact False.elim ((hqt.trans_lt htr').false)
  have hsub : R.image g ⊆ targets (Nat.primesLE ⌊z⌋₊) h t := by
    intro n hn
    obtain ⟨⟨q,r⟩,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hq,hr,hzq,hqt,htr,hre⟩ := memR hi
    rw [← mul_div_assoc] at hre
    have hb := (le_div_iff₀ (Nat.cast_pos.mpr hq.pos)).mp hre
    refine mem_targets.mpr ⟨Nat.mul_pos hq.pos hr.pos, by simpa [g, mul_comm (r : ℝ)] using hb, ?_⟩
    intro p hp hd
    obtain ⟨hpz,hp⟩ := Nat.mem_primesLE.mp hp
    have hpz' := (Nat.le_floor_iff' hp.ne_zero).mp hpz
    rcases hp.dvd_mul.mp hd with ha | ha
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp ha; exact hzq.not_ge hpz'
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp ha; exact (hzq.trans_le hqt |>.trans htr).not_ge hpz'
  calc
    _ = ∑ i ∈ R, parityWeight 1 h t (g i) := by
      rw [sum_sigma]
      refine sum_congr rfl fun q hq => sum_congr rfl fun r _ => ?_
      simp [g, parityWeight_mul, lam_prime (mem_primeBand.mp hq).1]
    _ = ∑ n ∈ R.image g, parityWeight 1 h t n := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => parityWeight_nonneg (by norm_num) hh ht.le n

private theorem useful_prime_mass {h u : ℝ} (hu : 2 ≤ u) (hh : 6*primeReciprocalConst ≤ h)
    (hw : 6*h ≤ log u) : u/log u ≤ ∑ r ∈ windowPrimes h u, parityWeight (-1) h u r := by
  have hh₀ : 0 < h := (mul_pos (by norm_num) primeReciprocalConst_pos).trans_le hh
  have hL := log_pos (one_lt_two.trans_le hu)
  have ha : 2/3 ≤ log u/(log u+3*h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hb : primeReciprocalConst/h ≤ 1/6 := (div_le_iff₀ hh₀).mpr (by linarith)
  have hf : 1/2 ≤ log u/(log u+3*h) - primeReciprocalConst/h := by linarith only [ha,hb]
  refine le_trans ?_ (odd_prime_bounds hh₀ hu).1
  have hu₀ := (by norm_num : (0 : ℝ) < 2).trans_le hu
  calc _ = (2*u/log u) * (1/2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)

/-- A finite lower bound, before discarding the reciprocal-prime error in
`(t^(1/s), √t]`. All nonzero displayed main terms are in primary units. -/
theorem even_root_lower {s h t : ℝ} (hs : 2 < s) (ht : 1 < t) (hz : 2 ≤ t^(1/s))
    (hh : 6*primeReciprocalConst ≤ h) (hw : 12*h ≤ log t) :
    t/log t * (log (s/2) - s*primeReciprocalConst/log t) ≤
      ∑ n ∈ targets (Nat.primesLE ⌊t^(1/s)⌋₊) h t, parityWeight 1 h t n := by
  let z := t^(1/s)
  let A := primeBand z (sqrt t)
  have hs₀ : 0 < s := by linarith
  have ht₀ := zero_lt_one.trans ht
  have hL := log_pos ht
  have hh₀ : 0 < h := (mul_pos (by norm_num) primeReciprocalConst_pos).trans_le hh
  have hstep : 1/s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hs.le
  have hzt : z ≤ sqrt t := by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le ht.le hstep
  have hzL : log z = (1/s)*log t := log_rpow ht₀ _
  have he := abs_le.mp (prime_reciprocal_interval_bound hz hzt)
  rw [log_sqrt ht₀.le, hzL, show (log t/2)/((1/s)*log t) = s/2 by field_simp,
    show primeReciprocalConst/((1/s)*log t) = s*primeReciprocalConst/log t by field_simp] at he
  have hlo : log (s/2) - s*primeReciprocalConst/log t ≤ ∑ q ∈ A, (q : ℝ)⁻¹ := by
    dsimp [A, primeBand, z] at *; linarith only [he.1]
  calc
    _ ≤ t/log t * ∑ q ∈ A, (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hlo (by positivity)
    _ = ∑ q ∈ A, (t/q)/log t := by rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ A, ∑ r ∈ windowPrimes h (t/q), parityWeight (-1) h (t/q) r := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq,_,hqt⟩ := mem_primeBand.mp hq
      have hsq := sqrt_le_cofactor ht₀.le hq.pos hqt
      have hu := (hz.trans hzt).trans hsq
      have hu' := log_le_log (sqrt_pos.mpr ht₀) hsq
      rw [log_sqrt ht₀.le] at hu'
      refine le_trans ?_ (useful_prime_mass hu hh (by linarith))
      have hu₀ := (by norm_num : (0 : ℝ) < 2).trans_le hu
      apply div_le_div_of_nonneg_left hu₀.le (log_pos (one_lt_two.trans_le hu)) (log_le_log hu₀ ?_)
      exact div_le_self ht₀.le (Nat.one_le_cast.mpr hq.one_le)
    _ ≤ _ := semiprime_subsum ht₀ hh₀.le z

/-- For *each fixed* `s > 2`, the positive coefficient depends on `s`, not
on `t` or the common admissible width. It degenerates at `s = 2`. -/
theorem even_root_eventually {s : ℝ} (hs : 2 < s) : ∀ᶠ t : ℝ in atTop,
    ∀ {h : ℝ}, 6*primeReciprocalConst ≤ h → 12*h ≤ log t →
      log (s/2)/2 * (t/log t) ≤
        ∑ n ∈ targets (Nat.primesLE ⌊t^(1/s)⌋₊) h t, parityWeight 1 h t n := by
  have hs₀ : 0 < s := by linarith
  have hc : 0 < log (s/2) := log_pos (by linarith)
  filter_upwards [eventually_ge_atTop (exp (max (s*log 2) (2*s*primeReciprocalConst/log (s/2)))),
    eventually_ge_atTop (2 : ℝ)] with t hT ht
  have ht₁ := one_lt_two.trans_le ht
  have ht₀ := zero_lt_one.trans ht₁
  have hL := log_pos ht₁
  have hlog := (le_log_iff_exp_le ht₀).mpr hT
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlog
  have hz : 2 ≤ t^(1/s) := by
    rw [← log_le_log_iff (by norm_num : (0 : ℝ) < 2) (rpow_pos_of_pos ht₀ _), log_rpow ht₀,
      one_div_mul_eq_div, le_div_iff₀ hs₀, mul_comm]; exact h₁
  intro h hh hw
  have hf : s*primeReciprocalConst/log t ≤ log (s/2)/2 := by
    rw [div_le_iff₀ hL]; linarith only [(div_le_iff₀ hc).mp h₂]
  rw [mul_comm (log (s/2)/2)]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hf]) (show 0 ≤ t/log t by positivity)).trans
    (even_root_lower hs ht₁ hz hh hw)

end
end Erdos970.Research.Brun.Edge.Boundary
