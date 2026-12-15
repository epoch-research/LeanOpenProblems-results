import Submission.AgentAK_Deletion
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime-band population from Chebyshev bounds

This file proves a concrete unconditional reservoir estimate for the
real-logarithm schedule.  It uses Mathlib's proved Chebyshev bounds, not a
prime number theorem in arithmetic progressions.  It does not estimate the
number of mixed Sidon collisions.
-/

open Filter Asymptotics

namespace AgentAK

/-- The top of the prime band, `2^(2i²)`. -/
def primeTop (i : ℕ) : ℕ := 2^(2*i^2)

/-- The bottom of the band is one sixty-fourth of the top, for `i ≥ 2`. -/
def primeBottom (i : ℕ) : ℕ := 2^(2*i^2-6)

/-- All primes in the fixed-ratio band `(primeBottom i, primeTop i]`. -/
def primeBand (i : ℕ) : Finset ℕ := Nat.primesLE (primeTop i) \ Nat.primesLE (primeBottom i)

theorem mem_primeBand (i p : ℕ) :
    p ∈ primeBand i ↔ p.Prime ∧ primeBottom i < p ∧ p ≤ primeTop i := by
  simp only [primeBand, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpTop, hp⟩, hnot⟩
    exact ⟨hp, by by_contra h; exact hnot ⟨Nat.le_of_not_gt h, hp⟩, hpTop⟩
  · rintro ⟨hp, hpBottom, hpTop⟩
    exact ⟨⟨hpTop, hp⟩, by rintro ⟨hle, _⟩; omega⟩

theorem primeBottom_le_top (i : ℕ) : primeBottom i ≤ primeTop i := by
  unfold primeBottom primeTop
  exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)

theorem primeBand_card_add (i : ℕ) :
    (primeBand i).card + (primeBottom i).primeCounting = (primeTop i).primeCounting := by
  have hh := Finset.card_sdiff_add_card_eq_card (Nat.primesLE_mono (primeBottom_le_top i))
  simpa only [primeBand, Nat.primesLE_card_eq_primeCounting] using hh

/-- Exponential eventually dominates the particular quadratic needed below. -/
theorem eight_mul_square_le_two_pow : ∀ n : ℕ, 10 ≤ n → 8*n^2 ≤ 2^n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    by_cases hprev : 10 ≤ n
    · have hp := ih hprev
      have hn3 : 3 ≤ n := by omega
      have h3n := Nat.mul_le_mul_left n hn3
      rw [show (2 : ℕ)^(n+1) = 2^n*2 by rw [pow_succ]]
      nlinarith
    · have hn' : n = 9 := by omega
      subst n
      norm_num

/-- A concrete form of Chebyshev's lower bound at powers of two. -/
theorem chebyshev_pow_two_lower (e : ℕ) (he : 1 ≤ e) :
    ((2^e : ℕ) : ℝ) - ((e : ℝ)+1) ≤
      (((2^e : ℕ).primeCounting : ℝ) * (e : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hq1 : (1 : ℝ) ≤ ((2^e : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ (2 : ℕ)))
  have hle : (((2^e : ℕ) : ℝ) + 1) ≤ 2 * ((2^e : ℕ) : ℝ) := by linarith
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2^e : ℕ) : ℝ)+1) hle
  have hlogq : Real.log (((2^e : ℕ) : ℝ)) = (e : ℝ)*Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hlogq2 : Real.log (2 * ((2^e : ℕ) : ℝ)) = ((e : ℝ)+1)*Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), hlogq]
    ring
  rw [hlogq2] at hlog
  have hcheb := Chebyshev.pi_ge (2^e)
  rw [hlogq] at hcheb
  have hcheb' := (div_le_iff₀ (mul_pos heR hlog2)).mp hcheb
  have hmul : ((((2^e : ℕ) : ℝ) - ((e : ℝ)+1)) * Real.log 2) ≤
      (((((2^e : ℕ).primeCounting : ℝ) * (e : ℝ))) * Real.log 2) := by
    nlinarith [hlog, hcheb']
  exact le_of_mul_le_mul_right hmul hlog2

/-- Chebyshev's upper bound in a form in which `log 2` cancels. -/
theorem eventually_chebyshev_pow_two_upper : ∀ᶠ e : ℕ in atTop,
    (((2^e : ℕ).primeCounting : ℝ) * (e : ℝ)) ≤ 3 * (((2^e : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have ht : Tendsto (fun e : ℕ => (2 : ℝ)^e) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hu := ht.eventually (Chebyshev.eventually_primeCounting_le hlog2)
  filter_upwards [hu, eventually_ge_atTop (1 : ℕ)] with e hupper he
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hcast : (((2^e : ℕ) : ℝ)) = (2 : ℝ)^e := by push_cast; rfl
  have hfloor : ⌊(2 : ℝ)^e⌋₊ = 2^e := by
    rw [← hcast, Nat.floor_natCast]
  have hupper' : (((2^e : ℕ).primeCounting : ℝ)) ≤
      (Real.log 4 + Real.log 2) * ((2 : ℝ)^e) / Real.log ((2 : ℝ)^e) := by
    simpa only [hfloor] using hupper
  have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    have hh := Real.log_pow (2 : ℝ) 2
    norm_num at hh ⊢
    exact hh
  rw [hlog4, Real.log_pow] at hupper'
  have hmul := (le_div_iff₀ (mul_pos heR hlog2)).mp hupper'
  have hmul' : (((((2^e : ℕ).primeCounting : ℝ) * (e : ℝ))) * Real.log 2) ≤
      (3 * ((2 : ℝ)^e)) * Real.log 2 := by nlinarith [hmul]
  have hh := le_of_mul_le_mul_right hmul' hlog2
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh

/-- The exponents at the bottom of the bands tend to infinity. -/
theorem bottom_exponent_tendsto :
    Tendsto (fun n : ℕ => 2*n^2-6) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨max (b+6) 10, ?_⟩
  intro n hn
  have hn10 : 10 ≤ n := (le_max_right _ _).trans hn
  have hb : b+6 ≤ n := (le_max_left _ _).trans hn
  have hs : n ≤ n^2 := by nlinarith
  omega

/-- For all sufficiently large indices, the fixed-ratio band contains at
least `2^(2i²-i)` primes.  This is an unconditional theorem; the band is
not required to be Sidon and no collision estimate is used. -/
theorem primeBand_population : ∀ᶠ i : ℕ in atTop,
    threeEighthsPopulation i ≤ (primeBand i).card := by
  have hu := bottom_exponent_tendsto.eventually eventually_chebyshev_pow_two_upper
  filter_upwards [hu, eventually_ge_atTop (10 : ℕ)] with i hupper hi
  let e := 2*i^2
  let f := e-6
  let q : ℕ := 2^e
  let r : ℕ := 2^f
  let m : ℕ := (primeBand i).card
  have he6 : 6 ≤ e := by dsimp [e]; nlinarith
  have hfe : f+6 = e := by dsimp [f]; omega
  have hepos : 1 ≤ e := by omega
  have hi2 : 6 ≤ i^2 := by nlinarith
  have hfpos : i^2 ≤ f := by dsimp [f, e]; omega
  have hq64 : q = 64*r := by
    dsimp [q, r]
    rw [← hfe, pow_add]
    norm_num [Nat.mul_comm]
  have hq_i : 2^i ≤ q := by
    dsimp [q, e]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith
  have htwo := eight_mul_square_le_two_pow i hi
  have hqlarge : 2*(e+1) ≤ q := by
    dsimp [e] at *
    nlinarith
  have hpi := chebyshev_pow_two_lower e hepos
  change (q : ℝ) - ((e : ℝ)+1) ≤ ((q.primeCounting : ℝ) * (e : ℝ)) at hpi
  have hqlargeR : (2 : ℝ)*((e : ℝ)+1) ≤ q := by exact_mod_cast hqlarge
  have hlower : (q : ℝ) ≤ 2*(e : ℝ)*(q.primeCounting : ℝ) := by nlinarith [hpi, hqlargeR]
  have hupper' : (r.primeCounting : ℝ)*(f : ℝ) ≤ 3*(r : ℝ) := by
    simpa only [r, f, e] using hupper
  have hfR : (i : ℝ)^2 ≤ f := by exact_mod_cast hfpos
  have hupper'' : (r.primeCounting : ℝ)*(i : ℝ)^2 ≤ 3*(r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hfR (show (0 : ℝ) ≤ r.primeCounting by positivity)
    nlinarith
  have hcard : m + r.primeCounting = q.primeCounting := by
    simpa only [m, r, f, e, q, primeBottom, primeTop] using primeBand_card_add i
  have hcardR : (m : ℝ) + r.primeCounting = q.primeCounting := by exact_mod_cast hcard
  have hq64R : (q : ℝ) = 64*(r : ℝ) := by exact_mod_cast hq64
  have heR : (e : ℝ) = 2*(i : ℝ)^2 := by simp [e]
  have hcount : (q : ℝ) ≤ 8*(i : ℝ)^2*(m : ℝ) := by
    have hqnon : (0 : ℝ) ≤ q := by positivity
    rw [heR, ← hcardR] at hlower
    nlinarith [hlower, hupper'', hq64R]
  have htwoR : (8 : ℝ)*(i : ℝ)^2 ≤ (2^i : ℕ) := by exact_mod_cast htwo
  have htwoMul := mul_le_mul_of_nonneg_right htwoR (show (0 : ℝ) ≤ m by positivity)
  have hqcount : (q : ℝ) ≤ ((2^i : ℕ) : ℝ)*(m : ℝ) := by nlinarith [hcount, htwoMul]
  have hi_e : i ≤ e := by dsimp [e]; nlinarith
  have hdecomp : q = 2^i * threeEighthsPopulation i := by
    dsimp [q, e, threeEighthsPopulation]
    rw [← pow_add, Nat.add_sub_cancel' (by nlinarith : i ≤ 2*i^2)]
  have hqnat : q ≤ 2^i*m := by exact_mod_cast hqcount
  rw [hdecomp] at hqnat
  exact Nat.le_of_mul_le_mul_left hqnat (pow_pos (by omega) _)

#print axioms mem_primeBand
#print axioms primeBand_card_add
#print axioms eight_mul_square_le_two_pow
#print axioms chebyshev_pow_two_lower
#print axioms eventually_chebyshev_pow_two_upper
#print axioms primeBand_population

end AgentAK
