import Submission.AgentAK_Primes

/-!
# Variable precision at the critical quadratic ratio

The prime exponent is `2 i^4` and the precision exponent is
`ceil((1+sqrt 2)*2 i^4) + 10 i^3`.  The cubic correction is unbounded but
lower order.  Prime populations are reused from the Chebyshev band at
index `i²`.
-/

open Filter
open AgentAK

namespace AgentAKLim

/-- Prime exponent, written separately to simplify later inequalities. -/
def primeExponent (i : ℕ) : ℕ := 2*i^4

def primeTop (i : ℕ) : ℕ := AgentAK.primeTop (i^2)
def primeBottom (i : ℕ) : ℕ := AgentAK.primeBottom (i^2)
def primeBand (i : ℕ) : Finset ℕ := AgentAK.primeBand (i^2)

def limPopulation (i : ℕ) : ℕ := AgentAK.threeEighthsPopulation (i^2)

/-- Variable integer precision with positive cubic slack. -/
noncomputable def precisionExponent (i : ℕ) : ℕ :=
  ⌈(1 + Real.sqrt 2) * (primeExponent i : ℝ)⌉₊ + 10*i^3

noncomputable def limCutoff (i : ℕ) : ℕ := 2^(precisionExponent i + 2*i)

theorem primeTop_eq_pow (i : ℕ) : primeTop i = 2^(primeExponent i) := by
  unfold primeTop AgentAK.primeTop primeExponent
  congr 1
  ring

theorem primeBottom_eq_pow (i : ℕ) : primeBottom i = 2^(primeExponent i-6) := by
  unfold primeBottom AgentAK.primeBottom primeExponent
  have h : (i^2)^2 = i^4 := by ring
  rw [h]

theorem limPopulation_eq_pow (i : ℕ) : limPopulation i = 2^(primeExponent i-i^2) := by
  unfold limPopulation AgentAK.threeEighthsPopulation primeExponent
  have h : (i^2)^2 = i^4 := by ring
  rw [h]

theorem mem_primeBand (i p : ℕ) :
    p ∈ primeBand i ↔ p.Prime ∧ primeBottom i < p ∧ p ≤ primeTop i := by
  exact AgentAK.mem_primeBand (i^2) p

theorem primeExponent_strictMono : StrictMono primeExponent := by
  intro i j hij
  unfold primeExponent
  have h := Nat.pow_lt_pow_left hij (by norm_num : (4 : ℕ) ≠ 0)
  omega

theorem sqrt_two_lt_two : Real.sqrt 2 < (2 : ℝ) :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem precisionExponent_zero : precisionExponent 0 = 0 := by
  simp [precisionExponent, primeExponent]

/-- Both sides of the natural ceiling, with its cubic term kept exact. -/
theorem precisionExponent_lower (i : ℕ) :
    (1+Real.sqrt 2)*(primeExponent i : ℝ) + 10*(i : ℝ)^3 ≤ precisionExponent i := by
  have hh := Nat.le_ceil ((1+Real.sqrt 2)*(primeExponent i : ℝ))
  simp only [precisionExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  linarith

theorem precisionExponent_upper (i : ℕ) :
    (precisionExponent i : ℝ) <
      (1+Real.sqrt 2)*(primeExponent i : ℝ) + 10*(i : ℝ)^3 + 1 := by
  have hh := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
    (1+Real.sqrt 2)*(primeExponent i : ℝ) by positivity)
  simp only [precisionExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  linarith

/-- The exponent is strictly increasing and hence its successive
subtractions are legitimate mixed-radix block widths. -/
theorem precisionExponent_strictMono : StrictMono precisionExponent := by
  intro i j hij
  have hexp : primeExponent i ≤ primeExponent j :=
    (primeExponent_strictMono hij).le
  have hexpR : (primeExponent i : ℝ) ≤ primeExponent j := by exact_mod_cast hexp
  have hceil := Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left hexpR
    (show (0 : ℝ) ≤ 1+Real.sqrt 2 by positivity))
  have hcube := Nat.pow_lt_pow_left hij (by norm_num : (3 : ℕ) ≠ 0)
  unfold precisionExponent
  omega

/-- This coarse precision inequality supplies same-stage prime-product
uniqueness. -/
theorem precisionExponent_ge_twice (i : ℕ) :
    2*primeExponent i + 10*i^3 ≤ precisionExponent i := by
  have hlow := precisionExponent_lower i
  have hsqrt := Real.one_lt_sqrt_two.le
  have hmul := mul_le_mul_of_nonneg_right hsqrt (show (0 : ℝ) ≤ primeExponent i by positivity)
  have hreal : ((2*primeExponent i + 10*i^3 : ℕ) : ℝ) ≤ precisionExponent i := by
    push_cast
    nlinarith
  exact_mod_cast hreal

/-- Chebyshev at index `i²` gives the entire prime reservoir. -/
theorem primeBand_population : ∀ᶠ i : ℕ in atTop,
    limPopulation i ≤ (primeBand i).card := by
  have hsquare : Tendsto (fun i : ℕ => i^2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨max b 1, ?_⟩
    intro i hi
    have hb : b ≤ i := (le_max_left _ _).trans hi
    have hi1 : 1 ≤ i := (le_max_right _ _).trans hi
    have hsq : i ≤ i^2 := by nlinarith
    omega
  exact hsquare.eventually AgentAK.primeBand_population

#print axioms primeTop_eq_pow
#print axioms primeBottom_eq_pow
#print axioms limPopulation_eq_pow
#print axioms precisionExponent_lower
#print axioms precisionExponent_upper
#print axioms precisionExponent_strictMono
#print axioms precisionExponent_ge_twice
#print axioms primeBand_population

end AgentAKLim
