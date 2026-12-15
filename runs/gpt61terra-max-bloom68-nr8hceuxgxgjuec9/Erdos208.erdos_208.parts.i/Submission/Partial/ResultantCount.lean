import Submission.Partial.FivePointGeometry
import Submission.Partial.DivisorBound

/-! A finite divisor-count bound for the nondividing linear auxiliary-curve
case. It does not supply a height bound for the resultant. -/
namespace Independent208ResultantCount
open Independent208FivePointGeometry

/-- If B is nonconstant and its resultant with A is nonzero, each distinct
root on `A(d)+B(d)k=0` maps injectively to an integer divisor of that resultant. -/
theorem roots_on_nondegenerate_curve_le_divisors
    (S : Finset ℤ) (k : ℤ → ℤ) (a₀ a₁ a₂ b₀ b₁ : ℤ)
    (hb₁ : b₁ ≠ 0) (hR : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 ≠ 0)
    (hcurve : ∀ d ∈ S, a₀+a₁*d+a₂*d^2+(b₀+b₁*d)*k d = 0) :
    S.card ≤ (a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2).divisors.card := by
  apply Finset.card_le_card_of_injOn (fun d => b₀+b₁*d)
  · intro d hd
    apply Int.mem_divisors.mpr
    exact ⟨resultant_dvd a₀ a₁ a₂ b₀ b₁ d (k d) (hcurve d hd), hR⟩
  · intro x hx y hy heq
    have hm : b₁*x = b₁*y := by linarith only [heq]
    exact mul_left_cancel₀ hb₁ hm

/-- The signed divisor count is exactly twice the positive divisor count. -/
theorem signed_divisors_card (R : ℤ) :
    R.divisors.card = 2*R.natAbs.divisors.card := by
  unfold Int.divisors
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map]
  omega

/-- The same count stated with the usual natural divisor function. -/
theorem roots_on_nondegenerate_curve_le_twice_divisors
    (S : Finset ℤ) (k : ℤ → ℤ) (a₀ a₁ a₂ b₀ b₁ : ℤ)
    (hb₁ : b₁ ≠ 0) (hR : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 ≠ 0)
    (hcurve : ∀ d ∈ S, a₀+a₁*d+a₂*d^2+(b₀+b₁*d)*k d = 0) :
    S.card ≤ 2*(a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2).natAbs.divisors.card := by
  simpa only [signed_divisors_card] using
    roots_on_nondegenerate_curve_le_divisors S k a₀ a₁ a₂ b₀ b₁ hb₁ hR hcurve

/-- A power of the number of roots is bounded linearly by the absolute
resultant, with an explicit constant depending only on the power. -/
theorem roots_on_nondegenerate_curve_pow_le
    (q : ℕ) (S : Finset ℤ) (k : ℤ → ℤ) (a₀ a₁ a₂ b₀ b₁ : ℤ)
    (hb₁ : b₁ ≠ 0) (hR : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 ≠ 0)
    (hcurve : ∀ d ∈ S, a₀+a₁*d+a₂*d^2+(b₀+b₁*d)*k d = 0) :
    S.card^q ≤ (2^q * ((q.factorial * 2^q)^(2^q))) *
      (a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2).natAbs := by
  let R : ℤ := a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2
  have hR' : R ≠ 0 := hR
  have hR0 : R.natAbs ≠ 0 := by simpa using hR'
  have hcount : S.card ≤ 2*R.natAbs.divisors.card :=
    roots_on_nondegenerate_curve_le_twice_divisors S k a₀ a₁ a₂ b₀ b₁ hb₁ hR hcurve
  have hdiv := Independent208DivisorBound.divisor_card_pow_le q R.natAbs hR0
  calc
    S.card^q ≤ (2*R.natAbs.divisors.card)^q := Nat.pow_le_pow_left hcount q
    _ = 2^q*R.natAbs.divisors.card^q := by rw [mul_pow]
    _ ≤ 2^q * (((q.factorial * 2^q)^(2^q))*R.natAbs) := Nat.mul_le_mul_left _ hdiv
    _ = (2^q * ((q.factorial * 2^q)^(2^q))) * R.natAbs := by ring

/-- A uniform coefficient bound gives a cubic bound on the resultant. -/
theorem resultant_abs_le_of_coefficient_bound (a₀ a₁ a₂ b₀ b₁ : ℤ) (M : ℝ)
    (hM : 0 ≤ M)
    (ha₀ : |(a₀ : ℝ)| ≤ M) (ha₁ : |(a₁ : ℝ)| ≤ M) (ha₂ : |(a₂ : ℝ)| ≤ M)
    (hb₀ : |(b₀ : ℝ)| ≤ M) (hb₁ : |(b₁ : ℝ)| ≤ M) :
    |((a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 : ℤ) : ℝ)| ≤ 3*M^3 := by
  have h0 : |(a₂ : ℝ)*(b₀ : ℝ)^2| ≤ M^3 := by
    rw [abs_mul, abs_pow]
    calc
      _ ≤ M*M^2 := by gcongr
      _ = M^3 := by ring
  have h1 : |(a₁ : ℝ)*(b₀ : ℝ)*(b₁ : ℝ)| ≤ M^3 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ M*M*M := by gcongr
      _ = M^3 := by ring
  have h2 : |(a₀ : ℝ)*(b₁ : ℝ)^2| ≤ M^3 := by
    rw [abs_mul, abs_pow]
    calc
      _ ≤ M*M^2 := by gcongr
      _ = M^3 := by ring
  push_cast
  have hsub := abs_sub ((a₂ : ℝ)*(b₀ : ℝ)^2) ((a₁ : ℝ)*(b₀ : ℝ)*(b₁ : ℝ))
  have hadd := abs_add_le ((a₂ : ℝ)*(b₀ : ℝ)^2-(a₁ : ℝ)*(b₀ : ℝ)*(b₁ : ℝ))
    ((a₀ : ℝ)*(b₁ : ℝ)^2)
  linarith

/-- Nondegenerate auxiliary curves of bounded height have a uniformly
subpolynomial number of integer roots. -/
theorem roots_pow_le_of_coefficient_bound
    (q : ℕ) (S : Finset ℤ) (k : ℤ → ℤ) (a₀ a₁ a₂ b₀ b₁ : ℤ) (M : ℝ)
    (hb₁ : b₁ ≠ 0) (hR : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 ≠ 0)
    (hcurve : ∀ d ∈ S, a₀+a₁*d+a₂*d^2+(b₀+b₁*d)*k d = 0)
    (hM : 0 ≤ M)
    (ha₀ : |(a₀ : ℝ)| ≤ M) (ha₁ : |(a₁ : ℝ)| ≤ M) (ha₂ : |(a₂ : ℝ)| ≤ M)
    (hb₀ : |(b₀ : ℝ)| ≤ M) (hb₁b : |(b₁ : ℝ)| ≤ M) :
    (S.card : ℝ)^q ≤ ((2^q * ((q.factorial * 2^q)^(2^q)) : ℕ) : ℝ) * (3*M^3) := by
  let R : ℤ := a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2
  have hcount := roots_on_nondegenerate_curve_pow_le q S k a₀ a₁ a₂ b₀ b₁ hb₁ hR hcurve
  have hcount' : (S.card : ℝ)^q ≤
      ((2^q * ((q.factorial * 2^q)^(2^q)) : ℕ) : ℝ) * (R.natAbs : ℝ) := by
    exact_mod_cast hcount
  have hbound := resultant_abs_le_of_coefficient_bound a₀ a₁ a₂ b₀ b₁ M
    hM ha₀ ha₁ ha₂ hb₀ hb₁b
  have hbound' : (R.natAbs : ℝ) ≤ 3*M^3 := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hbound
  exact hcount'.trans (mul_le_mul_of_nonneg_left hbound' (Nat.cast_nonneg _))

end Independent208ResultantCount
