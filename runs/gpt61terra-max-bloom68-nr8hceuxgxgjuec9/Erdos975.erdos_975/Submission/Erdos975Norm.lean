import FormalConjecturesUtil
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Finite cubic norm identities for an Erdős 975 test case

These identities are independent of the conjecture and of any analytic
asymptotic.  The cubic algebra is given by `α³ = α + 1`; the coefficient
triples below use the basis `1, α, α²`.
-/

namespace Erdos975Norm

/-- The cubic norm `N(a + bα + cα²)` for `α³ = α + 1`. -/
def norm (a b c : ℤ) : ℤ :=
  a ^ 3 + 2 * a ^ 2 * c - a * b ^ 2 - 3 * a * b * c + a * c ^ 2 +
    b ^ 3 - b * c ^ 2 + c ^ 3

/-- The coefficient vector of the product in `ℤ[α]`. -/
def mul0 (a b c u v w : ℤ) : ℤ := a * u + c * v + b * w
def mul1 (a b c u v w : ℤ) : ℤ := b * u + (a + c) * v + (b + c) * w
def mul2 (a b c u v w : ℤ) : ℤ := c * u + b * v + (a + c) * w

/-- Multiplicativity of the explicit norm, verified as a polynomial identity. -/
theorem norm_mul (a b c u v w : ℤ) :
    norm (mul0 a b c u v w) (mul1 a b c u v w) (mul2 a b c u v w) =
      norm a b c * norm u v w := by
  simp only [norm, mul0, mul1, mul2]
  ring

/-- The norm of `α - n` is the negative of the Selmer cubic. -/
theorem norm_alpha_sub (n : ℤ) : norm (-n) 1 0 = -(n ^ 3 - n - 1) := by
  simp only [norm]
  ring

/-- If the product is `α - n`, the first norm divides the cubic value. -/
theorem product_divides_cubic (a b c u v w n : ℤ)
    (h0 : mul0 a b c u v w = -n)
    (h1 : mul1 a b c u v w = 1)
    (h2 : mul2 a b c u v w = 0) :
    norm a b c ∣ n ^ 3 - n - 1 := by
  have h := norm_mul a b c u v w
  rw [h0, h1, h2, norm_alpha_sub] at h
  refine ⟨-norm u v w, ?_⟩
  linarith

/-- The three maximal minors of the two nonconstant-coordinate rows of the
multiplication matrix. -/
def k1 (a b c : ℤ) : ℤ := (a + c) ^ 2 - b * (b + c)
def k2 (a b c : ℤ) : ℤ := c ^ 2 - a * b
def k3 (a b c : ℤ) : ℤ := b ^ 2 - c * (a + c)

/-- The companion adjugate column. -/
def l1 (a b c : ℤ) : ℤ := k3 a b c
def l2 (a b c : ℤ) : ℤ := a ^ 2 + a * c - b * c
def l3 (a b c : ℤ) : ℤ := k2 a b c

/-- The norm is a linear combination of the minors. -/
theorem norm_as_minors (a b c : ℤ) :
    norm a b c = a * k1 a b c + c * k2 a b c + b * k3 a b c := by
  simp only [norm, k1, k2, k3]
  ring

/-- The two adjugate columns have cross product `norm · (c,b,a+c)`. -/
theorem adjugate_cross (a b c : ℤ) :
    k2 a b c * l3 a b c - k3 a b c * l2 a b c = norm a b c * c ∧
    k3 a b c * l1 a b c - k1 a b c * l3 a b c = norm a b c * b ∧
    k1 a b c * l2 a b c - k2 a b c * l1 a b c = norm a b c * (a + c) := by
  simp only [norm, k1, k2, k3, l1, l2, l3]
  constructor <;> [ring; constructor <;> ring]

/-- The reverse direction of the gcd criterion: if a product has
`α`-coefficient one and `α²`-coefficient zero, the minors admit an explicit
Bézout combination. -/
theorem product_yields_bezout (a b c u v w : ℤ)
    (h1 : mul1 a b c u v w = 1) (h2 : mul2 a b c u v w = 0) :
    k3 u v w * k1 a b c + k2 u v w * k2 a b c +
      l2 u v w * k3 a b c = 1 := by
  have hident : k3 u v w * k1 a b c + k2 u v w * k2 a b c +
      l2 u v w * k3 a b c = (mul1 a b c u v w) ^ 2 -
        mul2 a b c u v w * ((a + c) * u + (b + c) * v + (a + b + c) * w) := by
    simp only [k1, k2, k3, l2, mul1, mul2]
    ring
  rw [h1, h2] at hident
  simpa using hident

/-- Given a Bézout vector for the minors, this is the corresponding root
representative modulo the norm. -/
def root (a b c z1 z2 z3 : ℤ) : ℤ :=
  z1 * l1 a b c + z2 * l2 a b c + z3 * l3 a b c

/-- A Bézout relation on the minors produces an explicit factorization of
`α - root`. In particular the cubic norm divides the cubic at that root. -/
theorem bezout_yields_root (a b c z1 z2 z3 : ℤ)
    (hz : z1 * k1 a b c + z2 * k2 a b c + z3 * k3 a b c = 1) :
    norm a b c ∣ (root a b c z1 z2 z3) ^ 3 - root a b c z1 z2 z3 - 1 := by
  let u := -z2 * (a + c) + z3 * b
  let v := z1 * (a + c) - z3 * c
  let w := -z1 * b + z2 * c
  apply product_divides_cubic a b c u v w (root a b c z1 z2 z3)
  · simp only [mul0, root, l1, l2, l3, k2, k3, u, v, w]
    ring
  · change b * u + (a + c) * v + (b + c) * w = 1
    calc
      _ = z1 * k1 a b c + z2 * k2 a b c + z3 * k3 a b c := by
        simp only [u, v, w, k1, k2, k3]
        ring
      _ = 1 := hz
  · simp only [mul2, u, v, w]
    ring

/-- The residue modulo the cubic norm is independent of the chosen Bézout
vector. -/
theorem bezout_roots_congruent (a b c z1 z2 z3 t1 t2 t3 : ℤ)
    (hz : z1 * k1 a b c + z2 * k2 a b c + z3 * k3 a b c = 1)
    (ht : t1 * k1 a b c + t2 * k2 a b c + t3 * k3 a b c = 1) :
    norm a b c ∣ root a b c z1 z2 z3 - root a b c t1 t2 t3 := by
  let v := (z3 * t2 - z2 * t3) * c + (z1 * t3 - z3 * t1) * b +
    (z2 * t1 - z1 * t2) * (a + c)
  have hident :
      root a b c z1 z2 z3 * (t1 * k1 a b c + t2 * k2 a b c + t3 * k3 a b c) -
      root a b c t1 t2 t3 * (z1 * k1 a b c + z2 * k2 a b c + z3 * k3 a b c) =
        norm a b c * v := by
    simp only [root, l1, l2, l3, k1, k2, k3, norm, v]
    ring
  rw [hz, ht, mul_one, mul_one] at hident
  exact ⟨v, hident⟩

/-- Tangency of the exponent controlling all divisor moments. -/
theorem moment_exponent_tangent (θ : ℝ) :
    1 + 2 * Real.log 2 * (θ - 1) ≤ (2 : ℝ) ^ θ - 1 := by
  have hexp := Real.add_one_le_exp ((θ - 1) * Real.log 2)
  have hpow : (2 : ℝ) ^ θ = 2 * Real.exp ((θ - 1) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq : Real.log 2 * θ = Real.log 2 + (θ - 1) * Real.log 2 := by ring
    rw [heq, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow]
  linarith

#print axioms moment_exponent_tangent
#print axioms norm_mul
#print axioms norm_alpha_sub
#print axioms product_divides_cubic
#print axioms norm_as_minors
#print axioms adjugate_cross
#print axioms product_yields_bezout
#print axioms bezout_yields_root
#print axioms bezout_roots_congruent

end Erdos975Norm
