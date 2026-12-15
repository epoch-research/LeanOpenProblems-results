import Mathlib
import FormalConjecturesForMathlib.NumberTheory.Carmichael

/-!
# First-order global product carries

Finite algebraic ingredients only.  This module does not import the Erdős
specification and does not claim any asymptotic counting theorem.
-/

open scoped BigOperators

namespace GlobalCarry1057

open UniqueFactorizationMonoid

/-- If `lambda = g*r`, the first-layer modulus `g * radical r`
    lies between the radical and all of `lambda` in the divisibility order. -/
theorem first_layer_modulus_sandwich (g r : ℕ) :
    radical (g * r) ∣ g * radical r ∧ g * radical r ∣ g * r := by
  constructor
  · exact radical_mul_dvd.trans (Nat.mul_dvd_mul_right radical_dvd_self (radical r))
  · exact Nat.mul_dvd_mul_left g radical_dvd_self

/-- A product with square-zero perturbation has precisely its linear term. -/
theorem square_zero_product {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (t : R) (f : ι → R) (ht : t ^ 2 = 0) :
    (∏ i ∈ s, (1 + t * f i)) = 1 + t * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    calc
      (1 + t * f i) * (1 + t * ∑ j ∈ s, f j) =
          1 + t * (f i + ∑ j ∈ s, f j) +
            t ^ 2 * (f i * ∑ j ∈ s, f j) := by ring
      _ = 1 + t * (f i + ∑ j ∈ s, f j) := by rw [ht]; simp

/-- Uniform first-order product expansion modulo `q*t` when `q | t`. -/
theorem product_mod_first_order {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℕ) (q t : ℕ) (hqt : q ∣ t) :
    (∏ i ∈ s, (1 + t * a i)) ≡ 1 + t * ∑ i ∈ s, a i [MOD q * t] := by
  have hdiv : q * t ∣ t ^ 2 := by
    simpa [pow_two] using Nat.mul_dvd_mul_right hqt t
  have hzero : (t : ZMod (q * t)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_prod, Nat.cast_sum] using
    (square_zero_product s (t : ZMod (q * t)) (fun i ↦ (a i : ZMod (q * t))) hzero)

/-- If the product is one modulo `q*t`, its first-order coefficient sums
    to zero modulo `q`.  This is the carry constraint; `q` need not be prime. -/
theorem first_order_carry {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℕ) (q t : ℕ) (hqt : q ∣ t) (ht0 : t ≠ 0)
    (hprod : (∏ i ∈ s, (1 + t * a i)) ≡ 1 [MOD q * t]) :
    q ∣ ∑ i ∈ s, a i := by
  have hlinear : 1 + t * ∑ i ∈ s, a i ≡ 1 [MOD q * t] :=
    (product_mod_first_order s a q t hqt).symm.trans hprod
  have hmul : t * (∑ i ∈ s, a i) ≡ t * 0 [MOD t * q] := by
    have hlinear' : 1 + t * ∑ i ∈ s, a i ≡ 1 + 0 [MOD q * t] := by
      simpa using hlinear
    have h' := (Nat.ModEq.refl (n := q * t) 1).add_left_cancel hlinear'
    simpa [Nat.mul_comm] using h'
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.mul_left_cancel' ht0 hmul)

/-- If the common odd factor is coprime to `q`, it can be removed from
    the leading coefficient of the global product. -/
theorem common_factor_carry {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℕ) (q t A : ℕ) (hqt : q ∣ t) (ht0 : t ≠ 0)
    (hcop : q.Coprime A)
    (hprod : (∏ i ∈ s, (1 + t * (A * a i))) ≡ 1 [MOD q * t]) :
    q ∣ ∑ i ∈ s, a i := by
  have h := first_order_carry s (fun i ↦ A * a i) q t hqt ht0 hprod
  rw [← Finset.mul_sum] at h
  exact hcop.dvd_of_dvd_mul_left h

/-- The coefficient terms from nonminimal factors vanish modulo `q`,
    so only the selected minimal layer remains. -/
theorem selected_layer_carry {ι : Type*} [DecidableEq ι]
    (s u : Finset ι) (a : ι → ℕ) (q t A : ℕ) (hu : u ⊆ s)
    (hqt : q ∣ t) (ht0 : t ≠ 0) (hcop : q.Coprime A)
    (hrest : ∀ i ∈ s \ u, q ∣ a i)
    (hprod : (∏ i ∈ s, (1 + t * (A * a i))) ≡ 1 [MOD q * t]) :
    q ∣ ∑ i ∈ u, a i := by
  have hsum := common_factor_carry s a q t A hqt ht0 hcop hprod
  have hother : q ∣ ∑ i ∈ s \ u, a i := Finset.dvd_sum hrest
  rw [← Finset.sum_sdiff hu] at hsum
  exact (Nat.dvd_add_iff_right hother).mpr hsum

/-- Prime-power form of the selected-layer condition. -/
theorem prime_power_first_layer {ι : Type*} [DecidableEq ι]
    (s u : Finset ι) (a : ι → ℕ) (q b A : ℕ) (hu : u ⊆ s)
    (hq : 0 < q) (hb : 0 < b) (hcop : q.Coprime A)
    (hrest : ∀ i ∈ s \ u, q ∣ a i)
    (hprod : (∏ i ∈ s, (1 + q ^ b * (A * a i))) ≡ 1 [MOD q ^ (b + 1)]) :
    q ∣ ∑ i ∈ u, a i := by
  have hqt : q ∣ q ^ b := dvd_pow_self q (by omega)
  have ht0 : q ^ b ≠ 0 := pow_ne_zero b (by omega)
  apply selected_layer_carry s u a q (q ^ b) A hu hqt ht0 hcop hrest
  simpa [pow_succ, Nat.mul_comm] using hprod

/-- Carrier factors congruent to one modulo `q` can be dropped from the
    simultaneous product condition, without any cancellation hypothesis. -/
theorem carrier_complement_identity {ι : Type*} [DecidableEq ι]
    (s c : Finset ι) (f : ι → ℕ) (q : ℕ) (hcsub : c ⊆ s)
    (hc : ∀ i ∈ c, f i ≡ 1 [MOD q])
    (hprod : (∏ i ∈ s, f i) ≡ 1 [MOD q]) :
    (∏ i ∈ s \ c, f i) ≡ 1 [MOD q] := by
  have hcar : (∏ i ∈ c, f i) ≡ 1 [MOD q] := by
    simpa using (Nat.ModEq.prod (s := c) (f := f) (g := fun _ ↦ 1) hc)
  have heq : (∏ i ∈ s, f i) ≡ (∏ i ∈ s \ c, f i) [MOD q] := by
    have h := hcar.mul_left (∏ i ∈ s \ c, f i)
    rw [Finset.prod_sdiff hcsub] at h
    simpa using h
  exact heq.symm.trans hprod

/-- Two private shifted prime powers obey a determinant divisibility.
    Both equations are used simultaneously; no independence is assumed. -/
theorem two_private_shift_divisibility (H c d x y α β : ℕ)
    (h1 : α * x = H + c * y) (h2 : β * y = H + d * x) :
    x ∣ H * (β + c) := by
  have hβ := congrArg (fun z : ℕ ↦ β * z) h1
  have hc := congrArg (fun z : ℕ ↦ c * z) h2
  have heq : α * β * x = c * d * x + H * (β + c) := by
    nlinarith [hβ, hc]
  have hmul : x ∣ c * d * x := dvd_mul_left x (c * d)
  have htotal : x ∣ c * d * x + H * (β + c) := by
    rw [← heq]
    exact dvd_mul_left x (α * β)
  exact (Nat.dvd_add_iff_right hmul).mpr htotal

/-- The private prime-power is coprime to the core minus one.  This is a
    consequence of the carrier-complement congruence, not an extra assumption. -/
theorem private_shift_core_coprime (q e H m C y : ℕ)
    (hq : q.Prime) (he : 0 < e) (hm : m = H + 1)
    (hC : ¬q ∣ C) (hy : ¬q ∣ y)
    (hx : q ^ e ∣ H + m * C * y) : (q ^ e).Coprime H := by
  have hqpow : q ∣ q ^ e := dvd_pow_self q (by omega)
  have hqsum : q ∣ H + m * C * y := hqpow.trans hx
  have hnot : ¬q ∣ H := by
    intro hqH
    have hqprod : q ∣ m * C * y := (Nat.dvd_add_iff_right hqH).mpr hqsum
    have hqm : ¬ q ∣ m := by
      intro hqm
      have hq1 : q ∣ 1 := (Nat.dvd_add_iff_right hqH).mpr (by simpa [hm] using hqm)
      exact hq.not_dvd_one hq1
    rcases hq.dvd_mul.mp hqprod with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact hqm h
      · exact hC h
    · exact hy h
  exact Nat.Coprime.pow_left e ((hq.coprime_iff_not_dvd).mpr hnot)

/-- The coprimality strengthens the simultaneous determinant equation. -/
theorem two_private_shift_strong_divisibility (H c d x y α β : ℕ)
    (h1 : α * x = H + c * y) (h2 : β * y = H + d * x)
    (hcop : x.Coprime H) : x ∣ β + c :=
  hcop.dvd_of_dvd_mul_left (two_private_shift_divisibility H c d x y α β h1 h2)

/-- The common shift factor is reused by the determinant parameter as well.
    In particular, `h/A` rather than `h` is the counting variable. -/
theorem private_shift_common_factor_reuse (A H c d x y β h : ℕ)
    (hH : A ∣ H) (hc : A ∣ c) (hd : A ∣ d)
    (hx : A.Coprime x) (hy : A.Coprime y)
    (h1 : h * x = β + c) (h2 : β * y = H + d * x) :
    A ∣ β ∧ A ∣ h := by
  have hβy : A ∣ β * y := by
    rw [h2]
    exact dvd_add hH (dvd_mul_of_dvd_left hd x)
  have hβ : A ∣ β := hy.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using hβy)
  have hhx : A ∣ h * x := by rw [h1]; exact dvd_add hβ hc
  have hh : A ∣ h := hx.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using hhx)
  exact ⟨hβ, hh⟩

/-- Once `β + c = h*x`, a bounded `h` produces a divisor factorization
    from which both private powers can be recovered. -/
theorem private_shift_factorization (H c d x y β h : ℕ)
    (h1 : h * x = β + c) (h2 : β * y = H + d * x)
    (hH : 0 < H) (hh : 0 < h) :
    d < h * y ∧ β * (h * y - d) = c * d + h * H := by
  have hh2 := congrArg (fun z : ℕ ↦ h * z) h2
  have hd1 := congrArg (fun z : ℕ ↦ d * z) h1
  have hid : β * (h * y) = β * d + c * d + h * H := by nlinarith [hh2, hd1]
  have hpositive : 0 < h * H := Nat.mul_pos hh hH
  have hle : d < h * y := by
    by_contra hn
    have hle : h * y ≤ d := by omega
    have hprod : β * (h * y) ≤ β * d := Nat.mul_le_mul_left β hle
    omega
  constructor
  · exact hle
  · have heq : h * y = d + (h * y - d) := by omega
    rw [heq, Nat.mul_add] at hid
    omega

/-- In the one-core case, the private-power congruence is affine in the
    common shift factor, after the coprime factor is canceled. -/
theorem private_first_affine (A s t x y : ℕ) (hcop : x.Coprime A)
    (h : x ∣ A * s + (1 + A * s) * (A * t) * y) :
    (s + t * y) + (s * t * y) * A ≡ 0 [MOD x] := by
  have hv : x ∣ A * (s + (1 + A * s) * t * y) := by
    convert h using 1; ring
  have hq : x ∣ s + (1 + A * s) * t * y := hcop.dvd_of_dvd_mul_left hv
  have hq' : x ∣ (s + t * y) + (s * t * y) * A := by
    convert hq using 1; ring
  exact Nat.modEq_zero_iff_dvd.mpr hq'

/-- Two simultaneous invertible affine congruences determine the common
    parameter modulo the product, a CRT step for the three-factor case. -/
theorem two_affine_CRT_unique (x y ux uy vx vy A A' : ℕ)
    (hxy : x.Coprime y) (hx : x.Coprime ux) (hy : y.Coprime uy)
    (hx1 : vx + ux * A ≡ 0 [MOD x])
    (hx2 : vx + ux * A' ≡ 0 [MOD x])
    (hy1 : vy + uy * A ≡ 0 [MOD y])
    (hy2 : vy + uy * A' ≡ 0 [MOD y]) : A ≡ A' [MOD x * y] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul hxy).mp
  constructor
  · have hm := (Nat.ModEq.refl (n := x) vx).add_left_cancel (hx1.trans hx2.symm)
    exact Nat.ModEq.cancel_left_of_coprime hx hm
  · have hm := (Nat.ModEq.refl (n := y) vy).add_left_cancel (hy1.trans hy2.symm)
    exact Nat.ModEq.cancel_left_of_coprime hy hm

/-- A concrete three-prime Korselt certificate and private-pair factorization. -/
theorem private_pair_example :
    Nat.Prime 5 ∧ Nat.Prime 29 ∧ Nat.Prime 73 ∧
    5 * 29 * 73 = 10585 ∧ Nat.lcm (Nat.lcm 4 28) 72 = 504 ∧
    504 ∣ 10585 - 1 ∧
    52 * 7 = 4 + 40 * 9 ∧ 16 * 9 = 4 + 20 * 7 ∧
    8 * 7 = 16 + 40 ∧ 16 * (8 * 9 - 20) = 40 * 20 + 8 * 4 := by
  norm_num

/-- A non-Carmichael product can satisfy every first-level condition in its
    2- and 3-primary shifts.  It fails the full 2- and 3-power conditions. -/
theorem first_layer_counterexample :
    Nat.Prime 5 ∧ Nat.Prime 17 ∧ Nat.Prime 37 ∧
    5 * 17 * 37 = 3145 ∧
    Nat.lcm (Nat.lcm 4 16) 36 = 144 ∧
    Nat.Coprime 3145 144 ∧
    8 ∣ 3145 - 1 ∧ 3 ∣ 3145 - 1 ∧
    2 ∣ (1 + 9) ∧ 3 ∣ 5 * 17 - 1 ∧
    ¬ (16 ∣ 3145 - 1) ∧ ¬ (9 ∣ 3145 - 1) := by
  norm_num

/-- The same example has common shift `4` and first-layer modulus `24`. -/
theorem counterexample_first_layer_modulus :
    Nat.gcd (Nat.gcd 4 16) 36 = 4 ∧ radical (36 : ℕ) = 6 ∧
    4 * radical (36 : ℕ) = 24 ∧ 24 ∣ 3145 - 1 := by
  have hp : (36 : ℕ).primeFactors = {2, 3} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hprim, hd, _⟩
      have hle : p ≤ 36 := Nat.le_of_dvd (by norm_num) hd
      interval_cases p <;> norm_num at *
    · rintro (rfl | rfl) <;> norm_num
  norm_num [Nat.radical_eq_prod_primeFactors, hp]

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 4000 in
/-- A direct base-2 witness proves that the displayed example is not a
    Carmichael number under the project's actual definition. -/
theorem not_carmichael_3145 : ¬ IsCarmichael 3145 := by
  intro hc
  have hp : Nat.ProbablePrime 3145 2 := (hc 2 (by norm_num) (by norm_num)).1
  have hm := (Nat.probablePrime_iff_modEq 3145 (b := 2) (by norm_num)).mp hp
  have hfalse : ¬ ((2 : ℕ) ^ 3144 ≡ 1 [MOD 3145]) := by decide
  exact hfalse (by simpa using hm)

/-- Prime-power omissions for the three factors of 3145. -/
def exampleOmissions (m : ℕ) : Finset ℕ :=
  ({5, 17, 37} : Finset ℕ).filter (fun p ↦ ¬m ∣ p - 1)

/-- The counterexample also passes the entire no-singleton hierarchy. -/
theorem counterexample_all_omissions (q e : ℕ) (hq : q.Prime) (he : 0 < e)
    (hd : q ^ e ∣ 144) : (exampleOmissions (q ^ e)).card ≠ 1 := by
  have hqd : q ∣ 144 := (dvd_pow_self q (by omega)).trans hd
  have hf : q ∣ (2 : ℕ) ^ 4 * 3 ^ 2 := by norm_num at hqd ⊢; exact hqd
  have hq23 : q = 2 ∨ q = 3 := by
    rcases hq.dvd_mul.mp hf with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
  rcases hq23 with rfl | rfl
  · have he4 : e ≤ 4 := by
      by_contra h
      have hh : (2 : ℕ) ^ 5 ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
      have hh' := hh.trans hd
      norm_num at hh'
    interval_cases e <;> norm_num at * <;> decide
  · have he2 : e ≤ 2 := by
      by_contra h
      have hh : (3 : ℕ) ^ 3 ∣ 3 ^ e := Nat.pow_dvd_pow 3 (by omega)
      have hh' := hh.trans hd
      norm_num at hh'
    interval_cases e <;> norm_num at * <;> decide

#print axioms first_layer_modulus_sandwich
#print axioms square_zero_product
#print axioms product_mod_first_order
#print axioms first_order_carry
#print axioms common_factor_carry
#print axioms selected_layer_carry
#print axioms prime_power_first_layer
#print axioms carrier_complement_identity
#print axioms two_private_shift_divisibility
#print axioms private_shift_core_coprime
#print axioms two_private_shift_strong_divisibility
#print axioms private_shift_common_factor_reuse
#print axioms private_shift_factorization
#print axioms private_first_affine
#print axioms two_affine_CRT_unique
#print axioms private_pair_example
#print axioms first_layer_counterexample
#print axioms counterexample_first_layer_modulus
#print axioms counterexample_all_omissions
#print axioms not_carmichael_3145

end GlobalCarry1057
