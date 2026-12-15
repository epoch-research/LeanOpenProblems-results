/-
Copyright (c) 2024 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the Mathlib LICENSE.
Authors of the original FLT-for-three descent in Mathlib: Riccardo Brasca,
Sanyam Gupta, Omar Haddad, David Lowry-Duda, Lorenzo Luccioli,
Pietro Monticone, Alexis Saurin, Florent Schaffhauser.

The Eisenstein factorization and unit descent below adapt the corresponding
formalization in Mathlib/NumberTheory/FLT/Three.lean to the ramified twist.
-/
import Mathlib

/-!
# A ramified Eisenstein descent: three is not a sum of two rational cubes

Write `η` for a primitive cube root of unity and `λ = η - 1`.  We descend
on the λ-multiplicity of `c` in the equation
`a^3 + b^3 = u * λ^2 * c^3`, with `u` an arbitrary unit, `c ≠ 0`,
`a,b` coprime and both λ-units.  Unit cubes are ±1 modulo λ⁴, forcing
`λ ∣ c`.  Factoring the three linear terms and extracting their cubes
constructs a new solution with λ-multiplicity one less; Kummer's unit lemma
controls the intervening unit.  Since `3 = -η² * λ²`, clearing denominators
and removing the common integer gcd prove the rational statement.

This file does not assert the length-four Erdős statement.
-/

namespace Erdos672CubicThreeTwist
open NumberField IsCyclotomicExtension.Rat.Three

variable {K : Type*} [Field K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
local notation3 "η" => (IsPrimitiveRoot.isUnit (hζ.toInteger_isPrimitiveRoot) (by decide)).unit
local notation3 "λ" => hζ.toInteger - 1

section Local
variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- If the sum of two lambda-unit cubes is divisible by lambda, it is
already divisible by lambda to the fourth power. -/
lemma lambda_pow_four_dvd_sum_cubes {a b : 𝓞 K}
    (ha : ¬ λ ∣ a) (hb : ¬ λ ∣ b) (hs : λ ∣ a^3+b^3) :
    λ^4 ∣ a^3+b^3 := by
  have hp : λ ∣ λ^4 := dvd_pow_self _ (by decide)
  have hnt : ¬ λ ∣ (2:𝓞 K) := by
    have hζ' : IsPrimitiveRoot ζ (3^1) := by simpa using hζ
    exact hζ'.toInteger_sub_one_not_dvd_two (by decide)
  rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ ha with ha1 | ha1 <;>
  rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ hb with hb1 | hb1
  · exfalso
    apply hnt
    have ht := dvd_sub (dvd_sub hs (dvd_trans hp ha1)) (dvd_trans hp hb1)
    convert ht using 1 <;> ring
  · have ht := dvd_add ha1 hb1
    convert ht using 1 <;> ring
  · have ht := dvd_add ha1 hb1
    convert ht using 1 <;> ring
  · exfalso
    apply hnt
    have ht := dvd_sub (dvd_sub hs (dvd_trans hp ha1)) (dvd_trans hp hb1)
    have ht' : λ ∣ -(2:𝓞 K) := by convert ht using 1 <;> ring
    exact dvd_neg.mp ht'

/-- For the ramified cubic twist, a nonzero solution with unit first
coordinates necessarily has its third coordinate divisible by lambda. -/
lemma lambda_dvd_c_of_twisted_cubes (a b c : 𝓞 K) (u : (𝓞 K)ˣ)
    (ha : ¬ λ ∣ a) (hb : ¬ λ ∣ b)
    (H : a^3+b^3=(u:𝓞 K)*λ^2*c^3) : λ ∣ c := by
  have hdiv : λ ∣ a^3+b^3 := by
    rw [H]
    exact ⟨(u:𝓞 K)*λ*c^3,by ring⟩
  have h4 := lambda_pow_four_dvd_sum_cubes hζ ha hb hdiv
  rw [H, mul_assoc] at h4
  have h4' : λ^4 ∣ λ^2*c^3 := (IsUnit.dvd_mul_left u.isUnit).mp h4
  have h2 : λ^2 ∣ c^3 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hζ.zeta_sub_one_prime'.ne_zero)).mp
    simpa only [← pow_add] using h4'
  exact hζ.zeta_sub_one_prime'.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by decide)) h2)

end Local

/-- A solution of the ramified cubic twist with coprime, λ-unit first
coordinates.  The extra condition `λ ∣ c` is automatic by the local lemma. -/
structure Solution' where
  a : 𝓞 K
  b : 𝓞 K
  c : 𝓞 K
  u : (𝓞 K)ˣ
  ha : ¬ λ ∣ a
  hb : ¬ λ ∣ b
  hc : c ≠ 0
  coprime : IsCoprime a b
  hcdvd : λ ∣ c
  H : a ^ 3 + b ^ 3 = u * λ ^ 2 * c ^ 3
attribute [nolint docBlame] Solution'.a
attribute [nolint docBlame] Solution'.b
attribute [nolint docBlame] Solution'.c
attribute [nolint docBlame] Solution'.u

/-- `Solution` is the same as `Solution'` with the additional assumption that `λ ^ 2 ∣ a + b`. -/
structure Solution extends Solution' hζ where
  hab : λ ^ 2 ∣ a + b

variable {hζ}
variable (S : Solution hζ) (S' : Solution' hζ)

section IsCyclotomicExtension

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- For any `S' : Solution'`, the multiplicity of `λ` in `S'.c` is finite. -/
lemma Solution'.multiplicity_lambda_c_finite :
    FiniteMultiplicity (hζ.toInteger - 1) S'.c :=
  .of_not_isUnit hζ.zeta_sub_one_prime'.not_isUnit S'.hc

/-- Given `S' : Solution'`, `S'.multiplicity` is the multiplicity of `λ` in `S'.c`, as a natural
number. -/
noncomputable def Solution'.multiplicity :=
  _root_.multiplicity (hζ.toInteger - 1) S'.c

/-- Given `S : Solution`, `S.multiplicity` is the multiplicity of `λ` in `S.c`, as a natural
number. -/
noncomputable def Solution.multiplicity := S.toSolution'.multiplicity

/-- We say that `S : Solution` is minimal if for all `S₁ : Solution`, the multiplicity of `λ` in
`S.c` is less or equal than the multiplicity in `S₁.c`. -/
def Solution.isMinimal : Prop := ∀ (S₁ : Solution hζ), S.multiplicity ≤ S₁.multiplicity

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
include S in
/-- If there is a solution then there is a minimal one. -/
lemma Solution.exists_minimal : ∃ (S₁ : Solution hζ), S₁.isMinimal := by
  classical
  let T := {n | ∃ (S' : Solution hζ), S'.multiplicity = n}
  rcases Nat.find_spec (⟨S.multiplicity, ⟨S, rfl⟩⟩ : T.Nonempty) with ⟨S₁, hS₁⟩
  exact ⟨S₁, fun S'' ↦ hS₁ ▸ Nat.find_min' _ ⟨S'', rfl⟩⟩

/-- The lambda-valuation of c is at least one. -/
lemma Solution'.one_le_multiplicity : 1 ≤ S'.multiplicity := by
  simpa [Solution'.multiplicity] using
    S'.multiplicity_lambda_c_finite.le_multiplicity_of_pow_dvd (by simpa using S'.hcdvd)

lemma Solution.one_le_multiplicity : 1 ≤ S.multiplicity :=
  S.toSolution'.one_le_multiplicity

end IsCyclotomicExtension

-- This is just a computation and the formulas are too long.
set_option linter.style.whitespace false in
/-- Given `S' : Solution'`, the key factorization of `S'.a ^ 3 + S'.b ^ 3`. -/
lemma a_cube_add_b_cube_eq_mul :
    S'.a ^ 3 + S'.b ^ 3 = (S'.a + S'.b) * (S'.a + η * S'.b) * (S'.a + η ^ 2 * S'.b) := by
  symm
  calc _ = S'.a^3+S'.a^2*S'.b*(η^2+η+1)+S'.a*S'.b^2*(η^2+η+η^3)+η^3*S'.b^3 := by ring
  _ = S'.a^3+S'.a^2*S'.b*(η^2+η+1)+S'.a*S'.b^2*(η^2+η+1)+S'.b^3 := by
    simp [hζ.toInteger_cube_eq_one]
  _ = S'.a ^ 3 + S'.b ^ 3 := by rw [eta_sq]; ring

section IsCyclotomicExtension
variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Given `S' : Solution'`, we have that `λ ^ 2` divides one amongst `S'.a + S'.b`,
`S'.a + η * S'.b` and `S'.a + η ^ 2 * S'.b`. -/
lemma lambda_sq_dvd_or_dvd_or_dvd :
    λ ^ 2 ∣ S'.a + S'.b ∨ λ ^ 2 ∣ S'.a + η * S'.b ∨ λ ^ 2 ∣ S'.a + η ^ 2 * S'.b := by
  by_contra! ⟨h1, h2, h3⟩
  rw [← emultiplicity_lt_iff_not_dvd] at h1 h2 h3
  have h1' : FiniteMultiplicity (hζ.toInteger - 1) (S'.a + S'.b) :=
    finiteMultiplicity_iff_emultiplicity_ne_top.2 (fun ht ↦ by simp [ht] at h1)
  have h2' : FiniteMultiplicity (hζ.toInteger - 1) (S'.a + η * S'.b) := by
    refine finiteMultiplicity_iff_emultiplicity_ne_top.2 (fun ht ↦ ?_)
    rw [coe_eta] at ht
    simp [ht] at h2
  have h3' : FiniteMultiplicity (hζ.toInteger - 1) (S'.a + η ^ 2 * S'.b) := by
    refine finiteMultiplicity_iff_emultiplicity_ne_top.2 (fun ht ↦ ?_)
    rw [coe_eta] at ht
    simp [ht] at h3
  rw [h1'.emultiplicity_eq_multiplicity, Nat.cast_lt] at h1
  rw [h2'.emultiplicity_eq_multiplicity, Nat.cast_lt] at h2
  rw [h3'.emultiplicity_eq_multiplicity, Nat.cast_lt] at h3
  have h5 : λ^5 ∣ S'.a^3+S'.b^3 := by
    obtain ⟨z,hz⟩ := S'.hcdvd
    rw [S'.H,hz]
    exact ⟨(S'.u : 𝓞 K)*z^3,by ring⟩
  rw [a_cube_add_b_cube_eq_mul, pow_dvd_iff_le_emultiplicity,
    emultiplicity_mul hζ.zeta_sub_one_prime', emultiplicity_mul hζ.zeta_sub_one_prime',
      h1'.emultiplicity_eq_multiplicity, h2'.emultiplicity_eq_multiplicity,
      h3'.emultiplicity_eq_multiplicity, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at h5
  lia

open Units in
/-- Given `S' : Solution'`, we may assume that `λ ^ 2` divides `S'.a + S'.b ∨ λ ^ 2` (see also the
result below). -/
lemma ex_cube_add_cube_eq_and_isCoprime_and_not_dvd_and_dvd :
    ∃ (a' b' : 𝓞 K), a' ^ 3 + b' ^ 3 = S'.u * λ ^ 2 * S'.c ^ 3 ∧ IsCoprime a' b' ∧ ¬ λ ∣ a' ∧
      ¬ λ ∣ b' ∧ λ ^ 2 ∣ a' + b' := by
  rcases lambda_sq_dvd_or_dvd_or_dvd S' with h | h | h
  · exact ⟨S'.a, S'.b, S'.H, S'.coprime, S'.ha, S'.hb, h⟩
  · refine ⟨S'.a, η * S'.b, ?_, ?_, S'.ha, fun ⟨x, hx⟩ ↦ S'.hb ⟨η ^ 2 * x, ?_⟩, h⟩
    · simp [mul_pow, hζ.toInteger_cube_eq_one, one_mul, S'.H]
    · refine (isCoprime_mul_unit_left_right (Units.isUnit η) _ _).2 S'.coprime
    · rw [mul_comm _ x, ← mul_assoc, ← hx, mul_comm _ S'.b, mul_assoc, ← pow_succ', coe_eta,
        hζ.toInteger_cube_eq_one, mul_one]
  · refine ⟨S'.a, η ^ 2 * S'.b, ?_, ?_, S'.ha, fun ⟨x, hx⟩ ↦ S'.hb ⟨η * x, ?_⟩, h⟩
    · rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul, coe_eta, hζ.toInteger_cube_eq_one, one_pow,
        one_mul, S'.H]
    · exact (isCoprime_mul_unit_left_right ((Units.isUnit η).pow _) _ _).2 S'.coprime
    · rw [mul_comm _ x, ← mul_assoc, ← hx, mul_comm _ S'.b, mul_assoc, ← pow_succ, coe_eta,
        hζ.toInteger_cube_eq_one, mul_one]

/-- Given `S' : Solution'`, then there is `S₁ : Solution` such that
`S₁.multiplicity = S'.multiplicity`. -/
lemma exists_Solution_of_Solution' : ∃ (S₁ : Solution hζ), S₁.multiplicity = S'.multiplicity := by
  obtain ⟨a, b, H, coprime, ha, hb, hab⟩ := ex_cube_add_cube_eq_and_isCoprime_and_not_dvd_and_dvd S'
  exact ⟨
  { a := a
    b := b
    c := S'.c
    u := S'.u
    ha := ha
    hb := hb
    hc := S'.hc
    coprime := coprime
    hcdvd := S'.hcdvd
    H := H
    hab := hab }, rfl⟩

end IsCyclotomicExtension

namespace Solution

lemma a_add_eta_mul_b : S.a + η * S.b = (S.a + S.b) + λ * S.b := by rw [coe_eta]; ring

/-- Given `(S : Solution)`, we have that `λ ∣ (S.a + η * S.b)`. -/
lemma lambda_dvd_a_add_eta_mul_b : λ ∣ (S.a + η * S.b) :=
  a_add_eta_mul_b S ▸ dvd_add (dvd_trans (dvd_pow_self _ (by decide)) S.hab) ⟨S.b, by rw [mul_comm]⟩

/-- Given `(S : Solution)`, we have that `λ ∣ (S.a + η ^ 2 * S.b)`. -/
lemma lambda_dvd_a_add_eta_sq_mul_b : λ ∣ (S.a + η ^ 2 * S.b) := by
  rw [show S.a + η ^ 2 * S.b = (S.a + S.b) + λ ^ 2 * S.b + 2 * λ * S.b by rw [coe_eta]; ring]
  exact dvd_add (dvd_add (dvd_trans (dvd_pow_self _ (by decide)) S.hab) ⟨λ * S.b, by ring⟩)
    ⟨2 * S.b, by ring⟩

section IsCyclotomicExtension

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- Given `(S : Solution)`, we have that `λ ^ 2` does not divide `S.a + η * S.b`. -/
lemma lambda_sq_not_dvd_a_add_eta_mul_b : ¬ λ ^ 2 ∣ (S.a + η * S.b) := by
  simp_rw [a_add_eta_mul_b, dvd_add_right S.hab, pow_two, mul_dvd_mul_iff_left
    hζ.zeta_sub_one_prime'.ne_zero, S.hb, not_false_eq_true]

/-- Given `(S : Solution)`, we have that `λ ^ 2` does not divide `S.a + η ^ 2 * S.b`. -/
lemma lambda_sq_not_dvd_a_add_eta_sq_mul_b : ¬ λ ^ 2 ∣ (S.a + η ^ 2 * S.b) := by
  intro ⟨k, hk⟩
  rcases S.hab with ⟨k', hk'⟩
  refine S.hb ⟨(k - k') * (-η), ?_⟩
  rw [show S.a + η ^ 2 * S.b = S.a + S.b - S.b + η ^ 2 * S.b by ring, hk',
    show λ ^ 2 * k' - S.b + η ^ 2 * S.b = λ * (S.b * (η + 1) + λ * k') by rw [coe_eta]; ring,
    pow_two, mul_assoc] at hk
  simp only [mul_eq_mul_left_iff, hζ.zeta_sub_one_prime'.ne_zero, or_false] at hk
  apply_fun (· * -↑η) at hk
  rw [show (S.b * (η + 1) + λ * k') * -η = (-S.b) * (η ^ 2 + η + 1 - 1) - η * λ * k' by ring,
    eta_sq, show -S.b * (-↑η - 1 + ↑η + 1 - 1) = S.b by ring, sub_eq_iff_eq_add] at hk
  rw [hk]
  ring

attribute [local instance] IsCyclotomicExtension.Rat.three_pid
attribute [local instance] UniqueFactorizationMonoid.toGCDMonoid

/-- If `p : 𝓞 K` is a prime that divides both `S.a + S.b` and `S.a + η * S.b`, then `p`
is associated with `λ`. -/
lemma associated_of_dvd_a_add_b_of_dvd_a_add_eta_mul_b {p : 𝓞 K} (hp : Prime p)
    (hpab : p ∣ S.a + S.b) (hpaηb : p ∣ S.a + η * S.b) : Associated p λ := by
  suffices p_lam : p ∣ λ from hp.associated_of_dvd hζ.zeta_sub_one_prime' p_lam
  rw [← one_mul S.a, ← one_mul S.b] at hpab
  rw [← one_mul S.a] at hpaηb
  have := dvd_mul_sub_mul_mul_gcd_of_dvd hpab hpaηb
  rwa [one_mul, one_mul, coe_eta, IsUnit.dvd_mul_right <| (gcd_isUnit_iff _ _).2 S.coprime] at this

/-- If `p : 𝓞 K` is a prime that divides both `S.a + S.b` and `S.a + η ^ 2 * S.b`, then `p`
is associated with `λ`. -/
lemma associated_of_dvd_a_add_b_of_dvd_a_add_eta_sq_mul_b {p : 𝓞 K} (hp : Prime p)
    (hpab : p ∣ (S.a + S.b)) (hpaηsqb : p ∣ (S.a + η ^ 2 * S.b)) : Associated p λ := by
  suffices p_lam : p ∣ λ from hp.associated_of_dvd hζ.zeta_sub_one_prime' p_lam
  rw [← one_mul S.a, ← one_mul S.b] at hpab
  rw [← one_mul S.a] at hpaηsqb
  have := dvd_mul_sub_mul_mul_gcd_of_dvd hpab hpaηsqb
  rw [one_mul, mul_one, IsUnit.dvd_mul_right <| (gcd_isUnit_iff _ _).2 S.coprime, ← dvd_neg] at this
  convert! dvd_mul_of_dvd_left this η using 1
  rw [eta_sq, neg_sub, sub_mul, sub_mul, neg_mul, ← pow_two, eta_sq, coe_eta]
  ring

/-- If `p : 𝓞 K` is a prime that divides both `S.a + η * S.b` and `S.a + η ^ 2 * S.b`, then `p`
is associated with `λ`. -/
lemma associated_of_dvd_a_add_eta_mul_b_of_dvd_a_add_eta_sq_mul_b {p : 𝓞 K} (hp : Prime p)
    (hpaηb : p ∣ S.a + η * S.b) (hpaηsqb : p ∣ S.a + η ^ 2 * S.b) : Associated p λ := by
  suffices p_lam : p ∣ λ from hp.associated_of_dvd hζ.zeta_sub_one_prime' p_lam
  rw [← one_mul S.a] at hpaηb
  rw [← one_mul S.a] at hpaηsqb
  have := dvd_mul_sub_mul_mul_gcd_of_dvd hpaηb hpaηsqb
  rw [one_mul, mul_one, IsUnit.dvd_mul_right <| (gcd_isUnit_iff _ _).2 S.coprime] at this
  convert! (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left this η) η) using 1
  symm
  calc _ = (-η.1 - 1 - η) * (-η - 1) := by rw [eta_sq, mul_assoc, ← pow_two, eta_sq]
  _ = 2 * η.1 ^ 2 + 3 * η + 1 := by ring
  _ = λ := by rw [eta_sq, coe_eta]; ring

end IsCyclotomicExtension

/-- Given `S : Solution`, we let `S.y` be any element such that `S.a + η * S.b = λ * S.y` -/
noncomputable def y := (lambda_dvd_a_add_eta_mul_b S).choose
lemma y_spec : S.a + η * S.b = λ * S.y :=
  (lambda_dvd_a_add_eta_mul_b S).choose_spec

/-- Given `S : Solution`, we let `S.z` be any element such that `S.a + η ^ 2 * S.b = λ * S.z` -/
noncomputable def z := (lambda_dvd_a_add_eta_sq_mul_b S).choose
lemma z_spec : S.a + η ^ 2 * S.b = λ * S.z :=
  (lambda_dvd_a_add_eta_sq_mul_b S).choose_spec

variable [NumberField K] [IsCyclotomicExtension {3} ℚ K]

lemma lambda_not_dvd_y : ¬ λ ∣ S.y := fun h ↦ by
  replace h := mul_dvd_mul_left ((η : 𝓞 K) - 1) h
  rw [coe_eta, ← y_spec, ← pow_two] at h
  exact lambda_sq_not_dvd_a_add_eta_mul_b _ h

lemma lambda_not_dvd_z : ¬ λ ∣ S.z := fun h ↦ by
  replace h := mul_dvd_mul_left ((η : 𝓞 K) - 1) h
  rw [coe_eta, ← z_spec, ← pow_two] at h
  exact lambda_sq_not_dvd_a_add_eta_sq_mul_b _ h


/-- The high factor is divisible by `λ^(3m)`; the next lemma shows the quotient is a λ-unit. -/
lemma lambda_pow_dvd_a_add_b : λ ^ (3 * S.multiplicity) ∣ S.a + S.b := by
  have hcm : λ ^ S.multiplicity ∣ S.c := pow_multiplicity_dvd _ _
  obtain ⟨w,hw⟩ := hcm
  have hprod : λ^(3*S.multiplicity+2) ∣ S.a^3+S.b^3 := by
    rw [S.H,hw]
    refine ⟨(S.u:𝓞 K)*w^3,?_⟩
    rw [pow_add, Nat.mul_comm 3 S.multiplicity, pow_mul, mul_pow]
    ring
  have heq : S.a^3+S.b^3 = (S.a+S.b)*S.y*S.z*λ^2 := by
    rw [a_cube_add_b_cube_eq_mul, y_spec, z_spec]
    ring
  rw [heq] at hprod
  have hp : λ^(3*S.multiplicity) ∣ (S.a+S.b)*S.y*S.z := by
    apply (mul_dvd_mul_iff_right (pow_ne_zero 2 hζ.zeta_sub_one_prime'.ne_zero)).mp
    simpa only [pow_add] using hprod
  apply hζ.zeta_sub_one_prime'.pow_dvd_of_dvd_mul_right _ S.lambda_not_dvd_y
  exact hζ.zeta_sub_one_prime'.pow_dvd_of_dvd_mul_right _ S.lambda_not_dvd_z hp

noncomputable def x := (lambda_pow_dvd_a_add_b S).choose
lemma x_spec : S.a + S.b = λ ^ (3 * S.multiplicity) * S.x :=
  (lambda_pow_dvd_a_add_b S).choose_spec

/-- Given `S : Solution`, we let `S.w` be any element such that `S.c = λ ^ S.multiplicity * S.w` -/
noncomputable def w :=
  (pow_multiplicity_dvd (hζ.toInteger - 1) S.c).choose

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma w_spec : S.c = λ ^ S.multiplicity * S.w :=
  (pow_multiplicity_dvd (hζ.toInteger - 1) S.c).choose_spec

lemma lambda_not_dvd_w : ¬ λ ∣ S.w := fun h ↦ by
  refine S.toSolution'.multiplicity_lambda_c_finite.not_pow_dvd_of_multiplicity_lt
    (lt_add_one S.multiplicity) ?_
  rw [pow_succ', mul_comm]
  exact S.w_spec ▸ (mul_dvd_mul_left (λ ^ S.multiplicity) h)

lemma lambda_not_dvd_x : ¬ λ ∣ S.x := fun hx ↦ by
  obtain ⟨xx,hxx⟩ := hx
  have hplus : λ^(3*S.multiplicity+1) ∣ S.a+S.b := by
    rw [x_spec, hxx, pow_succ]
    exact ⟨xx,by ring⟩
  have hprod : λ^(3*S.multiplicity+3) ∣ S.a^3+S.b^3 := by
    obtain ⟨t,ht⟩ := hplus
    rw [a_cube_add_b_cube_eq_mul, y_spec, z_spec, ht]
    refine ⟨t*S.y*S.z,?_⟩
    have he : 3*S.multiplicity+3 = (3*S.multiplicity+1)+1+1 := by omega
    rw [he, pow_succ, pow_succ]
    ring
  rw [S.H, mul_assoc] at hprod
  have hprod' : λ^(3*S.multiplicity+3) ∣ λ^2*S.c^3 :=
    (IsUnit.dvd_mul_left S.u.isUnit).mp hprod
  have h3 : λ^(3*S.multiplicity+1) ∣ S.c^3 := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hζ.zeta_sub_one_prime'.ne_zero)).mp
    have he : 2+(3*S.multiplicity+1)=3*S.multiplicity+3 := by omega
    simpa only [← pow_add, he] using hprod'
  have hf := S.toSolution'.multiplicity_lambda_c_finite
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_pow hζ.zeta_sub_one_prime',
    hf.emultiplicity_eq_multiplicity, ← Nat.cast_mul, Nat.cast_le] at h3
  change 3*S.multiplicity+1 ≤ 3*S.multiplicity at h3
  omega

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

lemma isCoprime_helper {r s t w : 𝓞 K} (hr : ¬ λ ∣ r) (hs : ¬ λ ∣ s)
    (Hp : ∀ {p}, Prime p → p ∣ t → p ∣ w → Associated p λ) (H₁ : ∀ {q}, q ∣ r → q ∣ t)
    (H₂ : ∀ {q}, q ∣ s → q ∣ w) : IsCoprime r s := by
  refine isCoprime_of_prime_dvd (not_and.2 (fun _ hz ↦ hs (by simp [hz])))
    (fun p hp p_dvd_r p_dvd_s ↦ hr ?_)
  rwa [← Associated.dvd_iff_dvd_left <| Hp hp (H₁ p_dvd_r) (H₂ p_dvd_s)]

lemma isCoprime_x_y : IsCoprime S.x S.y :=
  isCoprime_helper (lambda_not_dvd_x S) (lambda_not_dvd_y S)
    (associated_of_dvd_a_add_b_of_dvd_a_add_eta_mul_b S) (fun hq ↦ x_spec S ▸ hq.mul_left _)
      (fun hq ↦ y_spec S ▸ hq.mul_left _)

lemma isCoprime_x_z : IsCoprime S.x S.z :=
  isCoprime_helper (lambda_not_dvd_x S) (lambda_not_dvd_z S)
    (associated_of_dvd_a_add_b_of_dvd_a_add_eta_sq_mul_b S) (fun hq ↦ x_spec S ▸ hq.mul_left _)
      (fun hq ↦ z_spec S ▸ hq.mul_left _)

lemma isCoprime_y_z : IsCoprime S.y S.z :=
  isCoprime_helper (lambda_not_dvd_y S) (lambda_not_dvd_z S)
    (associated_of_dvd_a_add_eta_mul_b_of_dvd_a_add_eta_sq_mul_b S)
    (fun hq ↦ y_spec S ▸ hq.mul_left _) (fun hq ↦ z_spec S ▸ hq.mul_left _)

lemma x_mul_y_mul_z_eq_u_mul_w_cube : S.x * S.y * S.z = S.u * S.w ^ 3 := by
  have hh : λ^(3*S.multiplicity+2)*(S.x*S.y*S.z) =
      λ^(3*S.multiplicity+2)*((S.u:𝓞 K)*S.w^3) := by
    calc
      _ = (S.a+S.b)*(S.a+η*S.b)*(S.a+η^2*S.b) := by
        rw [x_spec, y_spec, z_spec, pow_add]
        ring
      _ = S.a^3+S.b^3 := (a_cube_add_b_cube_eq_mul S.toSolution').symm
      _ = (S.u:𝓞 K)*λ^2*S.c^3 := S.H
      _ = _ := by
        rw [w_spec, mul_pow, pow_add, Nat.mul_comm 3 S.multiplicity, pow_mul]
        ring
  exact mul_left_cancel₀ (pow_ne_zero _ hζ.zeta_sub_one_prime'.ne_zero) hh

lemma exists_cube_associated :
    (∃ X, Associated (X ^ 3) S.x) ∧ (∃ Y, Associated (Y ^ 3) S.y) ∧
      ∃ Z, Associated (Z ^ 3) S.z := by
  have h₁ := S.isCoprime_x_z.mul_left S.isCoprime_y_z
  have h₂ : Associated (S.w ^ 3) (S.x * S.y * S.z) :=
    ⟨S.u, by rw [x_mul_y_mul_z_eq_u_mul_w_cube S, mul_comm]⟩
  obtain ⟨T, h₃⟩ := exists_associated_pow_of_associated_pow_mul h₁ h₂
  exact ⟨exists_associated_pow_of_associated_pow_mul S.isCoprime_x_y h₃,
    exists_associated_pow_of_associated_pow_mul S.isCoprime_x_y.symm (mul_comm _ S.x ▸ h₃),
    exists_associated_pow_of_associated_pow_mul h₁.symm (mul_comm _ S.z ▸ h₂)⟩

/-- Given `S : Solution`, we let `S.u₁` and `S.X` be any elements such that
`S.X ^ 3 * S.u₁ = S.x` -/
noncomputable def X := (exists_cube_associated S).1.choose
noncomputable def u₁ := (exists_cube_associated S).1.choose_spec.choose
lemma X_u₁_spec : S.X ^ 3 * S.u₁ = S.x :=
  (exists_cube_associated S).1.choose_spec.choose_spec

/-- Given `S : Solution`, we let `S.u₂` and `S.Y` be any elements such that
`S.Y ^ 3 * S.u₂ = S.y` -/
noncomputable def Y := (exists_cube_associated S).2.1.choose
noncomputable def u₂ := (exists_cube_associated S).2.1.choose_spec.choose
lemma Y_u₂_spec : S.Y ^ 3 * S.u₂ = S.y :=
  (exists_cube_associated S).2.1.choose_spec.choose_spec

/-- Given `S : Solution`, we let `S.u₃` and `S.Z` be any elements such that
`S.Z ^ 3 * S.u₃ = S.z` -/
noncomputable def Z := (exists_cube_associated S).2.2.choose
noncomputable def u₃ := (exists_cube_associated S).2.2.choose_spec.choose
lemma Z_u₃_spec : S.Z ^ 3 * S.u₃ = S.z :=
  (exists_cube_associated S).2.2.choose_spec.choose_spec

lemma X_ne_zero : S.X ≠ 0 :=
  fun h ↦ lambda_not_dvd_x S <| by simp [← X_u₁_spec, h]

lemma lambda_not_dvd_X : ¬ λ ∣ S.X :=
  fun h ↦ lambda_not_dvd_x S <| X_u₁_spec S ▸ dvd_mul_of_dvd_left (dvd_pow h (by decide)) _

lemma lambda_not_dvd_Y : ¬ λ ∣ S.Y :=
  fun h ↦ lambda_not_dvd_y S <| Y_u₂_spec S ▸ dvd_mul_of_dvd_left (dvd_pow h (by decide)) _

lemma lambda_not_dvd_Z : ¬ λ ∣ S.Z :=
  fun h ↦ lambda_not_dvd_z S <| Z_u₃_spec S ▸ dvd_mul_of_dvd_left (dvd_pow h (by decide)) _

lemma isCoprime_Y_Z : IsCoprime S.Y S.Z := by
  rw [← IsCoprime.pow_iff (m := 3) (n := 3) (by decide) (by decide),
    ← isCoprime_mul_unit_right_left S.u₂.isUnit, ← isCoprime_mul_unit_right_right S.u₃.isUnit,
    Y_u₂_spec, Z_u₃_spec]
  exact isCoprime_y_z S

-- This is just a computation and the formulas are too long.
set_option linter.style.whitespace false in
lemma formula1 : S.X^3*S.u₁*λ^(3*S.multiplicity)+S.Y^3*S.u₂*λ*η+S.Z^3*S.u₃*λ*η^2 = 0 := by
  rw [X_u₁_spec, Y_u₂_spec, Z_u₃_spec, mul_comm S.x, ← x_spec, mul_comm S.y, ← y_spec, mul_comm S.z,
    ← z_spec, eta_sq]
  calc _ = S.a+S.b+η^2*S.b-S.a+η^2*S.b+2*η*S.b+S.b := by ring
  _ = 0 := by rw [eta_sq]; ring

/-- Let `u₄ := η * S.u₃ * S.u₂⁻¹` -/
noncomputable def u₄ := η * S.u₃ * S.u₂⁻¹
lemma u₄_def : S.u₄ = η * S.u₃ * S.u₂⁻¹ := rfl
/-- Let `u₅ := -η ^ 2 * S.u₁ * S.u₂⁻¹` -/
noncomputable def u₅ := -η ^ 2 * S.u₁ * S.u₂⁻¹
lemma u₅_def : S.u₅ = -η ^ 2 * S.u₁ * S.u₂⁻¹ := rfl

-- This is just a computation and the formulas are too long.
set_option linter.style.whitespace false in
lemma formula2 :
    S.Y ^ 3 + S.u₄ * S.Z ^ 3 = S.u₅ * λ^2 * (λ ^ (S.multiplicity - 1) * S.X) ^ 3 := by
  rw [u₅_def]
  simp only [Units.val_mul, Units.val_neg, neg_mul]
  rw [eq_neg_iff_add_eq_zero, add_assoc,
    add_comm (S.u₄ * S.Z ^ 3), ← add_assoc, add_comm (S.Y ^ 3)]
  apply mul_right_cancel₀ <| mul_ne_zero
    (mul_ne_zero hζ.zeta_sub_one_prime'.ne_zero S.u₂.isUnit.ne_zero) (Units.isUnit η).ne_zero
  simp only [zero_mul, add_mul]
  rw [← formula1 S]
  congrm ?_ + ?_ + ?_
  · have he : (S.multiplicity-1)*3+2+1 = 3*S.multiplicity := by
      have := S.one_le_multiplicity
      omega
    have hp : λ^((S.multiplicity-1)*3)*λ^2*λ = λ^(3*S.multiplicity) := by
      rw [← pow_add, ← pow_succ, he]
    calc _ = S.X^3 *(S.u₂*S.u₂⁻¹)*(η^3*S.u₁)*
          (λ^((S.multiplicity-1)*3)*λ^2*λ) := by push_cast; ring
    _ = S.X^3*S.u₁*λ^(3*S.multiplicity) := by
      rw [hp]
      simp [hζ.toInteger_cube_eq_one]
  · ring
  · simp only [u₄_def, inv_eq_one_div, mul_div_assoc', mul_one, val_div_eq_divp, Units.val_mul,
      IsUnit.unit_spec, divp_mul_eq_mul_divp, divp_eq_iff_mul_eq]
    ring

-- This is just a computation and the formulas are too long.
set_option linter.style.whitespace false in
lemma lambda_sq_div_u₅_mul : λ ^ 2 ∣ S.u₅ * λ^2 * (λ ^ (S.multiplicity - 1) * S.X) ^ 3 := by
  exact ⟨(S.u₅:𝓞 K)*(λ ^ (S.multiplicity - 1) * S.X)^3,by ring⟩

lemma u₄_eq_one_or_neg_one : S.u₄ = 1 ∨ S.u₄ = -1 := by
  have : λ ^ 2 ∣ λ ^ 4 := ⟨λ ^ 2, by ring⟩
  have h := S.lambda_sq_div_u₅_mul
  apply IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ
  rcases h with ⟨X, hX⟩
  rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ S.lambda_not_dvd_Y with
    HY | HY <;> rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd
      hζ S.lambda_not_dvd_Z with HZ | HZ <;> replace HY := this.trans HY <;> replace HZ :=
      this.trans HZ <;> rcases HY with ⟨Y, hY⟩ <;> rcases HZ with ⟨Z, hZ⟩
  · refine ⟨-1, X - Y - S.u₄ * Z, ?_⟩
    rw [show λ ^ 2 * (X - Y - S.u₄ * Z) = λ ^ 2 * X - λ ^ 2 * Y - S.u₄ * (λ ^ 2 * Z) by ring,
      ← hX, ← hY, ← hZ, ← formula2]
    ring
  · refine ⟨1, -X + Y + S.u₄ * Z, ?_⟩
    rw [show λ ^ 2 * (-X + Y + S.u₄ * Z) = -(λ ^ 2 * X - λ ^ 2 * Y - S.u₄ * (λ ^ 2 * Z)) by ring,
      ← hX, ← hY, ← hZ, ← formula2]
    ring
  · refine ⟨1, X - Y - S.u₄ * Z, ?_⟩
    rw [show λ ^ 2 * (X - Y - S.u₄ * Z) = λ ^ 2 * X - λ ^ 2 * Y - S.u₄ * (λ ^ 2 * Z) by ring,
      ← hX, ← hY, ← hZ, ← formula2]
    ring
  · refine ⟨-1, -X + Y + S.u₄ * Z, ?_⟩
    rw [show λ ^ 2 * (-X + Y + S.u₄ * Z) = -(λ ^ 2 * X - λ ^ 2 * Y - S.u₄ * (λ ^ 2 * Z)) by ring,
      ← hX, ← hY, ← hZ, ← formula2]
    ring

lemma u₄_sq : S.u₄ ^ 2 = 1 := by
  rcases S.u₄_eq_one_or_neg_one with h | h <;> simp [h]

/-- Given `S : Solution`, we have that
`S.Y ^ 3 + (S.u₄ * S.Z) ^ 3 = S.u₅ * λ^2 * (λ ^ (S.multiplicity - 1) * S.X) ^ 3`. -/
lemma formula3 :
    S.Y ^ 3 + (S.u₄ * S.Z) ^ 3 = S.u₅ * λ^2 * (λ ^ (S.multiplicity - 1) * S.X) ^ 3 :=
  calc S.Y ^ 3 + (S.u₄ * S.Z) ^ 3 = S.Y ^ 3 + S.u₄ ^ 2 * S.u₄ * S.Z ^ 3 := by ring
  _ = S.Y ^ 3 + S.u₄ * S.Z ^ 3 := by simp [← Units.val_pow_eq_pow_val, S.u₄_sq]
  _ = S.u₅ * λ^2 * (λ ^ (S.multiplicity - 1) * S.X) ^ 3 := S.formula2

/-- Given `S : Solution`, we construct `S₁ : Solution'`, with smaller multiplicity of `λ` in
  `c` (see `Solution'_descent_multiplicity_lt` below.). -/
noncomputable def Solution'_descent : Solution' hζ where
  a := S.Y
  b := S.u₄ * S.Z
  c := λ ^ (S.multiplicity - 1) * S.X
  u := S.u₅
  ha := S.lambda_not_dvd_Y
  hb := fun h ↦ S.lambda_not_dvd_Z <| Units.dvd_mul_left.1 h
  hc := fun h ↦ S.X_ne_zero <| by simpa [hζ.zeta_sub_one_prime'.ne_zero] using h
  coprime := (isCoprime_mul_unit_left_right S.u₄.isUnit _ _).2 S.isCoprime_Y_Z
  hcdvd := by
    exact lambda_dvd_c_of_twisted_cubes hζ S.Y (S.u₄*S.Z)
      (λ ^ (S.multiplicity-1)*S.X) S.u₅ S.lambda_not_dvd_Y
      (fun h ↦ S.lambda_not_dvd_Z <| Units.dvd_mul_left.1 h) (formula3 S)
  H := formula3 S

/-- We have that `S.Solution'_descent.multiplicity = S.multiplicity - 1`. -/
lemma Solution'_descent_multiplicity : S.Solution'_descent.multiplicity = S.multiplicity - 1 := by
  refine multiplicity_eq_of_dvd_of_not_dvd
    (by simp [Solution'_descent]) (fun h ↦ S.lambda_not_dvd_X ?_)
  obtain ⟨k, hk : λ ^ (S.multiplicity - 1) * S.X = λ ^ (S.multiplicity - 1 + 1) * k⟩ := h
  rw [pow_succ, mul_assoc] at hk
  simp only [mul_eq_mul_left_iff, pow_eq_zero_iff', hζ.zeta_sub_one_prime'.ne_zero, ne_eq,
    false_and, or_false] at hk
  simp [hk]

/-- We have that `S.Solution'_descent.multiplicity < S.multiplicity`. -/
lemma Solution'_descent_multiplicity_lt :
    (Solution'_descent S).multiplicity < S.multiplicity := by
  rw [Solution'_descent_multiplicity S, Nat.sub_one]
  exact Nat.pred_lt <| by have := S.one_le_multiplicity; lia

/-- Given any `S : Solution`, there is another `S₁ : Solution` such that
  `S₁.multiplicity < S.multiplicity` -/
theorem exists_Solution_multiplicity_lt :
    ∃ S₁ : Solution hζ, S₁.multiplicity < S.multiplicity := by
  obtain ⟨S', hS'⟩ := exists_Solution_of_Solution' (Solution'_descent S)
  exact ⟨S', hS' ▸ Solution'_descent_multiplicity_lt S⟩

end Solution


/-- The ramified cubic twist has no primitive solutions with both first
coordinates lambda-units. -/
theorem twisted_cubes_impossible
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (hζ : IsPrimitiveRoot ζ 3)
    (a b c : 𝓞 K) (u : (𝓞 K)ˣ)
    (hc : c ≠ 0) (ha : ¬ (hζ.toInteger-1) ∣ a)
    (hb : ¬ (hζ.toInteger-1) ∣ b) (hcop : IsCoprime a b) :
    a^3+b^3 ≠ (u:𝓞 K)*(hζ.toInteger-1)^2*c^3 := by
  intro H
  let S' : Solution' hζ :=
    { a := a, b := b, c := c, u := u, ha := ha, hb := hb,
      hc := hc, coprime := hcop,
      hcdvd := lambda_dvd_c_of_twisted_cubes hζ a b c u ha hb H,
      H := H }
  obtain ⟨S, _⟩ := exists_Solution_of_Solution' S'
  obtain ⟨Smin, hmin⟩ := S.exists_minimal
  obtain ⟨Snew, hlt⟩ := Smin.exists_Solution_multiplicity_lt
  have hle := hmin Snew
  omega


variable (hζ)

/-- In the Eisenstein integers, three is a unit times the square of the
ramified prime. -/
lemma three_eq_unit_lambda_sq [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    (((-η^2 : (𝓞 K)ˣ) : 𝓞 K))*(hζ.toInteger-1)^2 = 3 := by
  have hl2 : (hζ.toInteger-1)^2 = -(3:𝓞 K)*(η:𝓞 K) := by
    conv_lhs => rw [← coe_eta hζ]
    have hh := eta_sq_add_eta_add_one hζ
    linear_combination hh
  have hη3 : (η:𝓞 K)^3 = 1 := by rw [coe_eta hζ]; exact hζ.toInteger_cube_eq_one
  simp only [Units.val_neg, Units.val_pow_eq_pow_val]
  rw [hl2]
  calc _ = 3*(η:𝓞 K)^3 := by ring
       _ = 3 := by rw [hη3]; ring

set_option backward.isDefEq.respectTransparency false in
/-- Primitive integer points on the cubic twist are impossible. -/
theorem primitive_integer_three_not_sum_cubes (a b c : ℤ)
    (hc : c ≠ 0) (hcop : IsCoprime a b) : a^3+b^3 ≠ 3*c^3 := by
  intro H
  have ha3 : ¬ (3:ℤ) ∣ a := by
    intro ha
    have hb3 : (3:ℤ) ∣ b^3 := by
      have hdiv := dvd_sub (show (3:ℤ) ∣ 3*c^3 by exact dvd_mul_right 3 (c^3))
        (dvd_pow ha (by decide : (3:ℕ) ≠ 0))
      rw [show 3*c^3-a^3=b^3 by linarith only [H]] at hdiv
      exact hdiv
    have hb := Int.prime_three.dvd_of_dvd_pow hb3
    exact Int.prime_three.not_isUnit (hcop.isRelPrime ha hb)
  have hb3 : ¬ (3:ℤ) ∣ b := by
    intro hb
    have ha3' : (3:ℤ) ∣ a^3 := by
      have hdiv := dvd_sub (show (3:ℤ) ∣ 3*c^3 by exact dvd_mul_right 3 (c^3))
        (dvd_pow hb (by decide : (3:ℕ) ≠ 0))
      rw [show 3*c^3-b^3=a^3 by linarith only [H]] at hdiv
      exact hdiv
    have ha := Int.prime_three.dvd_of_dvd_pow ha3'
    exact Int.prime_three.not_isUnit (hcop.isRelPrime ha hb)
  let K := CyclotomicField 3 ℚ
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ _
  let etaUnit : (𝓞 K)ˣ := (IsPrimitiveRoot.isUnit (hζ.toInteger_isPrimitiveRoot) (by decide)).unit
  have h3 := three_eq_unit_lambda_sq hζ
  change (((-etaUnit^2 : (𝓞 K)ˣ) : 𝓞 K))*(hζ.toInteger-1)^2 = 3 at h3
  have ha_unit : ¬ (hζ.toInteger-1) ∣ (a:𝓞 K) := by
    intro hdvd
    apply ha3
    rwa [← Ideal.norm_dvd_iff (hζ.prime_norm_toInteger_sub_one_of_prime_ne_two' (by decide)),
      hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide)] at hdvd
  have hb_unit : ¬ (hζ.toInteger-1) ∣ (b:𝓞 K) := by
    intro hdvd
    apply hb3
    rwa [← Ideal.norm_dvd_iff (hζ.prime_norm_toInteger_sub_one_of_prime_ne_two' (by decide)),
      hζ.norm_toInteger_sub_one_of_prime_ne_two' (by decide)] at hdvd
  apply twisted_cubes_impossible hζ a b c (-etaUnit^2)
    (by exact_mod_cast hc) ha_unit hb_unit (IsCoprime.intCast hcop)
  rw [h3]
  exact_mod_cast H



/-- Removing a common factor from any integer solution yields a primitive
solution; the coefficient three is squarefree, so no prime can divide the
first two coordinates without also dividing the third. -/
theorem integer_three_not_sum_cubes (a b c : ℤ) (hc : c ≠ 0) :
    a^3+b^3 ≠ 3*c^3 := by
  classical
  intro H
  let s : Finset ℤ := {a,b,c}
  let d := s.gcd id
  obtain ⟨A,hA⟩ : d ∣ a := Finset.gcd_dvd (by simp [s])
  obtain ⟨B,hB⟩ : d ∣ b := Finset.gcd_dvd (by simp [s])
  obtain ⟨C,hC⟩ : d ∣ c := Finset.gcd_dvd (by simp [s])
  have hd : d ≠ 0 := by intro hd0; rw [hd0,zero_mul] at hC; exact hc hC
  have hC0 : C ≠ 0 := by intro h0; rw [h0,mul_zero] at hC; exact hc hC
  have Hfactor : d^3*(A^3+B^3)=d^3*(3*C^3) := by
    rw [hA,hB,hC,mul_pow,mul_pow,mul_pow] at H
    nlinarith only [H]
  have H' : A^3+B^3=3*C^3 := (mul_left_cancel₀ (pow_ne_zero 3 hd) Hfactor)
  have Hgcd : ({A,B,C}:Finset ℤ).gcd id = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one]
    refine isUnit_of_associated_mul ?_ hd
    grw [← Finset.gcd_mul_left', Finset.gcd_eq_gcd_image]
    refine .of_eq ?_; congr; simp [s,hA,hB,hC]
  have hcop : IsCoprime A B := by
    refine isCoprime_of_prime_dvd ?_ (fun p hp hpa hpb ↦ ?_)
    · rintro ⟨rfl,rfl⟩
      simp only [zero_pow (by decide : (3:ℕ) ≠ 0), zero_add] at H'
      have hh : C^3 = 0 := by nlinarith only [H']
      exact (pow_ne_zero 3 hC0) hh
    · have hp3 : p^3 ∣ 3*C^3 := by
        rw [← H']
        exact dvd_add (pow_dvd_pow_of_dvd hpa 3) (pow_dvd_pow_of_dvd hpb 3)
      have hp2 : p^2 ∣ C^3 := by
        exact Squarefree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right
          Int.prime_three.squarefree hp (by simpa using hp3)
      have hpc : p ∣ C := hp.dvd_of_dvd_pow
        (dvd_trans (dvd_pow_self p (by decide)) hp2)
      apply hp.not_dvd_one
      rw [← Hgcd]
      apply Finset.dvd_gcd_iff.mpr
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  exact primitive_integer_three_not_sum_cubes A B C hC0 hcop H'



/-- Three is not a sum of two rational cubes.  No coprimality or
positivity assumptions are needed. -/
theorem rational_three_not_sum_cubes (x y z : ℚ) (hz : z ≠ 0) :
    x^3+y^3 ≠ 3*z^3 := by
  intro H
  let A : ℤ := x.num * (y.den:ℤ) * (z.den:ℤ)
  let B : ℤ := (x.den:ℤ) * y.num * (z.den:ℤ)
  let C : ℤ := (x.den:ℤ) * (y.den:ℤ) * z.num
  have hC : C ≠ 0 := by
    dsimp [C]
    exact mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_ne_zero)
      (Int.natCast_ne_zero.mpr y.den_ne_zero)) (Rat.num_ne_zero.mpr hz)
  have hx : (x.num:ℚ)=x*(x.den:ℚ) := by
    apply (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp
    exact Rat.num_div_den x
  have hy : (y.num:ℚ)=y*(y.den:ℚ) := by
    apply (div_eq_iff (by exact_mod_cast y.den_ne_zero)).mp
    exact Rat.num_div_den y
  have hz' : (z.num:ℚ)=z*(z.den:ℚ) := by
    apply (div_eq_iff (by exact_mod_cast z.den_ne_zero)).mp
    exact Rat.num_div_den z
  have hr : (A:ℚ)^3+(B:ℚ)^3=3*(C:ℚ)^3 := by
    dsimp [A,B,C]
    push_cast
    rw [hx,hy,hz']
    linear_combination ((x.den:ℚ)*(y.den:ℚ)*(z.den:ℚ))^3 * H
  apply integer_three_not_sum_cubes A B C hC
  exact_mod_cast hr


#print axioms Solution.exists_Solution_multiplicity_lt
#print axioms twisted_cubes_impossible
#print axioms primitive_integer_three_not_sum_cubes
#print axioms integer_three_not_sum_cubes
#print axioms rational_three_not_sum_cubes
end Erdos672CubicThreeTwist
