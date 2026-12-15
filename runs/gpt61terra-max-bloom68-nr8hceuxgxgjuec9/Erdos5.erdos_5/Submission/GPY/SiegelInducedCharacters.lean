import Submission.GPY.SiegelResidueApplications
import Submission.GPY.SiegelLValueUpper
import Submission.GPY.VaughanReduction

/-!
# Quadratic characters at a common level

A real zero survives induction to a common multiple.  Distinct primitive
conductors ensure that the product of the induced quadratic characters is
nonprincipal.  The target character's value at one grows by at most a fixed
factor depending only on the extra modulus.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 15000000
namespace GPY.SiegelInducedCharacters
open GPY.VaughanReduction

/-- Lift the first character to the product of the two levels. -/
noncomputable def liftLeft {a b : ℕ} (χ : DirichletCharacter ℂ a) :
    DirichletCharacter ℂ (a * b) := χ.changeLevel (Nat.dvd_mul_right a b)

/-- Lift the second character to the product of the two levels. -/
noncomputable def liftRight {a b : ℕ} (ψ : DirichletCharacter ℂ b) :
    DirichletCharacter ℂ (a * b) := ψ.changeLevel (Nat.dvd_mul_left b a)

theorem liftLeft_sq {a b : ℕ} (χ : DirichletCharacter ℂ a) (hχ : χ ^ 2 = 1) :
    liftLeft (b := b) χ ^ 2 = 1 := by
  unfold liftLeft
  rw [← map_pow, hχ, map_one]

theorem liftRight_sq {a b : ℕ} (ψ : DirichletCharacter ℂ b) (hψ : ψ ^ 2 = 1) :
    liftRight (a := a) ψ ^ 2 = 1 := by
  unfold liftRight
  rw [← map_pow, hψ, map_one]

theorem liftLeft_ne_one {a b : ℕ} [NeZero a] [NeZero b]
    (χ : DirichletCharacter ℂ a) (hχ : χ ≠ 1) : liftLeft (b := b) χ ≠ 1 := by
  letI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  exact hχ ∘ (DirichletCharacter.changeLevel_eq_one_iff (Nat.dvd_mul_right a b)).mp

theorem liftRight_ne_one {a b : ℕ} [NeZero a] [NeZero b]
    (ψ : DirichletCharacter ℂ b) (hψ : ψ ≠ 1) : liftRight (a := a) ψ ≠ 1 := by
  letI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  exact hψ ∘ (DirichletCharacter.changeLevel_eq_one_iff (Nat.dvd_mul_left b a)).mp

/-- Primitive characters with different conductors cannot become equal after
induction to their product level. -/
theorem liftLeft_ne_liftRight_of_ne_levels {a b : ℕ} [NeZero a] [NeZero b]
    (χ : DirichletCharacter ℂ a) (ψ : DirichletCharacter ℂ b)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hab : a ≠ b) :
    liftLeft (b := b) χ ≠ liftRight (a := a) ψ := by
  letI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  intro h
  have hc := congrArg (fun ξ : DirichletCharacter ℂ (a * b) => ξ.conductor) h
  change (χ.changeLevel (Nat.dvd_mul_right a b)).conductor =
    (ψ.changeLevel (Nat.dvd_mul_left b a)).conductor at hc
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    hχ, hψ] at hc
  exact hab hc

/-- For quadratic characters at distinct primitive levels, the product of
the induced characters is nonprincipal. -/
theorem lift_product_ne_one {a b : ℕ} [NeZero a] [NeZero b]
    (χ : DirichletCharacter ℂ a) (ψ : DirichletCharacter ℂ b)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψsq : ψ ^ 2 = 1) (hab : a ≠ b) :
    liftLeft (b := b) χ * liftRight (a := a) ψ ≠ 1 := by
  intro hprod
  have hsquare := liftRight_sq (a := a) ψ hψsq
  have heq : liftLeft (b := b) χ = liftRight (a := a) ψ := by
    calc
      _ = liftLeft (b := b) χ * (liftRight (a := a) ψ ^ 2) := by rw [hsquare, mul_one]
      _ = (liftLeft (b := b) χ * liftRight (a := a) ψ) * liftRight (a := a) ψ := by
        rw [pow_two, mul_assoc]
      _ = _ := by rw [hprod, one_mul]
  exact liftLeft_ne_liftRight_of_ne_levels χ ψ hχ hψ hab heq

/-- A real zero of a nonprincipal character remains a zero after induction. -/
theorem liftLeft_preserves_zero {a b : ℕ} [NeZero a] [NeZero b]
    (χ : DirichletCharacter ℂ a) (hχ : χ ≠ 1) (s : ℂ) (hzero : χ.LFunction s = 0) :
    (liftLeft (b := b) χ).LFunction s = 0 := by
  letI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  rw [liftLeft, DirichletCharacter.LFunction_changeLevel _ χ (.inl hχ), hzero, zero_mul]

/-- An Euler factor at one has norm at most two. -/
theorem norm_eulerFactor_one_le_two {b : ℕ} (ψ : DirichletCharacter ℂ b)
    {p : ℕ} (hp : p.Prime) :
    ‖1 - ψ (p : ZMod b) * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by exact le_trans (by norm_num) hp.two_le)
  have hpp : (0 : ℝ) < p := by linarith
  have hpow : ‖(p : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 := by
    rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
    exact (inv_le_one₀ hpp).2 hp1
  have hprod : ‖ψ (p : ZMod b) * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (ψ.norm_le_one _) hpow (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖ψ (p : ZMod b) * (p : ℂ) ^ (-(1 : ℂ))‖ := norm_sub_le _ _
    _ ≤ 2 := by simp only [norm_one]; linarith

/-- The norm of the finite Euler product over the fixed extra level is at
most `2` to the number of its prime divisors. -/
theorem norm_eulerProduct_one_le {a b : ℕ} (ψ : DirichletCharacter ℂ b) :
    ‖∏ p ∈ a.primeFactors, (1 - ψ (p : ZMod b) * (p : ℂ) ^ (-(1 : ℂ)))‖ ≤
      (2 : ℝ) ^ a.primeFactors.card := by
  rw [norm_prod]
  have h := Finset.prod_le_prod (s := a.primeFactors)
    (f := fun p : ℕ => ‖1 - ψ (p : ZMod b) * (p : ℂ) ^ (-(1 : ℂ))‖)
    (g := fun _ : ℕ => (2 : ℝ)) (fun _ _ => norm_nonneg _)
    (fun p hp => norm_eulerFactor_one_le_two ψ (Nat.prime_of_mem_primeFactors hp))
  simpa only [Finset.prod_const] using h

/-- In the Euler product for induction from level `b` to level `a*b`,
all factors belonging only to `b` equal one. -/
theorem eulerProduct_mul_eq_left {a b : ℕ} [NeZero a] [NeZero b]
    (ψ : DirichletCharacter ℂ b) (s : ℂ) :
    (∏ p ∈ (a * b).primeFactors, (1 - ψ (p : ZMod b) * (p : ℂ) ^ (-s))) =
      ∏ p ∈ a.primeFactors, (1 - ψ (p : ZMod b) * (p : ℂ) ^ (-s)) := by
  rw [Nat.primeFactors_mul (NeZero.ne a) (NeZero.ne b)]
  symm
  apply Finset.prod_subset Finset.subset_union_left
  intro p hp hpa
  have hpb : p ∈ b.primeFactors := (Finset.mem_union.mp hp).resolve_left hpa
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpb
  have hpdvd : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
  have hunit : ¬IsUnit (p : ZMod b) := by
    rw [ZMod.isUnit_iff_coprime, hpprime.coprime_iff_not_dvd]
    exact not_not_intro hpdvd
  simp [MulChar.map_nonunit ψ hunit]

/-- Inducing to `a*b` increases the value at one by at most a factor depending
only on `a`. -/
theorem norm_liftRight_one_le {a b : ℕ} [NeZero a] [NeZero b]
    (ψ : DirichletCharacter ℂ b) (hψ : ψ ≠ 1) :
    ‖(liftRight (a := a) ψ).LFunction 1‖ ≤
      (2 : ℝ) ^ a.primeFactors.card * ‖ψ.LFunction 1‖ := by
  letI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  rw [liftRight, DirichletCharacter.LFunction_changeLevel _ ψ (.inl hψ),
    eulerProduct_mul_eq_left ψ 1, norm_mul]
  have h := norm_eulerProduct_one_le (a := a) ψ
  calc
    _ ≤ ‖ψ.LFunction 1‖ * (2 : ℝ) ^ a.primeFactors.card :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

#print axioms liftLeft_sq
#print axioms liftRight_sq
#print axioms liftLeft_ne_one
#print axioms liftRight_ne_one
#print axioms liftLeft_ne_liftRight_of_ne_levels
#print axioms lift_product_ne_one
#print axioms liftLeft_preserves_zero
#print axioms norm_eulerFactor_one_le_two
#print axioms eulerProduct_mul_eq_left
#print axioms norm_liftRight_one_le
end GPY.SiegelInducedCharacters
