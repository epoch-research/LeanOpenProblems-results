import Submission.Erdos975GoodCorrectionSummability

/-!
# Exceptional-prime root estimates

A nonzero resultant bounds the possible `p`-adic order of the derivative at
any sufficiently accurate root.  Two such roots that agree to sufficiently
many fixed digits must then agree to all but a fixed number of digits.  The
argument is entirely over the integers; no unproved Hensel bound is assumed.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975BadPrimeRoots

open Erdos975SourceAudit Erdos975GoodPrimes Erdos975LocalCorrection
open Erdos975GoodCorrectionSummability

variable (p : ℕ) [Fact p.Prime]

/-- If `R` is nonzero, its `p`-adic valuation gives an exponent whose next
power of `p` does not divide `R`. -/
lemma pow_succ_padicValInt_not_dvd (R : ℤ) (hR : R ≠ 0) :
    ¬ (p : ℤ) ^ (padicValInt p R + 1) ∣ R := by
  rw [padicValInt_dvd_iff]
  simp [hR]

/-- Resultant-controlled separation: two roots modulo `p^k` that agree
modulo `p^(t+1)` agree modulo `p^(k-t)`, where `t` is the `p`-adic
valuation of the derivative resultant. -/
theorem roots_close_of_resultant (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hR : derivativeResultant f ≠ 0) (k : ℕ)
    (hk : padicValInt p (derivativeResultant f) + 1 ≤ k)
    (x y : ℤ)
    (hfx : (p : ℤ) ^ k ∣ f.eval x) (hfy : (p : ℤ) ^ k ∣ f.eval y)
    (hxy : (p : ℤ) ^ (padicValInt p (derivativeResultant f) + 1) ∣ y - x) :
    (p : ℤ) ^ (k - padicValInt p (derivativeResultant f)) ∣ y - x := by
  let t := padicValInt p (derivativeResultant f)
  have hRnot : ¬ (p : ℤ) ^ (t + 1) ∣ derivativeResultant f :=
    pow_succ_padicValInt_not_dvd p _ hR
  obtain ⟨a, b, ha, hb, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    f f.derivative le_rfl le_rfl (Or.inl hfdeg)
  have heval := congrArg (fun g : ℤ[X] ↦ g.eval x) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at heval
  have hsmall : (p : ℤ) ^ (t + 1) ∣ f.eval x :=
    (pow_dvd_pow _ hk).trans hfx
  have hdernot : ¬ (p : ℤ) ^ (t + 1) ∣ f.derivative.eval x := by
    intro hder
    apply hRnot
    change (p : ℤ) ^ (t + 1) ∣ f.resultant f.derivative
    rw [← heval]
    exact dvd_add (dvd_mul_of_dvd_left hsmall _) (dvd_mul_of_dvd_left hder _)
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f x (y - x)
  have hc' : c * (y - x) ^ 2 + f.derivative.eval x * (y - x) + f.eval x = f.eval y := by
    simpa using hc
  let B : ℤ := f.derivative.eval x + c * (y - x)
  have hBnot : ¬ (p : ℤ) ^ (t + 1) ∣ B := by
    intro hB
    apply hdernot
    have hdelta : (p : ℤ) ^ (t + 1) ∣ c * (y - x) := dvd_mul_of_dvd_right hxy _
    have h := dvd_sub hB hdelta
    simpa [B] using h
  have hBne : B ≠ 0 := by
    intro h
    exact hBnot (h.symm ▸ dvd_zero _)
  have hBval : padicValInt p B ≤ t := by
    by_contra h
    apply hBnot
    apply (padicValInt_dvd_iff (t + 1) B).mpr
    exact Or.inr (by omega)
  have hdiff : f.eval y - f.eval x = (y - x) * B := by
    rw [← hc']
    dsimp [B]
    ring
  have hmul : (p : ℤ) ^ k ∣ (y - x) * B := by
    rw [← hdiff]
    exact dvd_sub hfy hfx
  by_cases hxy0 : y - x = 0
  · simp [hxy0]
  · have hmulne : (y - x) * B ≠ 0 := mul_ne_zero hxy0 hBne
    have hval : k ≤ padicValInt p ((y - x) * B) :=
      ((padicValInt_dvd_iff k _).mp hmul).resolve_left hmulne
    rw [padicValInt.mul hxy0 hBne] at hval
    apply (padicValInt_dvd_iff _ _).mpr
    exact Or.inr (by omega)

/-- A root in `ZMod (p^k)` has an integer representative whose polynomial
evaluation is divisible by `p^k`. -/
lemma root_val_dvd (f : ℤ[X]) (k : ℕ) (x : ZMod (p ^ k))
    (hx : (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot x) :
    (p : ℤ) ^ k ∣ f.eval (x.val : ℤ) := by
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := Polynomial.eval₂_at_apply (p := f) (Int.castRingHom (ZMod (p ^ k)))
    (x.val : ℤ)
  rw [← Polynomial.eval_map] at h
  simp only [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  have hzero : ((f.eval (x.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 := by
    rw [← h]
    exact hx
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval (x.val : ℤ)) (p ^ k)).mp hzero
  simpa only [Nat.cast_pow] using hd

/-- A nonzero derivative resultant gives a uniform-in-`k` bound on the
number of roots modulo each `p^k`, including at bad primes. -/
theorem card_roots_prime_power_le_resultant (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hR : derivativeResultant f ≠ 0) (k : ℕ) :
    Nat.card {x : ZMod (p ^ k) //
      (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot x} ≤
      p ^ (2 * padicValInt p (derivativeResultant f) + 1) := by
  classical
  let t := padicValInt p (derivativeResultant f)
  letI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  by_cases hsmall : k ≤ 2 * t + 1
  · have hc : Nat.card {x : ZMod (p ^ k) //
        (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot x} ≤ Nat.card (ZMod (p ^ k)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_zmod] at hc
    exact hc.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hsmall)
  · have hlarge : 2 * t + 1 < k := by omega
    have ht : t + 1 ≤ k := by omega
    have hpow : p ^ t * p ^ (k - t) = p ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hdiv : p ^ (t + 1) ∣ p ^ k := pow_dvd_pow p ht
    have hquot (x : ZMod (p ^ k)) : x.val / p ^ (k - t) < p ^ t := by
      apply (Nat.div_lt_iff_lt_mul (pow_pos (Fact.out : p.Prime).pos _)).mpr
      rw [hpow]
      exact ZMod.val_lt x
    let label : {x : ZMod (p ^ k) //
        (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot x} →
        ZMod (p ^ (t + 1)) × Fin (p ^ t) := fun x ↦
      (ZMod.castHom hdiv (ZMod (p ^ (t + 1))) x.1, ⟨x.1.val / p ^ (k - t), hquot x.1⟩)
    have hinj : Function.Injective label := by
      intro x y hlabel
      have hred : (ZMod.castHom hdiv (ZMod (p ^ (t + 1)))) x.1 =
          (ZMod.castHom hdiv (ZMod (p ^ (t + 1)))) y.1 := congrArg Prod.fst hlabel
      simp only [ZMod.castHom_apply, ZMod.cast_eq_val] at hred
      have hxy : (p : ℤ) ^ (t + 1) ∣ (y.1.val : ℤ) - (x.1.val : ℤ) := by
        have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x.1.val : ℤ)
          (y.1.val : ℤ) (p ^ (t + 1))).mp (by exact_mod_cast hred)
        simpa only [Nat.cast_pow] using hd
      have hclose := roots_close_of_resultant p f hfdeg hR k ht (x.1.val : ℤ) (y.1.val : ℤ)
        (root_val_dvd p f k x.1 x.2) (root_val_dvd p f k y.1 y.2) hxy
      have hmod : x.1.val % p ^ (k - t) = y.1.val % p ^ (k - t) := by
        apply (Nat.modEq_iff_dvd).mpr
        simpa only [Nat.cast_pow] using hclose
      have hq : x.1.val / p ^ (k - t) = y.1.val / p ^ (k - t) :=
        congrArg (fun z : ZMod (p ^ (t + 1)) × Fin (p ^ t) ↦ z.2.val) hlabel
      have hv : x.1.val = y.1.val := by
        calc
          x.1.val = x.1.val % p ^ (k - t) + p ^ (k - t) * (x.1.val / p ^ (k - t)) :=
            (Nat.mod_add_div _ _).symm
          _ = y.1.val % p ^ (k - t) + p ^ (k - t) * (y.1.val / p ^ (k - t)) := by
            rw [hmod, hq]
          _ = y.1.val := Nat.mod_add_div _ _
      exact Subtype.ext (ZMod.val_injective (p ^ k) hv)
    have hc := Nat.card_le_card_of_injective label hinj
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_fin, ← pow_add] at hc
    have he : t + 1 + t = 2 * t + 1 := by omega
    simpa only [he] using hc

/-- The same uniform exceptional-prime estimate for the real root-count
arithmetic function. -/
theorem rootCoeff_prime_power_le_resultant (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hR : derivativeResultant f ≠ 0) (k : ℕ) :
    polynomialRootCoeff f (p ^ k) ≤
      ((p ^ (2 * padicValInt p (derivativeResultant f) + 1) : ℕ) : ℝ) := by
  have hc := card_roots_prime_power_le_resultant p f hfdeg hR k
  have hc' : (Nat.card {x : ZMod (p ^ k) //
      (f.map (Int.castRingHom (ZMod (p ^ k)))).IsRoot x} : ℝ) ≤
      ((p ^ (2 * padicValInt p (derivativeResultant f) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hc
  simpa [polynomialRootCoeff, (Fact.out : p.Prime).ne_zero] using hc'

/-- The weighted root series converges absolutely at every prime, including
those dividing the resultant. -/
theorem root_local_norm_summable_of_resultant_ne_zero (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hR : derivativeResultant f ≠ 0) :
    Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  apply root_local_norm_summable_of_bounded p f
    ((p ^ (2 * padicValInt p (derivativeResultant f) + 1) : ℕ) : ℝ)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (polynomialRootCoeff_nonneg f _)]
  exact rootCoeff_prime_power_le_resultant p f hfdeg hR k

/-- Rational separability is enough for convergence at every prime. -/
theorem root_local_norm_summable_of_separable (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) :=
  root_local_norm_summable_of_resultant_ne_zero p f hfdeg
    (derivativeResultant_ne_zero_of_separable f hsep)

#print axioms rootCoeff_prime_power_le_resultant
#print axioms root_local_norm_summable_of_separable
#print axioms root_val_dvd
#print axioms card_roots_prime_power_le_resultant
#print axioms roots_close_of_resultant

end Erdos975BadPrimeRoots
