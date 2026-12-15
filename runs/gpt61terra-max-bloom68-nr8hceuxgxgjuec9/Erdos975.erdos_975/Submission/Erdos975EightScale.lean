import Submission.Erdos975EightFamily
import Submission.Erdos975TwoCorrection

/-!
# Nonmonic families with an explicit exceptional-prime factor

For each natural `s` and integer `b`, the polynomials
`(2^s X + b)² − 2` and `(2^s X + b)² + 2` have positive root means.
For `s > 0`, all odd-prime root counts agree with the monic base polynomial.
At 2, the root count is 2 if `b` is even and 0 if `b` is odd; there are no
roots modulo 4.  The resulting mean is respectively `4/3` or `2/3` times
the base mean.  Nonprimitive cases are included.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975EightScale

open Erdos975SourceAudit Erdos975QuadraticArithmetic Erdos975EightArithmetic
open Erdos975EightMean Erdos975EightFamily Erdos975ArithmeticMeanTransfer Erdos975TwoCorrection

/-- The scaled and translated quadratic, with slope `2^s`. -/
noncomputable def scaledQuadratic (negative : Bool) (s : ℕ) (b : ℤ) : ℤ[X] :=
  (quadratic negative).comp (C (((2 ^ s : ℕ) : ℤ)) * X + C b)

lemma scaledQuadratic_eval (negative : Bool) (s : ℕ) (b : ℤ) (q : ℕ) (x : ZMod q) :
    ((scaledQuadratic negative s b).map (Int.castRingHom (ZMod q))).eval x =
      ((quadratic negative).map (Int.castRingHom (ZMod q))).eval
        (((2 ^ s : ℕ) : ZMod q) * x + (b : ZMod q)) := by
  simp [scaledQuadratic, Polynomial.map_comp, Polynomial.eval_comp]

/-- Whenever the slope is invertible modulo `q`, scaling and translation
are a bijection on roots. -/
noncomputable def scaledRootsEquiv (negative : Bool) (s : ℕ) (b : ℤ) (q : ℕ)
    (hcop : (2 ^ s).Coprime q) :
    {x : ZMod q // ((scaledQuadratic negative s b).map
      (Int.castRingHom (ZMod q))).IsRoot x} ≃
    {x : ZMod q // ((quadratic negative).map
      (Int.castRingHom (ZMod q))).IsRoot x} := by
  let hu : IsUnit (((2 ^ s : ℕ) : ZMod q)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  let E : ZMod q ≃ ZMod q :=
    (MulAction.toPerm hu.unit).trans (Equiv.addRight (b : ZMod q))
  apply E.subtypeEquiv
  intro x
  have hE : E x = (((2 ^ s : ℕ) : ZMod q) * x + (b : ZMod q)) := by
    simp [E, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, IsUnit.unit_spec]
  change ((scaledQuadratic negative s b).map (Int.castRingHom (ZMod q))).eval x = 0 ↔
    ((quadratic negative).map (Int.castRingHom (ZMod q))).eval (E x) = 0
  rw [scaledQuadratic_eval, hE]

lemma scaled_rootCoeff_eq_of_coprime (negative : Bool) (s : ℕ) (b : ℤ) (q : ℕ)
    (hcop : (2 ^ s).Coprime q) :
    polynomialRootCoeff (scaledQuadratic negative s b) q = polynomialRootCoeff (quadratic negative) q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hc := Nat.card_congr (scaledRootsEquiv negative s b q hcop)
    simpa [polynomialRootCoeff, hq] using congrArg (fun n : ℕ ↦ (n : ℝ)) hc

lemma scaled_rootCoeff_odd_prime_power (negative : Bool) (s : ℕ) (b : ℤ)
    (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    polynomialRootCoeff (scaledQuadratic negative s b) (p ^ k) =
      polynomialRootCoeff (quadratic negative) (p ^ k) := by
  have hcop : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  exact scaled_rootCoeff_eq_of_coprime negative s b (p ^ k) ((hcop.pow_left s).pow_right k)

/-- The actual coefficient at the exceptional prime 2. -/
noncomputable def twoMultiplicity (b : ℤ) : ℝ := if (b : ZMod 2) = 0 then 2 else 0

lemma twoMultiplicity_nonneg (b : ℤ) : 0 ≤ twoMultiplicity b := by
  simp [twoMultiplicity]
  split_ifs <;> norm_num

lemma scaled_root_two_iff (negative : Bool) (s : ℕ) (hs : 0 < s) (b : ℤ) (x : ZMod 2) :
    ((scaledQuadratic negative s b).map (Int.castRingHom (ZMod 2))).IsRoot x ↔
      (b : ZMod 2) = 0 := by
  have hpow : (((2 ^ s : ℕ) : ZMod 2)) = 0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact dvd_pow_self 2 (by omega)
  have hd : (radicand negative : ZMod 2) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    cases negative <;> simp [radicand, h2]
  change ((scaledQuadratic negative s b).map (Int.castRingHom (ZMod 2))).eval x = 0 ↔ _
  rw [scaledQuadratic_eval]
  simp [hpow, quadratic, hd, pow_eq_zero_iff]

lemma scaled_rootCoeff_two (negative : Bool) (s : ℕ) (hs : 0 < s) (b : ℤ) :
    polynomialRootCoeff (scaledQuadratic negative s b) 2 = twoMultiplicity b := by
  classical
  by_cases hb : (b : ZMod 2) = 0
  · have he : {x : ZMod 2 // ((scaledQuadratic negative s b).map
          (Int.castRingHom (ZMod 2))).IsRoot x} ≃ ZMod 2 :=
      Equiv.subtypeUnivEquiv (fun x ↦ (scaled_root_two_iff negative s hs b x).mpr hb)
    have hc : Nat.card {x : ZMod 2 // ((scaledQuadratic negative s b).map
          (Int.castRingHom (ZMod 2))).IsRoot x} = 2 := by
      rw [Nat.card_congr he, Nat.card_zmod]
    change (Nat.card {x : ZMod 2 // ((scaledQuadratic negative s b).map
        (Int.castRingHom (ZMod 2))).IsRoot x} : ℝ) = twoMultiplicity b
    rw [hc]
    simp [twoMultiplicity, hb]
  · have hempty : IsEmpty {x : ZMod 2 // ((scaledQuadratic negative s b).map
          (Int.castRingHom (ZMod 2))).IsRoot x} := by
      constructor
      intro x
      exact hb ((scaled_root_two_iff negative s hs b x.1).mp x.2)
    have hc : Nat.card {x : ZMod 2 // ((scaledQuadratic negative s b).map
          (Int.castRingHom (ZMod 2))).IsRoot x} = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
    change (Nat.card {x : ZMod 2 // ((scaledQuadratic negative s b).map
        (Int.castRingHom (ZMod 2))).IsRoot x} : ℝ) = twoMultiplicity b
    rw [hc]
    simp [twoMultiplicity, hb]

lemma no_scaled_root_mod_four (negative : Bool) (s : ℕ) (b : ℤ) (x : ZMod 4) :
    ¬ ((scaledQuadratic negative s b).map (Int.castRingHom (ZMod 4))).IsRoot x := by
  intro h
  apply no_quadratic_root_mod_four negative (((2 ^ s : ℕ) : ZMod 4) * x + (b : ZMod 4))
  change ((quadratic negative).map (Int.castRingHom (ZMod 4))).eval _ = 0
  rw [← scaledQuadratic_eval]
  exact h

lemma scaled_rootCoeff_two_power (negative : Bool) (s : ℕ) (b : ℤ) (k : ℕ) (hk : 2 ≤ k) :
    polynomialRootCoeff (scaledQuadratic negative s b) (2 ^ k) = 0 := by
  classical
  let red : ZMod (2 ^ k) →+* ZMod 4 := ZMod.castHom (by
    change 2 ^ 2 ∣ 2 ^ k
    exact pow_dvd_pow _ hk) (ZMod 4)
  have hempty : IsEmpty {r : ZMod (2 ^ k) //
      (((scaledQuadratic negative s b).map (Int.castRingHom (ZMod (2 ^ k))))).IsRoot r} := by
    constructor
    intro r
    have h := int_poly_eval_natural (scaledQuadratic negative s b) red r.1
    have hz : (((scaledQuadratic negative s b).map (Int.castRingHom (ZMod (2 ^ k))))).eval r.1 = 0 := r.2
    rw [hz, map_zero] at h
    exact no_scaled_root_mod_four negative s b (red r.1) h.symm
  change (if 2 ^ k = 0 then 0 else (Nat.card {r : ZMod (2 ^ k) //
      (((scaledQuadratic negative s b).map (Int.castRingHom (ZMod (2 ^ k))))).IsRoot r} : ℝ)) = 0
  rw [if_neg (pow_ne_zero k (by decide : 2 ≠ 0))]
  have hcard : Nat.card {r : ZMod (2 ^ k) //
      (((scaledQuadratic negative s b).map (Int.castRingHom (ZMod (2 ^ k))))).IsRoot r} = 0 :=
    Nat.card_eq_zero.mpr (Or.inl hempty)
  rw [hcard]
  norm_num

/-- At 2, the monic root series is `1 + T`, exactly as for the
squarefree-indicator coefficients. -/
lemma quadratic_root_two_pow_eq_squarefree (negative : Bool) (k : ℕ) :
    polynomialRootCoeff (quadratic negative) (2 ^ k) = squarefreeCoeff (2 ^ k) := by
  cases k with
  | zero => simp [polynomialRootCoeff_one, squarefreeCoeff_one]
  | succ k =>
    cases k with
    | zero => simp [rho_quadratic_two, squarefreeCoeff_prime 2 Nat.prime_two]
    | succ k =>
      rw [rho_quadratic_two_power negative (k + 2) (by omega),
        squarefreeCoeff_prime_pow_ge_two 2 (k + 2) Nat.prime_two (by omega)]

lemma correction_mul_quadratic_two_pow_succ (negative : Bool) (d : ℝ) (k : ℕ) :
    (twoCorrection d * polynomialRootCoeff (quadratic negative)) (2 ^ (k + 1)) =
      twoCorrection d (2 ^ (k + 1)) + twoCorrection d (2 ^ k) := by
  rw [mul_comm]
  have hlocal : (polynomialRootCoeff (quadratic negative) * twoCorrection d) (2 ^ (k + 1)) =
      (squarefreeCoeff * twoCorrection d) (2 ^ (k + 1)) := by
    rw [convolution_prime_pow _ _ _ _ Nat.prime_two,
      convolution_prime_pow _ _ _ _ Nat.prime_two]
    apply Finset.sum_congr rfl
    intro i hi
    rw [quadratic_root_two_pow_eq_squarefree]
  rw [hlocal, squarefree_convolution_prime_pow_succ _ _ _ Nat.prime_two]

lemma correction_mul_quadratic_odd_pow_succ (negative : Bool) (d : ℝ)
    (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (twoCorrection d * polynomialRootCoeff (quadratic negative)) (p ^ (k + 1)) =
      polynomialRootCoeff (quadratic negative) (p ^ (k + 1)) := by
  rw [convolution_prime_pow _ _ _ _ hp, Finset.sum_range_succ']
  have hzero : (∑ i ∈ Finset.range (k + 1),
      twoCorrection d (p ^ (i + 1)) * polynomialRootCoeff (quadratic negative)
        (p ^ (k + 1 - (i + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [twoCorrection_prime_pow_odd d p i hp hp2]
  rw [hzero]
  simp [twoCorrection_one]

/-- Prime-power equality, including the completely explicit bad-prime
correction; the equality at every modulus follows by multiplicativity. -/
theorem scaled_rootCoeff_factor (negative : Bool) (s : ℕ) (hs : 0 < s) (b : ℤ) :
    polynomialRootCoeff (scaledQuadratic negative s b) =
      twoCorrection (twoMultiplicity b) * polynomialRootCoeff (quadratic negative) := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (polynomialRootCoeff_multiplicative _) _
    ((twoCorrection_multiplicative _).mul (polynomialRootCoeff_multiplicative _))).2
  intro p k hp
  cases k with
  | zero => simp [polynomialRootCoeff_one, twoCorrection_one]
  | succ k =>
    by_cases hp2 : p = 2
    · subst p
      rw [correction_mul_quadratic_two_pow_succ]
      cases k with
      | zero =>
        have hc2 : twoCorrection (twoMultiplicity b) 2 = twoMultiplicity b - 1 := by
          simpa using twoCorrection_two_pow_succ (twoMultiplicity b) 0
        simp only [Nat.reduceAdd, pow_one, pow_zero, scaled_rootCoeff_two negative s hs b,
          twoCorrection_one, hc2]
        ring
      | succ k =>
        rw [scaled_rootCoeff_two_power negative s b (k + 2) (by omega),
          twoCorrection_two_pow_succ, twoCorrection_two_pow_succ, pow_succ]
        ring
    · rw [scaled_rootCoeff_odd_prime_power negative s b p (k + 1) hp hp2,
        correction_mul_quadratic_odd_pow_succ negative _ p k hp hp2]

/-- The scaled root-mean constant for `s > 0`, with both local cases included. -/
noncomputable def scaledMean (negative : Bool) (b : ℤ) : ℝ :=
  ((twoMultiplicity b + 2) / 3) * quadraticMean8 negative

lemma scaledMean_pos (negative : Bool) (b : ℤ) : 0 < scaledMean negative b := by
  dsimp [scaledMean]
  have hb := twoMultiplicity_nonneg b
  exact mul_pos (by positivity) (quadraticMean8_pos negative)

/-- The exact ordinary mean for each nontrivial power-of-two slope. -/
theorem scaled_root_mean (negative : Bool) (s : ℕ) (hs : 0 < s) (b : ℤ) :
    Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (scaledQuadratic negative s b) q) / (N : ℝ))
      atTop (𝓝 (scaledMean negative b)) := by
  have hset (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hbase : Tendsto (fun N : ℕ ↦
      arithmeticSum (polynomialRootCoeff (quadratic negative)) N / (N : ℝ)) atTop
      (𝓝 (quadraticMean8 negative)) := by
    simpa only [arithmeticSum, hset] using quadraticRoot8_mean negative
  have h := arithmetic_convolution_mean (polynomialRootCoeff (quadratic negative))
    (twoCorrection (twoMultiplicity b)) (quadraticMean8 negative) hbase
    (twoCorrection_summable_norm _)
  rw [← scaled_rootCoeff_factor negative s hs b] at h
  simpa only [arithmeticSum, hset, scaledMean, twoCorrection_mass] using h

/-- Uniform existence statement for every `s`, including `s=0`. -/
theorem all_scaled_root_means_positive (negative : Bool) (s : ℕ) (b : ℤ) :
    ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Finset.Icc 1 N, polynomialRootCoeff (scaledQuadratic negative s b) q) / (N : ℝ))
      atTop (𝓝 C) := by
  by_cases hs : s = 0
  · subst s
    simpa [scaledQuadratic, translatedQuadratic] using translated_root_mean_positive negative b
  · exact ⟨scaledMean negative b, scaledMean_pos negative b,
      scaled_root_mean negative s (Nat.pos_of_ne_zero hs) b⟩

#print axioms scaled_rootCoeff_factor
#print axioms scaled_root_mean
#print axioms all_scaled_root_means_positive
end Erdos975EightScale
