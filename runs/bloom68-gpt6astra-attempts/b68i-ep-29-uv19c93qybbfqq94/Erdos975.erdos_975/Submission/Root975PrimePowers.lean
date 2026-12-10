import Submission.Root975Mean

set_option autoImplicit false

/-!
# Uniform bounds for roots modulo prime powers

This file uses the literal `Root975Mean.rootCount`.  The proof uses an integral
Bézout identity with the derivative and elementary separation of modular roots;
it does not use existence of Hensel lifts.

## Main results

* `exists_uniform_prime_pow_rootCount_bound`: for every irreducible integer
  polynomial of positive degree, one bound works for all primes and all exponents.
* `exists_uniform_prime_pow_rootCount_bound_of_separable`: the stronger result
  for any integer polynomial separable over `ℚ`, without primitivity or monicity.
* `rootCount_prime_pow_le_bezout_bound`: from `U * f + V * f.derivative = C D`
  with `D ≠ 0`, the explicit uniform bound is `max (max 1 f.natDegree) (D.natAbs ^ 3)`.
* `rootCount_prime_pow_le_natDegree_of_bezout`: at primes not dividing `D`,
  every positive prime power has at most `f.natDegree` roots.

All prime powers, including bad primes and exponent zero, occur in the final
uniform bound. This supplies a prime-power estimate, not a root-count mean.
-/

noncomputable section

open Finset Polynomial
open scoped nonZeroDivisors

namespace Root975Mean

/-- Clear denominators in the separability Bézout identity over `ℚ`. -/
theorem exists_integer_derivative_bezout (f : ℤ[X])
    (hf : (f.map (algebraMap ℤ ℚ)).Separable) :
    ∃ (D : ℤ) (U V : ℤ[X]), D ≠ 0 ∧ U * f + V * f.derivative = C D := by
  obtain ⟨u, v, huv⟩ := hf
  obtain ⟨a, ha, hu⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  obtain ⟨b, hb, hv⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) v
  rw [mem_nonZeroDivisors_iff_ne_zero] at ha hb
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu hv
  refine ⟨a * b, C b * IsLocalization.integerNormalization (nonZeroDivisors ℤ) u,
    C a * IsLocalization.integerNormalization (nonZeroDivisors ℤ) v,
    mul_ne_zero ha hb, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, hv,
    ← derivative_map, map_mul]
  calc
    _ = C ((algebraMap ℤ ℚ) a * (algebraMap ℤ ℚ) b) *
        (u * f.map (algebraMap ℤ ℚ) + v * (f.map (algebraMap ℤ ℚ)).derivative) := by
      simp only [map_mul]
      ring
    _ = _ := by rw [huv, mul_one, map_mul]

/-- A bounded loss of prime powers when cancelling an integer factor. -/
theorem prime_pow_dvd_left_of_not_dvd_right {p k T : ℕ} (hp : p.Prime)
    {a b : ℤ} (hb : ¬ (p : ℤ) ^ (T + 1) ∣ b)
    (hab : (p : ℤ) ^ k ∣ a * b) : (p : ℤ) ^ (k - T) ∣ a := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · simp [ha]
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero _)
  have ha' := Int.natAbs_ne_zero.mpr ha
  have hb' := Int.natAbs_ne_zero.mpr hb0
  have hprod : p ^ k ∣ a.natAbs * b.natAbs := by
    simpa only [← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_mul] using hab
  have hnot : ¬ p ^ (T + 1) ∣ b.natAbs := by
    simpa only [← Int.natCast_pow, Int.natCast_dvd] using hb
  have hval := (padicValNat_dvd_iff_le (mul_ne_zero ha' hb')).mp hprod
  rw [padicValNat.mul ha' hb'] at hval
  have hbound : padicValNat p b.natAbs ≤ T := by
    have := mt (padicValNat_dvd_iff_le hb').mpr hnot
    omega
  have hout : p ^ (k - T) ∣ a.natAbs :=
    (padicValNat_dvd_iff_le ha').mpr (by omega)
  simpa only [← Int.natCast_pow, Int.natCast_dvd] using hout

/-- If two roots are congruent modulo `p^(T+1)`, their difference is divisible
by `p^(k-T)`.  Only the nondivisibility of the Bézout constant is needed. -/
theorem root_separation_of_bezout {f U V : ℤ[X]} {D : ℤ}
    (hbez : U * f + V * f.derivative = C D)
    {p T k : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ^ (T + 1) ∣ D)
    (hk : T < k) {a b : ℤ}
    (ha : (p : ℤ) ^ k ∣ f.eval a) (hb : (p : ℤ) ^ k ∣ f.eval b)
    (hab : (p : ℤ) ^ (T + 1) ∣ b - a) :
    (p : ℤ) ^ (k - T) ∣ b - a := by
  have hderiv : ¬ (p : ℤ) ^ (T + 1) ∣ f.derivative.eval a := by
    intro hd
    apply hD
    have heval := congrArg (fun g : ℤ[X] => g.eval a) hbez
    simp only [eval_add, eval_mul, eval_C] at heval
    rw [← heval]
    exact dvd_add
      (dvd_mul_of_dvd_right ((pow_dvd_pow (p : ℤ) hk).trans ha) _)
      (dvd_mul_of_dvd_right hd _)
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (b - a)
  have hTaylor : f.eval b - f.eval a =
      (b - a) * (f.derivative.eval a + (b - a) * c) := by
    rw [show a + (b - a) = b by ring] at hc
    linear_combination -hc
  have hfactor : ¬ (p : ℤ) ^ (T + 1) ∣
      f.derivative.eval a + (b - a) * c := by
    intro hd
    apply hderiv
    simpa only [add_sub_cancel_right] using
      (dvd_sub hd (dvd_mul_of_dvd_left hab c))
  apply prime_pow_dvd_left_of_not_dvd_right hp hfactor
  rw [← hTaylor]
  exact dvd_sub hb ha

/-- The trivial estimate for the literal residue count (also at modulus zero). -/
theorem rootCount_le_modulus (f : ℤ[X]) (q : ℕ) : rootCount f q ≤ q := by
  simpa only [rootCount, card_range] using
    (card_filter_le (range q) (fun r : ℕ => (q : ℤ) ∣ f.eval (r : ℤ)))

/-- An elementary local bound, uniform in the prime-power exponent.  For `k > T`,
encode each literal root `r` by `(r % p^(T+1), r / p^(k-T))`.  Root separation
makes this encoding injective into a set of size `p^(2*T+1)`. -/
theorem rootCount_prime_pow_le_of_bezout {f U V : ℤ[X]} {D : ℤ}
    (hbez : U * f + V * f.derivative = C D)
    {p T : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ^ (T + 1) ∣ D) (k : ℕ) :
    rootCount f (p ^ k) ≤ p ^ (2 * T + 1) := by
  by_cases hk : k ≤ T
  · exact (rootCount_le_modulus f (p ^ k)).trans
      (Nat.pow_le_pow_right hp.pos (by omega))
  have hk' : T < k := by omega
  have hpow : p ^ T * p ^ (k - T) = p ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hk'.le]
  have hcard : rootCount f (p ^ k) ≤
      (range (p ^ (T + 1)) ×ˢ range (p ^ T)).card := by
    apply card_le_card_of_injOn (fun r : ℕ => (r % p ^ (T + 1), r / p ^ (k - T)))
    · intro r hr
      simp only [mem_coe, mem_product, mem_range]
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), hpow]
      exact mem_range.mp (mem_filter.mp hr).1
    · intro a ha b hb hab
      have hab₁ : a % p ^ (T + 1) = b % p ^ (T + 1) := congrArg Prod.fst hab
      have hab₂ : a / p ^ (k - T) = b / p ^ (k - T) := congrArg Prod.snd hab
      have hsep := root_separation_of_bezout hbez hp hD hk'
        (a := (a : ℤ)) (b := (b : ℤ))
        (by simpa only [Nat.cast_pow] using (mem_filter.mp ha).2)
        (by simpa only [Nat.cast_pow] using (mem_filter.mp hb).2)
        (by simpa only [Nat.cast_pow] using Nat.modEq_iff_dvd.mp hab₁)
      have hmod : a % p ^ (k - T) = b % p ^ (k - T) :=
        Nat.modEq_of_dvd (by simpa only [Nat.cast_pow] using hsep)
      have hrec := Nat.mod_add_div a (p ^ (k - T))
      rw [hmod, hab₂] at hrec
      exact hrec.symm.trans (Nat.mod_add_div b (p ^ (k - T)))
  have hexp : T + 1 + T = 2 * T + 1 := by omega
  simpa only [card_product, card_range, ← pow_add, hexp] using hcard

/-- At primes not dividing the Bézout constant, reduction of roots to the
prime field is injective.  No lifting-existence assertion is used. -/
theorem rootCount_prime_pow_le_prime_of_bezout {f U V : ℤ[X]} {D : ℤ}
    (hbez : U * f + V * f.derivative = C D)
    {p : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ∣ D) {k : ℕ} (hk : 0 < k) :
    rootCount f (p ^ k) ≤ rootCount f p := by
  apply card_le_card_of_injOn (fun r : ℕ => r % p)
  · intro r hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eval_map_natCast,
      ZMod.natCast_mod, eval_map_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply dvd_trans (dvd_pow_self (p : ℤ) (by omega : k ≠ 0))
    simpa only [Nat.cast_pow] using (mem_filter.mp hr).2
  · intro a ha b hb hab
    have hsep := root_separation_of_bezout hbez hp (T := 0)
      (by simpa only [zero_add, pow_one] using hD) hk
      (a := (a : ℤ)) (b := (b : ℤ))
      (by simpa only [Nat.cast_pow] using (mem_filter.mp ha).2)
      (by simpa only [Nat.cast_pow] using (mem_filter.mp hb).2)
      (by simpa only [zero_add, pow_one] using Nat.modEq_iff_dvd.mp hab)
    have hmod : Nat.ModEq (p ^ k) a b := Nat.modEq_of_dvd
      (by simpa only [Nat.sub_zero, Nat.cast_pow] using hsep)
    exact hmod.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1)
      (mem_range.mp (mem_filter.mp hb).1)

/-- A Bézout identity ensures that the reduction of `f` is nonzero at every
modulus not dividing its constant.  Primitivity is unnecessary here. -/
theorem map_ne_zero_of_derivative_bezout {f U V : ℤ[X]} {D : ℤ}
    (hbez : U * f + V * f.derivative = C D)
    {q : ℕ} (hD : ¬ (q : ℤ) ∣ D) :
    f.map (Int.castRingHom (ZMod q)) ≠ 0 := by
  intro hf
  have hderiv : f.derivative.map (Int.castRingHom (ZMod q)) = 0 := by
    rw [← derivative_map, hf, derivative_zero]
  have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod q))) hbez
  have hC : C (D : ZMod q) = 0 := by
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      hf, hderiv, mul_zero, add_zero, Int.coe_castRingHom] using hm.symm
  exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp (C_eq_zero.mp hC))

/-- Over a prime field, a nonzero reduction has at most `natDegree f` roots. -/
theorem rootCount_prime_le_natDegree {f : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) : rootCount f p ≤ f.natDegree := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hcard : rootCount f p ≤
      (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
    apply card_le_card_of_injOn (fun r : ℕ => (r : ZMod p))
    · intro r hr
      rw [mem_coe, Multiset.mem_toFinset, mem_roots hf, IsRoot, eval_map_natCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (mem_filter.mp hr).2
    · intro a ha b hb hab
      have hval := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] using hval
  exact hcard.trans (le_trans (Multiset.toFinset_card_le _) (f.card_roots_map_le_natDegree))

/-- The sharp degree bound at every positive prime power outside the divisors
of the Bézout constant. -/
theorem rootCount_prime_pow_le_natDegree_of_bezout {f U V : ℤ[X]} {D : ℤ}
    (hbez : U * f + V * f.derivative = C D)
    {p : ℕ} (hp : p.Prime) (hD : ¬ (p : ℤ) ∣ D) {k : ℕ} (hk : 0 < k) :
    rootCount f (p ^ k) ≤ f.natDegree :=
  (rootCount_prime_pow_le_prime_of_bezout hbez hp hD hk).trans
    (rootCount_prime_le_natDegree hp (map_ne_zero_of_derivative_bezout hbez hD))

/-- An explicit bound independent of both the prime and the exponent, from an
integral Bézout identity.  The extra `1` covers `k = 0`, even for constants. -/
theorem rootCount_prime_pow_le_bezout_bound {f U V : ℤ[X]} {D : ℤ}
    (hbez : U * f + V * f.derivative = C D) (hD : D ≠ 0)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rootCount f (p ^ k) ≤ max (max 1 f.natDegree) (D.natAbs ^ 3) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hk : k = 0
  · simpa only [hk, pow_zero, rootCount_one] using
      (le_max_left 1 f.natDegree).trans (le_max_left (max 1 f.natDegree) (D.natAbs ^ 3))
  by_cases hpD : (p : ℤ) ∣ D
  · let T := padicValNat p D.natAbs
    have hD' : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
    have hnot : ¬ (p : ℤ) ^ (T + 1) ∣ D := by
      simpa only [← Nat.cast_pow, Int.natCast_dvd] using
        (pow_succ_padicValNat_not_dvd (p := p) hD')
    have hpM : p ≤ D.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hD') (Int.natCast_dvd.mp hpD)
    have hpT : p ^ T ≤ D.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hD') pow_padicValNat_dvd
    have hbound : p ^ (2 * T + 1) ≤ D.natAbs ^ 3 := by
      calc
        _ = p ^ T * p ^ T * p := by
          rw [← pow_add, ← pow_succ]
          congr 1
          omega
        _ ≤ D.natAbs * D.natAbs * D.natAbs := Nat.mul_le_mul (Nat.mul_le_mul hpT hpT) hpM
        _ = _ := by ring
    exact (rootCount_prime_pow_le_of_bezout hbez hp hnot k).trans
      (hbound.trans (le_max_right _ _))
  · exact (rootCount_prime_pow_le_natDegree_of_bezout hbez hp hpD (Nat.pos_of_ne_zero hk)).trans
      ((le_max_right 1 f.natDegree).trans (le_max_left _ _))

/-- **Uniform prime-power root bound for every integer polynomial separable
over `ℚ`.**  The polynomial need not be monic or primitive. -/
theorem exists_uniform_prime_pow_rootCount_bound_of_separable (f : ℤ[X])
    (hf : (f.map (algebraMap ℤ ℚ)).Separable) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, rootCount f (p ^ k) ≤ B := by
  obtain ⟨D, U, V, hD, hbez⟩ := exists_integer_derivative_bezout f hf
  exact ⟨max (max 1 f.natDegree) (D.natAbs ^ 3),
    fun _ hp k => rootCount_prime_pow_le_bezout_bound hbez hD hp k⟩

/-- **Uniform prime-power root bound for every irreducible integer polynomial
of positive degree.**  This is the missing prime-power estimate for the literal
`Root975Mean.rootCount`; no root-count mean or conjectural input is assumed. -/
theorem exists_uniform_prime_pow_rootCount_bound (f : ℤ[X])
    (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, rootCount f (p ^ k) ≤ B := by
  have hprim : f.IsPrimitive := hf.isPrimitive (by omega)
  have hQ : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hf
  exact exists_uniform_prime_pow_rootCount_bound_of_separable f hQ.separable

end Root975Mean
