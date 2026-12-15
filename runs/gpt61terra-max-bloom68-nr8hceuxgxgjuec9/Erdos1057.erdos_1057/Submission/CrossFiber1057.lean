import FormalConjecturesForMathlib.NumberTheory.Carmichael
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Cross-fiber recombination for Erdős 1057

This file imports the project Carmichael definition and Mathlib only.  It does not import the problem specification,
and contains no admitted declarations.  Only finite algebraic results are checked here; the conjecture is not proved.
-/

open Nat
open scoped BigOperators

namespace CrossFiber1057
/-- `IsCarmichael` is exactly the usual unit-group Fermat condition, plus compositeness. -/
theorem carmichael_iff (n : ℕ) :
    IsCarmichael n ↔
      1 < n ∧ ¬ n.Prime ∧
        ∀ b : ℕ, n.Coprime b → b ^ (n - 1) ≡ 1 [MOD n] := by
  constructor
  · intro h
    have h1 : n.FermatPsp 1 := h 1 (by decide) (Nat.coprime_one_right n)
    refine ⟨h1.2.2, h1.2.1, ?_⟩
    intro b hc
    by_cases hb : b = 0
    · subst b
      have hn : n = 1 := (Nat.coprime_zero_right n).mp hc
      exact ((ne_of_gt h1.2.2) hn).elim
    · have hb' : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
      exact (Nat.probablePrime_iff_modEq n hb').mp (h b hb' hc).1
  · rintro ⟨hn, hnp, hp⟩ b hb hc
    exact ⟨(Nat.probablePrime_iff_modEq n hb).mpr (hp b hc), hnp, hn⟩

theorem carmichael_composite {n : ℕ} (h : IsCarmichael n) : 1 < n ∧ ¬ n.Prime := by
  exact ⟨(carmichael_iff n).mp h |>.1, (carmichael_iff n).mp h |>.2.1⟩

/-- The coprime-base Fermat condition is divisibility by the Carmichael function. -/
theorem lambda_dvd_iff_units (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.carmichael n ∣ n - 1 ↔
      ∀ b : ℕ, n.Coprime b → b ^ (n - 1) ≡ 1 [MOD n] := by
  let : NeZero n := ⟨hn⟩
  rw [ArithmeticFunction.carmichael_eq_exponent hn,
    Monoid.exponent_dvd_iff_forall_pow_eq_one]
  constructor
  · intro h b hc
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime b hc.symm
    have hu : u ^ (n - 1) = 1 := h u
    have hz : (b : ZMod n) ^ (n - 1) = 1 := by
      have ht := congrArg (fun v : (ZMod n)ˣ => (v : ZMod n)) hu
      simpa [u] using ht
    apply (ZMod.natCast_eq_natCast_iff (b ^ (n - 1)) 1 n).mp
    simpa only [Nat.cast_pow, Nat.cast_one] using hz
  · intro h u
    let b : ℕ := (u : ZMod n).val
    have hbz : (b : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val _
    have hu : IsUnit (b : ZMod n) := by rw [hbz]; exact u.isUnit
    have hc : b.Coprime n := (ZMod.isUnit_iff_coprime b n).mp hu
    have hmod := h b hc.symm
    have hz : (b : ZMod n) ^ (n - 1) = 1 := by
      have ht := (ZMod.natCast_eq_natCast_iff (b ^ (n - 1)) 1 n).mpr hmod
      simpa only [Nat.cast_pow, Nat.cast_one] using ht
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ← hbz] using hz

/-- The project's predicate is composite `n` with λ(n) ∣ n - 1. -/
theorem carmichael_iff_lambda (n : ℕ) :
    IsCarmichael n ↔ 1 < n ∧ ¬n.Prime ∧ ArithmeticFunction.carmichael n ∣ n - 1 := by
  rw [carmichael_iff]
  constructor
  · rintro ⟨hn, hnp, htest⟩
    exact ⟨hn, hnp, (lambda_dvd_iff_units n (by omega)).mpr htest⟩
  · rintro ⟨hn, hnp, hlam⟩
    exact ⟨hn, hnp, (lambda_dvd_iff_units n (by omega)).mp hlam⟩

/-- For a prime, the Carmichael function is p - 1. -/
theorem lambda_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.carmichael p = p - 1 := by
  by_cases hp2 : p = 2
  · subst p
    have h := ArithmeticFunction.carmichael_two_pow_of_le_two (n := 1) (by norm_num)
    simpa using h
  · have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
    simpa [Nat.totient_prime hp] using h

/-- For a prime p, p divides λ(p²). -/
theorem prime_dvd_lambda_sq {p : ℕ} (hp : p.Prime) :
    p ∣ ArithmeticFunction.carmichael (p * p) := by
  by_cases hp2 : p = 2
  · subst p
    have h : ArithmeticFunction.carmichael 4 = 2 := by
      simpa using ArithmeticFunction.carmichael_two_pow_of_le_two (n := 2) (by norm_num)
    norm_num [h]
  · have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 hp hp2
    rw [Nat.totient_prime_pow hp (by norm_num)] at h
    simp only [Nat.reduceSub, pow_one] at h
    rw [← pow_two, h]
    exact dvd_mul_right p (p - 1)

/-- Korselt's criterion, for the exact project definition of `IsCarmichael`. -/
theorem carmichael_iff_korselt (n : ℕ) :
    IsCarmichael n ↔ 1 < n ∧ ¬n.Prime ∧ Squarefree n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  constructor
  · intro h
    obtain ⟨hn, hnp, hLam⟩ := (carmichael_iff_lambda n).mp h
    refine ⟨hn, hnp, ?_, ?_⟩
    · apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hp2n
      have hpLam : p ∣ ArithmeticFunction.carmichael n :=
        (prime_dvd_lambda_sq hp).trans (ArithmeticFunction.carmichael_dvd hp2n)
      have hpn : p ∣ n := (dvd_mul_right p p).trans hp2n
      have hpn' : p ∣ n - 1 := hpLam.trans hLam
      have hpone : p ∣ 1 := by
        have hh := Nat.dvd_sub hpn hpn'
        have heq : n - (n - 1) = 1 := by omega
        rwa [heq] at hh
      exact hp.not_dvd_one hpone
    · intro p hp hpn
      rw [← lambda_prime hp]
      exact (ArithmeticFunction.carmichael_dvd hpn).trans hLam
  · rintro ⟨hn, hnp, hs, hcrit⟩
    apply (carmichael_iff_lambda n).mpr
    refine ⟨hn, hnp, ?_⟩
    let : NeZero n := ⟨by omega⟩
    rw [ArithmeticFunction.carmichael_factorization]
    apply Finset.lcm_dvd
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hs hprime hdiv, pow_one, lambda_prime hprime]
    exact hcrit p hprime hdiv

/-- The lambda of either factor divides the predecessor of a Carmichael product. -/
theorem factor_lambda_mod_left {a b : ℕ} (hc : IsCarmichael (a * b)) :
    a * b ≡ 1 [MOD ArithmeticFunction.carmichael a] := by
  have hn := (carmichael_iff_lambda _).mp hc
  have hd : ArithmeticFunction.carmichael a ∣ a * b - 1 :=
    (ArithmeticFunction.carmichael_dvd (dvd_mul_right a b)).trans hn.2.2
  exact ((Nat.modEq_iff_dvd' hn.1.le).mpr hd).symm

/-- The right-factor analogue. -/
theorem factor_lambda_mod_right {a b : ℕ} (hc : IsCarmichael (a * b)) :
    a * b ≡ 1 [MOD ArithmeticFunction.carmichael b] := by
  have hn := (carmichael_iff_lambda _).mp hc
  have hd : ArithmeticFunction.carmichael b ∣ a * b - 1 :=
    (ArithmeticFunction.carmichael_dvd (dvd_mul_left b a)).trans hn.2.2
  exact ((Nat.modEq_iff_dvd' hn.1.le).mpr hd).symm

/-- Exact one-sided crossover criterion for parents with no equality assumed
between their Carmichael exponents.  The crossed coprimality is explicit. -/
theorem cross_fiber_iff {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 < a₁) (hb₂ : 1 < b₂)
    (hc₁ : IsCarmichael (a₁ * b₁)) (hc₂ : IsCarmichael (a₂ * b₂)) :
    IsCarmichael (a₁ * b₂) ↔
      a₁.Coprime b₂ ∧
      b₁ ≡ b₂ [MOD ArithmeticFunction.carmichael a₁] ∧
      a₁ ≡ a₂ [MOD ArithmeticFunction.carmichael b₂] := by
  have hα := factor_lambda_mod_left hc₁
  have hβ := factor_lambda_mod_right hc₂
  constructor
  · intro hc
    have hcop : a₁.Coprime b₂ :=
      Nat.coprime_of_squarefree_mul ((carmichael_iff_korselt _).mp hc |>.2.2.1)
    have hα' := factor_lambda_mod_left hc
    have hβ' := factor_lambda_mod_right hc
    have hcoα : (ArithmeticFunction.carmichael a₁).Coprime a₁ :=
      (Nat.coprime_of_mul_modEq_one b₁ hα).symm
    have hcoβ : (ArithmeticFunction.carmichael b₂).Coprime b₂ := by
      have hβswap : b₂ * a₂ ≡ 1 [MOD ArithmeticFunction.carmichael b₂] := by
        simpa [Nat.mul_comm] using hβ
      exact (Nat.coprime_of_mul_modEq_one a₂ hβswap).symm
    refine ⟨hcop, ?_, ?_⟩
    · exact (hα.trans hα'.symm).cancel_left_of_coprime hcoα
    · exact (hβ'.trans hβ.symm).cancel_right_of_coprime hcoβ
  · rintro ⟨hcop, hleft, hright⟩
    have hα' : a₁ * b₂ ≡ 1 [MOD ArithmeticFunction.carmichael a₁] :=
      (hleft.symm.mul_left a₁).trans hα
    have hβ' : a₁ * b₂ ≡ 1 [MOD ArithmeticFunction.carmichael b₂] :=
      (hright.mul_right b₂).trans hβ
    have hn : 1 < a₁ * b₂ := by nlinarith
    apply (carmichael_iff_lambda _).mpr
    refine ⟨hn, Nat.not_prime_mul (by omega) (by omega), ?_⟩
    rw [ArithmeticFunction.carmichael_mul hcop]
    apply Nat.lcm_dvd
    · exact (Nat.modEq_iff_dvd' hn.le).mp hα'.symm
    · exact (Nat.modEq_iff_dvd' hn.le).mp hβ'.symm

/-- Both cross-products are Carmichael exactly when the cross-coprimalities
and both least-common-multiple difference congruences hold. -/
theorem cross_fiber_rectangle_iff {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 1 < a₁) (hb₁ : 1 < b₁) (ha₂ : 1 < a₂) (hb₂ : 1 < b₂)
    (hc₁ : IsCarmichael (a₁ * b₁)) (hc₂ : IsCarmichael (a₂ * b₂)) :
    (IsCarmichael (a₁ * b₂) ∧ IsCarmichael (a₂ * b₁)) ↔
      a₁.Coprime b₂ ∧ a₂.Coprime b₁ ∧
      b₁ ≡ b₂ [MOD Nat.lcm (ArithmeticFunction.carmichael a₁)
                              (ArithmeticFunction.carmichael a₂)] ∧
      a₁ ≡ a₂ [MOD Nat.lcm (ArithmeticFunction.carmichael b₁)
                              (ArithmeticFunction.carmichael b₂)] := by
  have e₁ := cross_fiber_iff ha₁ hb₂ hc₁ hc₂
  have e₂ := cross_fiber_iff ha₂ hb₁ hc₂ hc₁
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨c₁, l₁, r₁⟩ := e₁.mp h₁
    obtain ⟨c₂, l₂, r₂⟩ := e₂.mp h₂
    exact ⟨c₁, c₂, Nat.mod_lcm l₁ l₂.symm, Nat.mod_lcm r₂.symm r₁⟩
  · rintro ⟨c₁, c₂, hl, hr⟩
    constructor
    · apply e₁.mpr
      exact ⟨c₁, hl.of_dvd (Nat.dvd_lcm_left _ _), hr.of_dvd (Nat.dvd_lcm_right _ _)⟩
    · apply e₂.mpr
      exact ⟨c₂, (hl.of_dvd (Nat.dvd_lcm_right _ _)).symm,
        (hr.of_dvd (Nat.dvd_lcm_left _ _)).symm⟩

/-! An actual dyadic rectangle in four distinct lambda fibers. -/
def A₁ : ℕ := 241823231
def A₂ : ℕ := 410275151
def B₁ : ℕ := 25873398431
def B₂ : ℕ := 27054542591

theorem lambda_A₁ : ArithmeticFunction.carmichael A₁ = 10080 := by
  dsimp [A₁]
  rw [show (241823231 : ℕ) = 13 * 37 * 71 * 73 * 97 by norm_num,
    ArithmeticFunction.carmichael_mul (by norm_num : (13 * 37 * 71 * 73 : ℕ).Coprime 97),
    ArithmeticFunction.carmichael_mul (by norm_num : (13 * 37 * 71 : ℕ).Coprime 73),
    ArithmeticFunction.carmichael_mul (by norm_num : (13 * 37 : ℕ).Coprime 71),
    ArithmeticFunction.carmichael_mul (by norm_num : (13 : ℕ).Coprime 37),
    lambda_prime (by norm_num : Nat.Prime 13), lambda_prime (by norm_num : Nat.Prime 37),
    lambda_prime (by norm_num : Nat.Prime 71), lambda_prime (by norm_num : Nat.Prime 73),
    lambda_prime (by norm_num : Nat.Prime 97)]
  norm_num [Nat.lcm]

theorem lambda_A₂ : ArithmeticFunction.carmichael A₂ = 2520 := by
  dsimp [A₂]
  rw [show (410275151 : ℕ) = 11 * 13 * 19 * 29 * 41 * 127 by norm_num,
    ArithmeticFunction.carmichael_mul (by norm_num : (11 * 13 * 19 * 29 * 41 : ℕ).Coprime 127),
    ArithmeticFunction.carmichael_mul (by norm_num : (11 * 13 * 19 * 29 : ℕ).Coprime 41),
    ArithmeticFunction.carmichael_mul (by norm_num : (11 * 13 * 19 : ℕ).Coprime 29),
    ArithmeticFunction.carmichael_mul (by norm_num : (11 * 13 : ℕ).Coprime 19),
    ArithmeticFunction.carmichael_mul (by norm_num : (11 : ℕ).Coprime 13),
    lambda_prime (by norm_num : Nat.Prime 11), lambda_prime (by norm_num : Nat.Prime 13),
    lambda_prime (by norm_num : Nat.Prime 19), lambda_prime (by norm_num : Nat.Prime 29),
    lambda_prime (by norm_num : Nat.Prime 41), lambda_prime (by norm_num : Nat.Prime 127)]
  norm_num [Nat.lcm]

theorem lambda_B₁ : ArithmeticFunction.carmichael B₁ = 15120 := by
  dsimp [B₁]
  rw [show (25873398431 : ℕ) = 281 * 337 * 433 * 631 by norm_num,
    ArithmeticFunction.carmichael_mul (by norm_num : (281 * 337 * 433 : ℕ).Coprime 631),
    ArithmeticFunction.carmichael_mul (by norm_num : (281 * 337 : ℕ).Coprime 433),
    ArithmeticFunction.carmichael_mul (by norm_num : (281 : ℕ).Coprime 337),
    lambda_prime (by norm_num : Nat.Prime 281), lambda_prime (by norm_num : Nat.Prime 337),
    lambda_prime (by norm_num : Nat.Prime 433), lambda_prime (by norm_num : Nat.Prime 631)]
  norm_num [Nat.lcm]

theorem lambda_B₂ : ArithmeticFunction.carmichael B₂ = 2520 := by
  dsimp [B₂]
  rw [show (27054542591 : ℕ) = 181 * 211 * 281 * 2521 by norm_num,
    ArithmeticFunction.carmichael_mul (by norm_num : (181 * 211 * 281 : ℕ).Coprime 2521),
    ArithmeticFunction.carmichael_mul (by norm_num : (181 * 211 : ℕ).Coprime 281),
    ArithmeticFunction.carmichael_mul (by norm_num : (181 : ℕ).Coprime 211),
    lambda_prime (by norm_num : Nat.Prime 181), lambda_prime (by norm_num : Nat.Prime 211),
    lambda_prime (by norm_num : Nat.Prime 281), lambda_prime (by norm_num : Nat.Prime 2521)]
  norm_num [Nat.lcm]

theorem lambda_A₁B₁ : ArithmeticFunction.carmichael (A₁ * B₁) = 30240 := by
  rw [ArithmeticFunction.carmichael_mul (by norm_num [A₁, B₁]), lambda_A₁, lambda_B₁]
  norm_num [Nat.lcm]

theorem lambda_A₁B₂ : ArithmeticFunction.carmichael (A₁ * B₂) = 10080 := by
  rw [ArithmeticFunction.carmichael_mul (by norm_num [A₁, B₂]), lambda_A₁, lambda_B₂]
  norm_num [Nat.lcm]

theorem lambda_A₂B₁ : ArithmeticFunction.carmichael (A₂ * B₁) = 15120 := by
  rw [ArithmeticFunction.carmichael_mul (by norm_num [A₂, B₁]), lambda_A₂, lambda_B₁]
  norm_num [Nat.lcm]

theorem lambda_A₂B₂ : ArithmeticFunction.carmichael (A₂ * B₂) = 2520 := by
  rw [ArithmeticFunction.carmichael_mul (by norm_num [A₂, B₂]), lambda_A₂, lambda_B₂]
  norm_num [Nat.lcm]

theorem parent₁ : IsCarmichael (A₁ * B₁) := by
  apply (carmichael_iff_lambda _).mpr
  refine ⟨by norm_num [A₁, B₁], Nat.not_prime_mul (by norm_num [A₁]) (by norm_num [B₁]), ?_⟩
  rw [lambda_A₁B₁]
  norm_num [A₁, B₁]

theorem parent₂ : IsCarmichael (A₂ * B₂) := by
  apply (carmichael_iff_lambda _).mpr
  refine ⟨by norm_num [A₂, B₂], Nat.not_prime_mul (by norm_num [A₂]) (by norm_num [B₂]), ?_⟩
  rw [lambda_A₂B₂]
  norm_num [A₂, B₂]

theorem four_distinct_fiber_carmichaels :
    IsCarmichael (A₁ * B₁) ∧ IsCarmichael (A₁ * B₂) ∧
      IsCarmichael (A₂ * B₁) ∧ IsCarmichael (A₂ * B₂) := by
  have hc := (cross_fiber_rectangle_iff
    (a₁ := A₁) (b₁ := B₁) (a₂ := A₂) (b₂ := B₂)
    (by norm_num [A₁]) (by norm_num [B₁]) (by norm_num [A₂]) (by norm_num [B₂])
    parent₁ parent₂).mpr
    (by
      refine ⟨by norm_num [A₁, B₂], by norm_num [A₂, B₁], ?_, ?_⟩
      · rw [lambda_A₁, lambda_A₂]
        norm_num [Nat.lcm, Nat.ModEq, B₁, B₂]
      · rw [lambda_B₁, lambda_B₂]
        norm_num [Nat.lcm, Nat.ModEq, A₁, A₂])
  exact ⟨parent₁, hc.1, hc.2, parent₂⟩

/-- All four examples lie in a single multiplicative dyadic interval. -/
theorem example_dyadic_geometry :
    A₁ * B₁ < A₁ * B₂ ∧ A₁ * B₂ < A₂ * B₁ ∧ A₂ * B₁ < A₂ * B₂ ∧
      A₂ * B₂ < 2 * (A₁ * B₁) := by
  norm_num [A₁, A₂, B₁, B₂]

/-- The diagonal parents do not even admit a common cover modulus that is
both a multiple of their lambda values and a divisor of both predecessors. -/
theorem no_common_cover_modulus :
    ¬ ∃ L : ℕ, ArithmeticFunction.carmichael (A₁ * B₁) ∣ L ∧
      ArithmeticFunction.carmichael (A₂ * B₂) ∣ L ∧
      L ∣ A₁ * B₁ - 1 ∧ L ∣ A₂ * B₂ - 1 := by
  rintro ⟨L, hL₁, _, _, hL₂⟩
  rw [lambda_A₁B₁] at hL₁
  have h : 30240 ∣ A₂ * B₂ - 1 := hL₁.trans hL₂
  norm_num [A₂, B₂] at h

/-- Multiplying the whole parents fails because they share the prime 13. -/
theorem whole_parents_not_carmichael :
    ¬ IsCarmichael ((A₁ * B₁) * (A₂ * B₂)) := by
  intro hc
  have hsq := (carmichael_iff_korselt _).mp hc |>.2.2.1
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq) 13 (by norm_num) (by norm_num [A₁, A₂, B₁, B₂])

/-- A whole finite product of color blocks can be mixed under one covering
modulus, even if the blocks have different exact Carmichael exponents.  The
parent's product supplies the reference residue. -/
theorem multiblock_cover_mixing {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (L : ℕ)
    (hcop : Set.Pairwise s (Nat.Coprime.onFun f))
    (hdiv : ∀ i ∈ s, ArithmeticFunction.carmichael (f i) ∣ L)
    (hres : ∀ i ∈ s, f i ≡ g i [MOD L])
    (hbase : (∏ i ∈ s, g i) ≡ 1 [MOD L])
    (hn : 1 < ∏ i ∈ s, f i)
    (hnp : ¬ (∏ i ∈ s, f i).Prime) :
    IsCarmichael (∏ i ∈ s, f i) := by
  have hlam : ArithmeticFunction.carmichael (∏ i ∈ s, f i) ∣ L := by
    rw [ArithmeticFunction.carmichael_finsetProd hcop]
    apply Finset.lcm_dvd
    intro i hi
    exact hdiv i hi
  have hmod : (∏ i ∈ s, f i) ≡ 1 [MOD L] :=
    (Nat.ModEq.prod hres).trans hbase
  apply (carmichael_iff_lambda _).mpr
  refine ⟨hn, hnp, hlam.trans ?_⟩
  exact (Nat.modEq_iff_dvd' hn.le).mp hmod.symm

/-- A subgroup-graph obstruction to selectively changing a marker residue:
if every factor is -1 modulo both 3 and 5, an identity product modulo 3
is automatically an identity product modulo 5. -/
theorem marker_graph_obstruction {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h3 : ∀ i ∈ s, f i ≡ 2 [MOD 3])
    (h5 : ∀ i ∈ s, f i ≡ 4 [MOD 5])
    (hp : (∏ i ∈ s, f i) ≡ 1 [MOD 3]) :
    (∏ i ∈ s, f i) ≡ 1 [MOD 5] := by
  have p3 : (∏ i ∈ s, f i) ≡ 2 ^ s.card [MOD 3] := by
    simpa using Nat.ModEq.prod h3
  have p5 : (∏ i ∈ s, f i) ≡ 4 ^ s.card [MOD 5] := by
    simpa using Nat.ModEq.prod h5
  have hz3 : (2 : ZMod 3) ^ s.card = 1 := by
    have ht := (ZMod.natCast_eq_natCast_iff (2 ^ s.card) 1 3).mpr (p3.symm.trans hp)
    simpa using ht
  have hm : (2 : ZMod 3) = -1 := by decide
  rw [hm] at hz3
  have heven : Even s.card :=
    (neg_one_pow_eq_one_iff_even (show (-1 : ZMod 3) ≠ 1 by decide)).mp hz3
  have hz5 : (4 : ZMod 5) ^ s.card = 1 := by
    have hm' : (4 : ZMod 5) = -1 := by decide
    rw [hm']
    exact heven.neg_one_pow
  have hmod : 4 ^ s.card ≡ 1 [MOD 5] :=
    (ZMod.natCast_eq_natCast_iff (4 ^ s.card) 1 5).mp (by simpa using hz5)
  exact p5.trans hmod

/-- The subgroup-graph phenomenon occurs for these actual primes, none of
whose predecessors contains the marker 5. -/
theorem marker_graph_prime_examples :
    ∀ p ∈ ({29, 59, 89} : Finset ℕ),
      p.Prime ∧ p ≡ 2 [MOD 3] ∧ p ≡ 4 [MOD 5] ∧ ¬5 ∣ p - 1 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [Nat.ModEq]

/-! Distinct-multiplier examples and an exhaustive no-mixing obstruction. -/
/-- A squarefree-core divisor and a coprime cofactor are recovered from gcd. -/
theorem recover_multiplier {k d L : ℕ} (hcop : k.Coprime L) (hd : d ∣ L)
    (hdpos : 0 < d) : Nat.gcd (k*d) L = d ∧ (k*d) / Nat.gcd (k*d) L = k := by
  have h := Nat.gcd_mul_of_coprime_of_dvd hcop hd
  rw [h]
  exact ⟨rfl, by simpa [Nat.mul_comm] using Nat.mul_div_cancel_left k hdpos⟩

theorem multiplier_from_predecessor_unique {p ell k₁ k₂ d₁ d₂ L : ℕ}
    (hell : 0 < ell) (hd₁ : 0 < d₁)
    (hcop₁ : k₁.Coprime L) (hcop₂ : k₂.Coprime L)
    (hdiv₁ : d₁ ∣ L) (hdiv₂ : d₂ ∣ L)
    (h₁ : p - 1 = ell * (k₁*d₁)) (h₂ : p - 1 = ell * (k₂*d₂)) :
    k₁ = k₂ := by
  have heq : k₁*d₁ = k₂*d₂ := Nat.eq_of_mul_eq_mul_left hell (h₁.symm.trans h₂)
  have hg := congrArg (fun n : ℕ => Nat.gcd n L) heq
  rw [Nat.gcd_mul_of_coprime_of_dvd hcop₁ hdiv₁,
      Nat.gcd_mul_of_coprime_of_dvd hcop₂ hdiv₂] at hg
  subst d₂
  exact Nat.eq_of_mul_eq_mul_right hd₁ heq

/-- Exact multiplier-pool criterion, without assuming the blocks themselves
are Carmichael numbers. -/
theorem cross_reservoir_iff {a b M N D E : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b)
    (hLa : ArithmeticFunction.carmichael a = M * D)
    (hLb : ArithmeticFunction.carmichael b = N * E)
    (hMD : M.Coprime D) (hNE : N.Coprime E)
    (haM : a ≡ 1 [MOD M]) (hbN : b ≡ 1 [MOD N]) :
    IsCarmichael (a * b) ↔
      b ≡ 1 [MOD M] ∧ a ≡ 1 [MOD N] ∧
        a*b ≡ 1 [MOD Nat.lcm D E] := by
  constructor
  · intro hc
    have hA := factor_lambda_mod_left hc
    have hB := factor_lambda_mod_right hc
    rw [hLa] at hA
    rw [hLb] at hB
    have hAM : a*b ≡ 1 [MOD M] := hA.of_dvd (dvd_mul_right M D)
    have hBN : a*b ≡ 1 [MOD N] := hB.of_dvd (dvd_mul_right N E)
    have hD : a*b ≡ 1 [MOD D] := hA.of_dvd (dvd_mul_left D M)
    have hE : a*b ≡ 1 [MOD E] := hB.of_dvd (dvd_mul_left E N)
    refine ⟨?_, ?_, Nat.mod_lcm hD hE⟩
    · simpa using (haM.mul_right b).symm.trans hAM
    · simpa using (hbN.mul_left a).symm.trans hBN
  · rintro ⟨hBM, hAN, hDE⟩
    have hn : 1 < a*b := by nlinarith
    have hM : a*b ≡ 1 [MOD M] := by simpa using haM.mul hBM
    have hN : a*b ≡ 1 [MOD N] := by simpa using hAN.mul hbN
    have hD := hDE.of_dvd (Nat.dvd_lcm_left D E)
    have hE := hDE.of_dvd (Nat.dvd_lcm_right D E)
    have divM : M ∣ a*b-1 := (Nat.modEq_iff_dvd' hn.le).mp hM.symm
    have divN : N ∣ a*b-1 := (Nat.modEq_iff_dvd' hn.le).mp hN.symm
    have divD : D ∣ a*b-1 := (Nat.modEq_iff_dvd' hn.le).mp hD.symm
    have divE : E ∣ a*b-1 := (Nat.modEq_iff_dvd' hn.le).mp hE.symm
    apply (carmichael_iff_lambda _).mpr
    refine ⟨hn, Nat.not_prime_mul (by omega) (by omega), ?_⟩
    rw [ArithmeticFunction.carmichael_mul hcop, hLa, hLb]
    exact Nat.lcm_dvd (hMD.mul_dvd_of_dvd_of_dvd divM divD)
      (hNE.mul_dvd_of_dvd_of_dvd divN divE)

/-- A mixed Carmichael product must cancel a block marker, even when that
block is not itself Carmichael. -/
theorem mixed_product_requires_marker_identity {a b k : ℕ}
    (hc : IsCarmichael (a * b))
    (hk : k ∣ ArithmeticFunction.carmichael a) (ha : a ≡ 1 [MOD k]) :
    b ≡ 1 [MOD k] := by
  have hab : a * b ≡ 1 [MOD k] := (factor_lambda_mod_left hc).of_dvd hk
  simpa using (ha.mul_right b).symm.trans hab

/-- Any Carmichael extension of a Carmichael number is 1 modulo its lambda. -/
theorem extension_mod_lambda {a b : ℕ} (hb : 1 ≤ b)
    (ha : IsCarmichael a) (hab : IsCarmichael (a * b)) :
    ArithmeticFunction.carmichael a ∣ b - 1 := by
  have ha1 : 1 < a := (carmichael_iff_lambda a).mp ha |>.1
  have hab1 : 1 < a * b := (carmichael_iff_lambda (a * b)).mp hab |>.1
  have hLa : ArithmeticFunction.carmichael a ∣ a - 1 :=
    (carmichael_iff_lambda a).mp ha |>.2.2
  have hLab : ArithmeticFunction.carmichael a ∣ a * b - 1 :=
    (ArithmeticFunction.carmichael_dvd (dvd_mul_right a b)).trans
      ((carmichael_iff_lambda (a * b)).mp hab |>.2.2)
  have hmoda : a ≡ 1 [MOD ArithmeticFunction.carmichael a] :=
    ((Nat.modEq_iff_dvd' ha1.le).mpr hLa).symm
  have hmodab : a * b ≡ 1 [MOD ArithmeticFunction.carmichael a] :=
    ((Nat.modEq_iff_dvd' hab1.le).mpr hLab).symm
  have hmodb : b ≡ 1 [MOD ArithmeticFunction.carmichael a] := by
    simpa using (hmoda.mul_right b).symm.trans hmodab
  exact (Nat.modEq_iff_dvd' hb).mp hmodb.symm

/-- An unshared lambda marker forbids both a common cover and whole-product extension. -/
theorem exclusive_marker_obstructions {a b q : ℕ} (ha : IsCarmichael a)
    (hb : 1 ≤ b) (hq : q ∣ ArithmeticFunction.carmichael a)
    (hnb : ¬ q ∣ b - 1) :
    (¬ ∃ M : ℕ, ArithmeticFunction.carmichael a ∣ M ∧ M ∣ b - 1) ∧
    ¬ IsCarmichael (a * b) := by
  constructor
  · rintro ⟨M, hAM, hMb⟩
    exact hnb ((hq.trans hAM).trans hMb)
  · intro hab
    exact hnb (hq.trans (extension_mod_lambda hb ha hab))

def reservoirA : Finset ℕ := {3967, 27763, 14543, 85931, 360907}
def reservoirB : Finset ℕ := {439, 3067, 15331, 1607, 168631, 9491}

theorem reservoirA_prime_predecessors :
    ∀ p ∈ reservoirA, p.Prime ∧ 661 ∣ p - 1 := by
  intro p hp
  simp only [reservoirA, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem reservoirA_subset_mod : ∀ s ∈ reservoirA.powerset,
    s.prod id % 661 = 1 := by decide

theorem reservoirB_no_identity : ∀ s ∈ reservoirB.powerset,
    s.Nonempty → s.prod id % 661 ≠ 1 := by decide

theorem no_mixed_reservoir_carmichael
    {s t : Finset ℕ} (hs : s ⊆ reservoirA) (hsn : s.Nonempty)
    (ht : t ⊆ reservoirB) (htn : t.Nonempty) :
    ¬ IsCarmichael (s.prod id * t.prod id) := by
  intro hc
  obtain ⟨p, hp⟩ := hsn
  have hp' := reservoirA_prime_predecessors p (hs hp)
  have hpdiv : p ∣ s.prod id := by
    simpa using Finset.dvd_prod_of_mem id hp
  have hk : p - 1 ∣ s.prod id * t.prod id - 1 :=
    ((carmichael_iff_korselt _).mp hc).2.2.2 p hp'.1
      (dvd_mul_of_dvd_left hpdiv _)
  have hn := ((carmichael_iff_lambda _).mp hc).1
  have hmod : s.prod id * t.prod id ≡ 1 [MOD 661] :=
    ((Nat.modEq_iff_dvd' hn.le).mpr (hp'.2.trans hk)).symm
  have hA : s.prod id ≡ 1 [MOD 661] := by
    have hh := reservoirA_subset_mod s (Finset.mem_powerset.mpr hs)
    simpa [Nat.ModEq] using hh
  have hB : t.prod id ≡ 1 [MOD 661] := by
    simpa using (hA.mul_right (t.prod id)).symm.trans hmod
  have hB' : t.prod id % 661 = 1 := by
    simpa [Nat.ModEq] using hB
  exact reservoirB_no_identity t (Finset.mem_powerset.mpr ht) htn hB'

def multiplierParentA : ℕ := 3967 * 27763 * 14543 * 85931 * 360907
def multiplierParentB : ℕ := 439 * 3067 * 15331 * 1607 * 168631 * 9491

theorem multiplier_lambda_A : ArithmeticFunction.carmichael multiplierParentA = 19849830 := by
  dsimp [multiplierParentA]
  rw [ArithmeticFunction.carmichael_mul (by norm_num : (3967 * 27763 * 14543 * 85931 : ℕ).Coprime 360907),
    ArithmeticFunction.carmichael_mul (by norm_num : (3967 * 27763 * 14543 : ℕ).Coprime 85931),
    ArithmeticFunction.carmichael_mul (by norm_num : (3967 * 27763 : ℕ).Coprime 14543),
    ArithmeticFunction.carmichael_mul (by norm_num : (3967 : ℕ).Coprime 27763),
    lambda_prime (by norm_num : Nat.Prime 3967), lambda_prime (by norm_num : Nat.Prime 27763),
    lambda_prime (by norm_num : Nat.Prime 14543), lambda_prime (by norm_num : Nat.Prime 85931),
    lambda_prime (by norm_num : Nat.Prime 360907)]
  norm_num [Nat.lcm]

theorem multiplier_lambda_B : ArithmeticFunction.carmichael multiplierParentB = 2192190 := by
  dsimp [multiplierParentB]
  rw [ArithmeticFunction.carmichael_mul (by norm_num : (439 * 3067 * 15331 * 1607 * 168631 : ℕ).Coprime 9491),
    ArithmeticFunction.carmichael_mul (by norm_num : (439 * 3067 * 15331 * 1607 : ℕ).Coprime 168631),
    ArithmeticFunction.carmichael_mul (by norm_num : (439 * 3067 * 15331 : ℕ).Coprime 1607),
    ArithmeticFunction.carmichael_mul (by norm_num : (439 * 3067 : ℕ).Coprime 15331),
    ArithmeticFunction.carmichael_mul (by norm_num : (439 : ℕ).Coprime 3067),
    lambda_prime (by norm_num : Nat.Prime 439), lambda_prime (by norm_num : Nat.Prime 3067),
    lambda_prime (by norm_num : Nat.Prime 15331), lambda_prime (by norm_num : Nat.Prime 1607),
    lambda_prime (by norm_num : Nat.Prime 168631), lambda_prime (by norm_num : Nat.Prime 9491)]
  norm_num [Nat.lcm]

theorem multiplier_parent_A : IsCarmichael multiplierParentA := by
  apply (carmichael_iff_lambda _).mpr
  refine ⟨by norm_num [multiplierParentA], ?_, ?_⟩
  · dsimp [multiplierParentA]
    exact Nat.not_prime_mul (a := 3967 * 27763 * 14543 * 85931) (b := 360907) (by norm_num) (by norm_num)
  · rw [multiplier_lambda_A]
    norm_num [multiplierParentA]

theorem multiplier_parent_B : IsCarmichael multiplierParentB := by
  apply (carmichael_iff_lambda _).mpr
  refine ⟨by norm_num [multiplierParentB], ?_, ?_⟩
  · dsimp [multiplierParentB]
    exact Nat.not_prime_mul (a := 439 * 3067 * 15331 * 1607 * 168631) (b := 9491) (by norm_num) (by norm_num)
  · rw [multiplier_lambda_B]
    norm_num [multiplierParentB]

theorem multiplier_dyadic_coprime :
    multiplierParentA < multiplierParentB ∧ multiplierParentB < 2 * multiplierParentA ∧
    multiplierParentA.Coprime multiplierParentB := by
  norm_num [multiplierParentA, multiplierParentB]

theorem multiplier_both_cover_obstructions :
    ¬ ArithmeticFunction.carmichael multiplierParentA ∣ multiplierParentB - 1 ∧
    ¬ ArithmeticFunction.carmichael multiplierParentB ∣ multiplierParentA - 1 := by
  rw [multiplier_lambda_A, multiplier_lambda_B]
  norm_num [multiplierParentA, multiplierParentB]

theorem multiplier_marker_primes : Nat.Prime 661 ∧ Nat.Prime 73 := by norm_num

theorem multiplier_reservoir_predecessors :
    (∀ p ∈ reservoirA, 661 ∣ p - 1 ∧ (p - 1) / 661 ∣ 30030) ∧
    (∀ p ∈ reservoirB, 73 ∣ p - 1 ∧ (p - 1) / 73 ∣ 30030) := by
  decide

theorem multiplier_marker_residues :
    (multiplierParentA - 1) % 73 = 45 ∧ (multiplierParentB - 1) % 661 = 52 := by
  norm_num [multiplierParentA, multiplierParentB]

theorem multiplier_marker_quotients :
    ArithmeticFunction.carmichael multiplierParentA /
        Nat.gcd (ArithmeticFunction.carmichael multiplierParentA) 30030 = 661 ∧
    ArithmeticFunction.carmichael multiplierParentB /
        Nat.gcd (ArithmeticFunction.carmichael multiplierParentB) 30030 = 73 := by
  rw [multiplier_lambda_A, multiplier_lambda_B]
  norm_num [Nat.gcd]

theorem reservoir_products :
    reservoirA.prod id = multiplierParentA ∧ reservoirB.prod id = multiplierParentB := by
  decide

#print axioms marker_graph_obstruction
#print axioms marker_graph_prime_examples
#print axioms carmichael_iff_korselt
#print axioms multiblock_cover_mixing
#print axioms cross_fiber_iff
#print axioms cross_fiber_rectangle_iff
#print axioms lambda_A₁B₁
#print axioms lambda_A₁B₂
#print axioms lambda_A₂B₁
#print axioms lambda_A₂B₂
#print axioms four_distinct_fiber_carmichaels
#print axioms example_dyadic_geometry
#print axioms no_common_cover_modulus
#print axioms whole_parents_not_carmichael

#print axioms recover_multiplier
#print axioms multiplier_from_predecessor_unique
#print axioms cross_reservoir_iff
#print axioms mixed_product_requires_marker_identity
#print axioms extension_mod_lambda
#print axioms exclusive_marker_obstructions
#print axioms reservoirA_prime_predecessors
#print axioms reservoirA_subset_mod
#print axioms reservoirB_no_identity
#print axioms no_mixed_reservoir_carmichael
#print axioms multiplier_lambda_A
#print axioms multiplier_lambda_B
#print axioms multiplier_parent_A
#print axioms multiplier_parent_B
#print axioms multiplier_dyadic_coprime
#print axioms multiplier_both_cover_obstructions
#print axioms multiplier_marker_primes
#print axioms multiplier_reservoir_predecessors
#print axioms multiplier_marker_residues
#print axioms multiplier_marker_quotients
#print axioms reservoir_products

end CrossFiber1057
