import Mathlib
import Submission.Erdos975SubpowerTruncation975

/-!
# Exact power-base decompositions for divisor counts

This module proves finite identities only. It does not prove the polynomial
mean-value theorem or any analytic tail estimate, and it imports no theorem
from `Submission.Spec`.

For positive `k`, `powIndicator k` is the characteristic function of perfect
`k`th powers, `freeIndicator k` is the characteristic function of `k`-free
positive integers, and `freeDivisorCount k` counts their divisors. We prove
`ζ = powIndicator k * freeIndicator k`, and hence

`σ 0 m = ∑ b ∈ (Nat.floorRoot k m).divisors,
                    freeDivisorCount k (m / b ^ k)`.

Here `Nat.floorRoot` is Mathlib's maximal *divisibility* power base. The sum
requires no coprimality between the base and its cofactor. For `k = 2`, the
summand is `2 ^ ω(m / b ^ 2)`. We also prove the global rational `k`-full
correction identity and the exact nonnegative finite head/tail decomposition.
These are the algebraic ingredients of the ordinary-analytic partial results
in `/workspace/975-analysis/subpower-kernel-local-truncation-975.md`.
-/

open Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta ArithmeticFunction.omega
open ArithmeticFunction

namespace Erdos975ExactCorrection975

noncomputable def localProduct {R : Type*} [CommMonoidWithZero R] (u : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod u, by simp⟩

@[simp] theorem localProduct_apply {R : Type*} [CommMonoidWithZero R]
    (u : ℕ → ℕ → R) (n : ℕ) :
    localProduct u n = if n = 0 then 0 else n.factorization.prod u := rfl

theorem localProduct_multiplicative {R : Type*} [CommMonoidWithZero R] (u : ℕ → ℕ → R) :
    (localProduct u).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [localProduct]
  · intro a b ha hb hab
    simp only [localProduct_apply, mul_ne_zero ha hb, ha, hb, ↓reduceIte]
    rw [Nat.factorization_mul_of_coprime hab, Finsupp.prod_add_index_of_disjoint]
    exact hab.disjoint_primeFactors

theorem localProduct_prime_pow {R : Type*} [CommMonoidWithZero R]
    (u : ℕ → ℕ → R) (p e : ℕ) (hp : p.Prime) (h0 : u p 0 = 1) :
    localProduct u (p ^ e) = u p e := by
  simp [localProduct_apply, hp.ne_zero, Nat.Prime.factorization_pow hp, h0]

noncomputable def capped (k : ℕ) : ArithmeticFunction ℚ :=
  localProduct (fun _ e => ((min (e + 1) k : ℕ) : ℚ))

noncomputable def correction (k : ℕ) : ArithmeticFunction ℚ :=
  localProduct (fun _ e => Erdos975SubpowerTruncation975.localCorrection k e)

theorem capped_prime_pow (k p e : ℕ) (hk : 0 < k) (hp : p.Prime) :
    capped k (p ^ e) = ((min (e + 1) k : ℕ) : ℚ) := by
  apply localProduct_prime_pow _ _ _ hp
  simp [min_eq_left (show 1 ≤ k by omega)]

theorem correction_prime_pow (k p e : ℕ) (hp : p.Prime) :
    correction k (p ^ e) = Erdos975SubpowerTruncation975.localCorrection k e := by
  apply localProduct_prime_pow _ _ _ hp
  simp [Erdos975SubpowerTruncation975.localCorrection]

set_option maxHeartbeats 2000000 in
theorem global_correction (k : ℕ) (hk : 0 < k) :
    (σ 0 : ArithmeticFunction ℚ) = (capped k).pmul (ζ * correction k) := by
  have hg : (capped k).IsMultiplicative := localProduct_multiplicative _
  have hh : (correction k).IsMultiplicative := localProduct_multiplicative _
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hs : (((σ 0 : ArithmeticFunction ℕ)) : ArithmeticFunction ℚ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_sigma.natCast
  have hr : ((capped k).pmul (ζ * correction k)).IsMultiplicative := hg.pmul (hz.mul hh)
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hs _ hr).mpr
  intro p e hp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow hp, capped_prime_pow k p e hk hp]
  simp_rw [correction_prime_pow k p _ hp]
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  exact Erdos975SubpowerTruncation975.prime_power_correction k e hk

noncomputable def powIndicator (k : ℕ) : ArithmeticFunction ℕ :=
  localProduct (fun _ e => if k ∣ e then 1 else 0)

noncomputable def freeIndicator (k : ℕ) : ArithmeticFunction ℕ :=
  localProduct (fun _ e => if e < k then 1 else 0)

theorem powIndicator_prime_pow (k p e : ℕ) (hp : p.Prime) :
    powIndicator k (p ^ e) = if k ∣ e then 1 else 0 := by
  apply localProduct_prime_pow _ _ _ hp
  simp

theorem freeIndicator_prime_pow (k p e : ℕ) (hk : 0 < k) (hp : p.Prime) :
    freeIndicator k (p ^ e) = if e < k then 1 else 0 := by
  apply localProduct_prime_pow _ _ _ hp
  simp [hk]

theorem exponent_unique (k e j : ℕ) (_hk : 0 < k) (hje : j ≤ e)
    (hdiv : k ∣ j) (hrem : e - j < k) : j = k * (e / k) := by
  have heq : j + (e - j) = e := by omega
  have hjmod : j % k = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hrmod : (e - j) % k = e - j := Nat.mod_eq_of_lt hrem
  have hemod : e % k = e - j := by
    calc
      e % k = (j + (e - j)) % k := by rw [heq]
      _ = (j % k + (e - j) % k) % k := Nat.add_mod _ _ _
      _ = e - j := by rw [hjmod, hrmod]; simp [Nat.mod_eq_of_lt hrem]
  have hdecomp : e % k + k * (e / k) = e := Nat.mod_add_div e k
  omega

theorem exponent_sum (k e : ℕ) (hk : 0 < k) :
    (∑ j ∈ range (e + 1), (if k ∣ j then 1 else 0) *
      (if e - j < k then 1 else 0)) = 1 := by
  let j := k * (e / k)
  have hj : j ≤ e := by
    dsimp [j]
    exact Nat.mul_div_le e k
  have hjdiv : k ∣ j := by
    dsimp [j]
    exact dvd_mul_right k (e / k)
  have hjrem : e - j < k := by
    have hdecomp : e % k + k * (e / k) = e := Nat.mod_add_div e k
    have hmod : e % k < k := Nat.mod_lt e hk
    dsimp [j]
    omega
  rw [Finset.sum_eq_single j]
  · simp [hjdiv, hjrem]
  · intro b hb hbj
    have hbe : b ≤ e := by simpa using hb
    by_cases hbd : k ∣ b
    · by_cases hbr : e - b < k
      · exact False.elim (hbj (exponent_unique k e b hk hbe hbd hbr))
      · simp [hbr]
    · simp [hbd]
  · intro hnot
    have hjmem : j ∈ range (e + 1) := by simp [hj]
    exact False.elim (hnot hjmem)

theorem zeta_decompose (k : ℕ) (hk : 0 < k) :
    ζ = powIndicator k * freeIndicator k := by
  have hp : (powIndicator k).IsMultiplicative := localProduct_multiplicative _
  have hf : (freeIndicator k).IsMultiplicative := localProduct_multiplicative _
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    ArithmeticFunction.isMultiplicative_zeta _ (hp.mul hf)).mpr
  intro p e hprime
  rw [ArithmeticFunction.zeta_apply_ne (pow_ne_zero e hprime.ne_zero),
    ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => powIndicator k a * freeIndicator k b),
    Nat.sum_divisors_prime_pow hprime]
  symm
  calc
    _ = ∑ j ∈ range (e + 1), (if k ∣ j then 1 else 0) *
          (if e - j < k then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hje : j ≤ e := by simpa using hj
      rw [Nat.pow_div hje hprime.pos, powIndicator_prime_pow k p j hprime,
        freeIndicator_prime_pow k p (e - j) hk hprime]
    _ = 1 := exponent_sum k e hk

noncomputable def freeDivisorCount (k : ℕ) : ArithmeticFunction ℕ :=
  ζ * freeIndicator k

theorem divisor_power_convolution (k : ℕ) (hk : 0 < k) :
    σ 0 = powIndicator k * freeDivisorCount k := by
  have hsig : σ 0 = ζ * ζ := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
  calc
    σ 0 = ζ * ζ := hsig
    _ = (powIndicator k * freeIndicator k) * ζ := by rw [← zeta_decompose k hk]
    _ = powIndicator k * freeDivisorCount k := by
      dsimp [freeDivisorCount]
      ac_rfl

theorem powIndicator_eq_one_iff (k n : ℕ) (hk : 0 < k) (hn : n ≠ 0) :
    powIndicator k n = 1 ↔ ∃ b : ℕ, b ^ k = n := by
  have hlocal : powIndicator k n = 1 ↔
      ∀ p ∈ n.primeFactors, k ∣ n.factorization p := by
    simp [powIndicator, localProduct_apply, hn, Nat.prod_factorization_eq_prod_primeFactors,
      Finset.prod_eq_one_iff]
  rw [hlocal]
  constructor
  · intro hall
    let b := Nat.floorRoot k n
    have hb : b ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by omega, hn⟩
    refine ⟨b, ?_⟩
    apply Nat.factorization_inj (pow_ne_zero _ hb) hn
    ext p
    dsimp [b]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.factorization_floorRoot, Finsupp.floorDiv_apply]
    by_cases hp : p ∈ n.primeFactors
    · exact Nat.mul_div_cancel' (hall p hp)
    · have hp0 : n.factorization p = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp
      simp [hp0]
  · rintro ⟨b, rfl⟩ p hp
    simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _

theorem powIndicator_apply (k n : ℕ) (hk : 0 < k) (hn : n ≠ 0) :
    powIndicator k n = if ∃ b : ℕ, b ^ k = n then 1 else 0 := by
  classical
  have hbound : powIndicator k n ≤ 1 := by
    rw [powIndicator, localProduct_apply, if_neg hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    apply Finset.prod_le_one
    · intro p hp; exact Nat.zero_le _
    · intro p hp; split_ifs <;> omega
  by_cases h : ∃ b : ℕ, b ^ k = n
  · simp [h, (powIndicator_eq_one_iff k n hk hn).mpr h]
  · have hh : powIndicator k n ≠ 1 := by
      intro he; exact h ((powIndicator_eq_one_iff k n hk hn).mp he)
    simp only [h, if_false]
    omega

theorem freeDivisorCount_prime_pow (k p e : ℕ) (hk : 0 < k) (hp : p.Prime) :
    freeDivisorCount k (p ^ e) = min (e + 1) k := by
  rw [freeDivisorCount, ArithmeticFunction.zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [freeIndicator_prime_pow k p _ hk hp]
  have hfilter : (range (e + 1)).filter (fun j => j < k) = range (min (e + 1) k) := by
    ext j
    simp
  calc
    _ = ∑ j ∈ (range (e + 1)).filter (fun j => j < k), (1 : ℕ) := by
      rw [Finset.sum_filter]
    _ = _ := by rw [hfilter]; simp

/-- The Dirichlet convolution is literally the sum over all power bases, even
    when the base and the complementary factor are not coprime. -/
theorem divisor_power_base_sum (k m : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    (σ 0) m = ∑ b ∈ (Nat.floorRoot k m).divisors,
      freeDivisorCount k (m / b ^ k) := by
  classical
  rw [divisor_power_convolution k hk, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal
      (fun a b => powIndicator k a * freeDivisorCount k b)]
  have hfilter :
      (∑ a ∈ m.divisors, powIndicator k a * freeDivisorCount k (m / a)) =
      ∑ a ∈ m.divisors.filter (fun a => ∃ b : ℕ, b ^ k = a),
        freeDivisorCount k (m / a) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    have ha0 : a ≠ 0 := by
      have hadiv := (Nat.mem_divisors.mp ha).1
      intro hzero
      subst a
      simp at hadiv
      exact hm hadiv
    rw [powIndicator_apply k a hk ha0]
    split_ifs <;> simp
  rw [hfilter]
  symm
  apply Finset.sum_bij (fun b _ => b ^ k)
  · intro b hb
    rw [Finset.mem_filter, Nat.mem_divisors]
    have hbdiv := (Nat.mem_divisors.mp hb).1
    exact ⟨⟨Nat.pow_dvd_iff_dvd_floorRoot.mpr hbdiv, hm⟩, ⟨b, rfl⟩⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    exact Nat.pow_left_injective (by omega : k ≠ 0) heq
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha, ⟨b, hb⟩⟩
    refine ⟨b, ?_, hb⟩
    apply Nat.mem_divisors.mpr
    constructor
    · apply Nat.pow_dvd_iff_dvd_floorRoot.mp
      rw [hb]
      exact (Nat.mem_divisors.mp ha).1
    · exact Nat.floorRoot_ne_zero.mpr ⟨by omega, hm⟩
  · intro b hb
    rfl

/-- The rational local-product weight is the cast of the actual free-divisor count. -/
theorem capped_eq_freeDivisorCount (k : ℕ) (hk : 0 < k) :
    capped k = (freeDivisorCount k : ArithmeticFunction ℚ) := by
  have hc : (capped k).IsMultiplicative := localProduct_multiplicative _
  have hf : ((freeDivisorCount k : ArithmeticFunction ℕ) :
      ArithmeticFunction ℚ).IsMultiplicative :=
    (ArithmeticFunction.isMultiplicative_zeta.mul
      (localProduct_multiplicative _)).natCast
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hc _ hf).mpr
  intro p e hp
  rw [capped_prime_pow k p e hk hp, ArithmeticFunction.natCoe_apply,
    freeDivisorCount_prime_pow k p e hk hp]

/-- Global rational `k`-full correction written as an ordinary divisor sum. -/
theorem global_correction_apply (k m : ℕ) (hk : 0 < k) :
    ((σ 0 : ArithmeticFunction ℚ) m) =
      capped k m * ∑ t ∈ m.divisors, correction k t := by
  have h := congrArg (fun a : ArithmeticFunction ℚ => a m) (global_correction k hk)
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.coe_zeta_mul_apply] at h
  exact h

#print axioms capped_eq_freeDivisorCount
#print axioms global_correction_apply

/-- A positive integer is `k`-free if every prime exponent is below `k`. -/
def KFree (k n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p ∈ n.primeFactors, n.factorization p < k

noncomputable instance (k n : ℕ) : Decidable (KFree k n) := Classical.propDecidable _

theorem freeIndicator_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    freeIndicator k n = 1 ↔ KFree k n := by
  simp [freeIndicator, localProduct_apply, hn, KFree,
    Nat.prod_factorization_eq_prod_primeFactors, Finset.prod_eq_one_iff]

theorem freeIndicator_apply (k n : ℕ) (hn : n ≠ 0) :
    freeIndicator k n = if KFree k n then 1 else 0 := by
  classical
  have hbound : freeIndicator k n ≤ 1 := by
    rw [freeIndicator, localProduct_apply, if_neg hn,
      Nat.prod_factorization_eq_prod_primeFactors]
    apply Finset.prod_le_one
    · intro p hp; exact Nat.zero_le _
    · intro p hp; split_ifs <;> omega
  by_cases h : KFree k n
  · simp [h, (freeIndicator_eq_one_iff k n hn).mpr h]
  · have hh : freeIndicator k n ≠ 1 := by
      intro he; exact h ((freeIndicator_eq_one_iff k n hn).mp he)
    simp only [h, if_false]
    omega

/-- `freeDivisorCount` literally counts the `k`-free divisors. -/
theorem freeDivisorCount_card (k m : ℕ) :
    freeDivisorCount k m = (m.divisors.filter (KFree k)).card := by
  classical
  rw [freeDivisorCount, ArithmeticFunction.zeta_mul_apply, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a ha
  have ha0 : a ≠ 0 := by
    have h := Nat.mem_divisors.mp ha
    intro hz
    subst a
    simp at h
  exact freeIndicator_apply k a ha0

/-- Every squarefree divisor is `k`-free for `k ≥ 2`. This is a finite
    lower bound; it does not assert an average or its convergence. -/
theorem squarefree_divisor_count_le (k m : ℕ) (hk : 2 ≤ k) :
    (m.divisors.filter Squarefree).card ≤ freeDivisorCount k m := by
  classical
  rw [freeDivisorCount_card]
  apply Finset.card_le_card
  intro a ha
  have ha' := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨ha'.1, ?_⟩
  have ha0 : a ≠ 0 := by
    have hadiv := (Nat.mem_divisors.mp ha'.1).1
    have hm := (Nat.mem_divisors.mp ha'.1).2
    intro hzero
    subst a
    simp at hadiv
    exact hm hadiv
  refine ⟨ha0, ?_⟩
  intro p hp
  have hle := (Nat.squarefree_iff_factorization_le_one ha0).mp ha'.2 p
  omega

#print axioms squarefree_divisor_count_le

/-- For positive integers, `2`-free means squarefree. -/
theorem twoFree_iff_squarefree (n : ℕ) (hn : n ≠ 0) :
    KFree 2 n ↔ Squarefree n := by
  rw [Nat.squarefree_iff_factorization_le_one hn]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · have hlt := h.2 p hp
      omega
    · have hp0 : n.factorization p = 0 := by
        simpa only [← Nat.support_factorization,
          Finsupp.mem_support_iff, not_not] using hp
      simp [hp0]
  · intro h
    refine ⟨hn, ?_⟩
    intro p hp
    have hle := h p
    omega

/-- Truncate by the power base, rather than by a squarefull modulus. -/
noncomputable def truncatedPowerSum (k m T : ℕ) : ℕ :=
  ∑ b ∈ (Nat.floorRoot k m).divisors.filter (fun b => b ≤ T),
    freeDivisorCount k (m / b ^ k)

noncomputable def truncatedPowerTail (k m T : ℕ) : ℕ :=
  ∑ b ∈ (Nat.floorRoot k m).divisors.filter (fun b => T < b),
    freeDivisorCount k (m / b ^ k)

/-- Exact nonnegative finite head/tail decomposition. -/
theorem truncatedPowerSum_add_tail (k m T : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    truncatedPowerSum k m T + truncatedPowerTail k m T = (σ 0) m := by
  classical
  let D := (Nat.floorRoot k m).divisors
  have hsub : D.filter (fun b => b ≤ T) ⊆ D := Finset.filter_subset _ _
  have hsplit : D \ D.filter (fun b => b ≤ T) = D.filter (fun b => T < b) := by
    ext b
    simp [Finset.mem_sdiff, Finset.mem_filter, not_le]; tauto
  have hsum := Finset.sum_sdiff (f := fun b => freeDivisorCount k (m / b ^ k)) hsub
  rw [hsplit] at hsum
  change truncatedPowerTail k m T + truncatedPowerSum k m T =
    ∑ b ∈ (Nat.floorRoot k m).divisors, freeDivisorCount k (m / b ^ k) at hsum
  rw [← divisor_power_base_sum k m hk hm] at hsum
  simpa [Nat.add_comm] using hsum

theorem truncatedPowerSum_le_divisorCount (k m T : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    truncatedPowerSum k m T ≤ (σ 0) m := by
  rw [← truncatedPowerSum_add_tail k m T hk hm]
  exact Nat.le_add_right _ _

theorem truncatedPowerSum_mono (k m T U : ℕ) (hTU : T ≤ U) :
    truncatedPowerSum k m T ≤ truncatedPowerSum k m U := by
  apply Finset.sum_le_sum_of_subset
  intro b hb
  have hb' := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hb'.1, le_trans hb'.2 hTU⟩


/-- The omitted power-base terms are bounded by the full divisor count. -/
theorem truncatedPowerTail_le_divisorCount (k m T : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    truncatedPowerTail k m T ≤ (σ 0) m := by
  rw [← truncatedPowerSum_add_tail k m T hk hm]
  exact Nat.le_add_left _ _

/-- A power base larger than a given cutoff divides the input. -/
def HasLargePowerBase (k m T : ℕ) : Prop :=
  ∃ b : ℕ, T < b ∧ b ^ k ∣ m

noncomputable instance (k m T : ℕ) : Decidable (HasLargePowerBase k m T) :=
  Classical.propDecidable _

/-- The nonnegative tail is supported on the event of a large power base.
    This is a finite statement; it does not estimate the event's frequency. -/
theorem truncatedPowerTail_le_event (k m T : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    truncatedPowerTail k m T ≤
      if HasLargePowerBase k m T then (σ 0) m else 0 := by
  classical
  by_cases h : HasLargePowerBase k m T
  · simpa [h] using truncatedPowerTail_le_divisorCount k m T hk hm
  · have hz : truncatedPowerTail k m T = 0 := by
      unfold truncatedPowerTail
      apply Finset.sum_eq_zero
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      have hdiv : b ^ k ∣ m :=
        Nat.pow_dvd_iff_dvd_floorRoot.mpr ((Nat.mem_divisors.mp hb'.1).1)
      exact False.elim (h ⟨b, hb'.2, hdiv⟩)
    simp [h, hz]

#print axioms truncatedPowerTail_le_divisorCount
#print axioms truncatedPowerTail_le_event

#print axioms truncatedPowerSum_add_tail
#print axioms truncatedPowerSum_le_divisorCount
#print axioms truncatedPowerSum_mono

#print axioms freeIndicator_eq_one_iff
#print axioms freeIndicator_apply
#print axioms freeDivisorCount_card
#print axioms twoFree_iff_squarefree

/-- The free-divisor count has the expected local Euler factors. -/
theorem freeDivisorCount_product (k m : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    freeDivisorCount k m =
      ∏ p ∈ m.primeFactors, min (m.factorization p + 1) k := by
  have hf : (freeDivisorCount k).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.mul (localProduct_multiplicative _)
  rw [hf.multiplicative_factorization (freeDivisorCount k) hm,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  exact freeDivisorCount_prime_pow k p (m.factorization p) hk
    (Nat.prime_of_mem_primeFactors hp)

/-- The number of `k`-free divisors never exceeds the full divisor count. -/
theorem freeDivisorCount_le_divisorCount (k m : ℕ) :
    freeDivisorCount k m ≤ (σ 0) m := by
  rw [freeDivisorCount_card, ArithmeticFunction.sigma_zero_apply]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- For positive `k`, `k`-freeness is exactly absence of a prime `k`th power. -/
theorem kFree_iff_no_prime_power (k m : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    KFree k m ↔ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m := by
  constructor
  · intro hfree p hp hdvd
    have hle := (hp.pow_dvd_iff_le_factorization hm).mp hdvd
    have hmem : p ∈ m.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    have hlt := hfree.2 p hmem
    omega
  · intro hnone
    refine ⟨hm, ?_⟩
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_contra hnot
    have hle : k ≤ m.factorization p := by omega
    exact hnone p hprime ((hprime.pow_dvd_iff_le_factorization hm).mpr hle)

/-- If the value is `k`-free, the capped and full divisor counts agree. -/
theorem freeDivisorCount_eq_divisorCount_of_kFree
    (k m : ℕ) (hk : 0 < k) (hfree : KFree k m) :
    freeDivisorCount k m = (σ 0) m := by
  have hm : m ≠ 0 := hfree.1
  rw [freeDivisorCount_product k m hk hm, ArithmeticFunction.sigma_zero_apply,
    Nat.card_divisors hm]
  apply Finset.prod_congr rfl
  intro p hp
  have hlt := hfree.2 p hp
  exact min_eq_left (by omega)

/-- A strict deficit forces an actual prime `k`th-power divisor. -/
theorem prime_power_of_divisorCount_ne_freeCount
    (k m : ℕ) (hk : 0 < k) (hm : m ≠ 0)
    (hne : freeDivisorCount k m ≠ (σ 0) m) :
    ∃ p : ℕ, p.Prime ∧ p ^ k ∣ m := by
  classical
  by_contra hnone
  have hfree : KFree k m := (kFree_iff_no_prime_power k m hk hm).mpr (by
    intro p hp hdvd
    exact hnone ⟨p, hp, hdvd⟩)
  exact hne (freeDivisorCount_eq_divisorCount_of_kFree k m hk hfree)

#print axioms freeDivisorCount_le_divisorCount
#print axioms kFree_iff_no_prime_power
#print axioms freeDivisorCount_eq_divisorCount_of_kFree
#print axioms prime_power_of_divisorCount_ne_freeCount

/-- Capping at a larger exponent can only increase the free-divisor count. -/
theorem freeDivisorCount_mono_cutoff (m k l : ℕ) (hkl : k ≤ l) :
    freeDivisorCount k m ≤ freeDivisorCount l m := by
  rw [freeDivisorCount_card, freeDivisorCount_card]
  apply Finset.card_le_card
  intro a ha
  have h := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨h.1, h.2.1, ?_⟩
  intro p hp
  exact lt_of_lt_of_le (h.2.2 p hp) hkl

/-- The event underlying the high-prime-power deficit estimate. -/
def HasHighPrimePower (k m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ^ k ∣ m

noncomputable instance (k m : ℕ) : Decidable (HasHighPrimePower k m) :=
  Classical.propDecidable _

/-- The finite deficit is supported on the high-prime-power event. -/
theorem freeDivisorCount_deficit_le_event
    (k m : ℕ) (hk : 0 < k) (hm : m ≠ 0) :
    (σ 0) m - freeDivisorCount k m ≤
      if HasHighPrimePower k m then (σ 0) m else 0 := by
  classical
  by_cases h : HasHighPrimePower k m
  · simp [h]
  · have heq : freeDivisorCount k m = (σ 0) m := by
      by_contra hne
      exact h (prime_power_of_divisorCount_ne_freeCount k m hk hm hne)
    simp [h, heq]

#print axioms freeDivisorCount_mono_cutoff
#print axioms freeDivisorCount_deficit_le_event

/-- Cubic specialization: the squarefree divisor count is `2^ω`. -/
theorem freeDivisorCount_two (m : ℕ) (hm : m ≠ 0) :
    freeDivisorCount 2 m = 2 ^ (ω m) := by
  rw [freeDivisorCount_product 2 m (by omega) hm]
  have hω : ω m = m.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset,
      Nat.toFinset_factors]
  rw [hω, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  have he : m.factorization p ≠ 0 := by
    have hh := hp
    rw [← Nat.support_factorization] at hh
    exact Finsupp.mem_support_iff.mp hh
  omega

/-- The literal cubic identity, with no coprimality between `b` and the cofactor. -/
theorem divisor_square_base_sum (m : ℕ) (hm : m ≠ 0) :
    (σ 0) m = ∑ b ∈ (Nat.floorRoot 2 m).divisors,
      2 ^ (ω (m / b ^ 2)) := by
  rw [divisor_power_base_sum 2 m (by omega) hm]
  apply Finset.sum_congr rfl
  intro b hb
  apply freeDivisorCount_two
  have hbdiv := (Nat.mem_divisors.mp hb).1
  have hpow : b ^ 2 ∣ m := Nat.pow_dvd_iff_dvd_floorRoot.mpr hbdiv
  intro hz
  have hmul := Nat.div_mul_cancel hpow
  rw [hz] at hmul
  simp at hmul
  exact hm hmul.symm

#print axioms freeDivisorCount_product
#print axioms freeDivisorCount_two
#print axioms divisor_square_base_sum
#print axioms freeDivisorCount_prime_pow
#print axioms divisor_power_base_sum
#print axioms powIndicator_apply
#print axioms powIndicator_eq_one_iff
#print axioms divisor_power_convolution
#print axioms zeta_decompose
#print axioms localProduct_multiplicative
#print axioms localProduct_prime_pow
#print axioms global_correction

end Erdos975ExactCorrection975
