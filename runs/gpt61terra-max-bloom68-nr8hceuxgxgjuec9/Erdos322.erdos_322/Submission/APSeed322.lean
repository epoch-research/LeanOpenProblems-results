import Submission.PolylogGrowth322
import Submission.PrimeAPQuant322
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Seeds from primes in the residue class 1 modulo 2k

This is an auxiliary result, not a proof of the Erdős 322 conjecture.
-/

open Finset
open scoped BigOperators

namespace APSeed322

/-- A primitive `2k`th root in `ZMod p`, whose kth power is `-1`. -/
theorem exists_root_order_two_mul (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime)
    (hmod : p ≡ 1 [MOD 2 * k]) (hpk : k < p) :
    ∃ ζ : ZMod p, orderOf ζ = 2 * k ∧ ζ ^ k = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hdiv : 2 * k ∣ p - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hmod.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  rw [hcard] at hg
  let u : (ZMod p)ˣ := g ^ ((p - 1) / (2 * k))
  have hu : orderOf u = 2 * k := by
    dsimp [u]
    have h := orderOf_pow_orderOf_div (x := g) (by rw [hg]; omega) (by simpa [hg] using hdiv)
    simpa only [hg] using h
  let ζ : ZMod p := u
  have hζ : orderOf ζ = 2 * k := by
    dsimp [ζ]
    rw [orderOf_units]
    exact hu
  have hζk : orderOf (ζ ^ k) = 2 := by
    rw [orderOf_pow_of_dvd (by omega : k ≠ 0) (by rw [hζ]; exact dvd_mul_left k 2), hζ]
    exact Nat.mul_div_cancel 2 (by omega)
  refine ⟨ζ, hζ, ?_⟩
  exact (CharP.orderOf_eq_two_iff p (by omega : p ≠ 2)).mp hζk

/-- Every prime above k in the class `1 mod 2k` has a nonsingular seed. -/
theorem prime_class_seed (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime)
    (hmod : p ≡ 1 [MOD 2 * k]) (hpk : k < p) :
    Nonempty (Polylog322.Seed p (k - 2)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hkr : k - 2 + 2 = k := by omega
  obtain ⟨ζ, _, hζk⟩ := exists_root_order_two_mul k p hk hp hmod hpk
  let tail : Fin (k - 2 + 1) → ℕ := Fin.cons ζ.val (fun _ ↦ 0)
  refine ⟨{ prime := hp, notdvd := ?_, tail := tail, tail_lt := ?_, seed_dvd := ?_ }⟩
  · rw [hkr]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hpk
  · intro i
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · simpa [tail] using ZMod.val_lt ζ
    · simpa [tail] using hp.pos
  · have hsum : (∑ i : Fin (k - 2 + 1), (tail i) ^ (k - 2 + 2)) = ζ.val ^ k := by
      rw [Fin.sum_univ_succ]
      simp [tail, hkr, show k ≠ 0 by omega]
    rw [hsum]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ZMod.natCast_zmod_val, hζk,
      add_neg_cancel]

/-- A chosen seed, for consumers that need a term rather than `Nonempty`. -/
noncomputable def primeClassSeed (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime)
    (hmod : p ≡ 1 [MOD 2 * k]) (hpk : k < p) : Polylog322.Seed p (k - 2) :=
  Classical.choice (prime_class_seed k p hk hp hmod hpk)

/-- For fixed k, the primes in the class 1 modulo 2k supply any number of
    distinct seeds, with a uniform polynomial bound of exponent 24. -/
theorem bounded_seed_prime_family (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℕ,
      ∃ (p : Fin s → ℕ) (_σ : ∀ i, Polylog322.Seed (p i) (k - 2)),
        Function.Injective p ∧
        (∀ i, (p i).Prime ∧ k < p i ∧ p i ≡ 1 [MOD 2 * k]) ∧
        ∀ i, p i ≤ C * (k + s + 1) ^ 24 := by
  classical
  let q : ℕ := 2 * k
  let : NeZero q := ⟨by dsimp [q]; omega⟩
  let a : ZMod q := 1
  have ha : IsUnit a := isUnit_one
  let P : ℕ → Prop := PrimeAPQuant322.primeClass a
  have hinf : (Set.ofPred P).Infinite := by
    exact Nat.infinite_setOfPred_prime_and_eq_mod ha
  obtain ⟨C, hC, hbound⟩ := PrimeAPQuant322.nth_prime_in_class_le_pow24 ha
  refine ⟨C, hC, ?_⟩
  intro s
  let p : Fin s → ℕ := fun i ↦ Nat.nth P (k + i.val)
  have hproperties (i : Fin s) : (p i).Prime ∧ k < p i ∧ p i ≡ 1 [MOD 2 * k] := by
    have hp : P (p i) := Nat.nth_mem_of_infinite hinf (k + i.val)
    have hp0 : (Nat.nth P 0).Prime := (Nat.nth_mem_of_infinite hinf 0).1
    have hineq := (Nat.nth_strictMono hinf).add_le_nat (k + i.val) 0
    simp only [Nat.add_zero] at hineq
    have hgt : k < p i := by
      dsimp [p]
      have htwo := hp0.two_le
      omega
    have hmod : p i ≡ 1 [MOD 2 * k] := by
      have hcast : (p i : ZMod (2 * k)) = (1 : ZMod (2 * k)) := by
        simpa [P, PrimeAPQuant322.primeClass, a, q] using hp.2
      exact (ZMod.natCast_eq_natCast_iff (p i) 1 (2 * k)).mp (by simpa using hcast)
    exact ⟨hp.1, hgt, hmod⟩
  let σ : ∀ i, Polylog322.Seed (p i) (k - 2) := fun i ↦
    primeClassSeed k (p i) hk (hproperties i).1 (hproperties i).2.2 (hproperties i).2.1
  refine ⟨p, σ, ?_, hproperties, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hij' := (Nat.nth_injective hinf) hij
    omega
  · intro i
    calc
      p i ≤ C * (k + i.val + 1) ^ 24 := hbound (k + i.val)
      _ ≤ C * (k + s + 1) ^ 24 := by gcongr; omega

/-- The same bound in a form requiring only the existence of each seed. -/
theorem seeded_primes_le_pow24 (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℕ,
      ∃ p : Fin s → ℕ, Function.Injective p ∧
        (∀ i, Nonempty (Polylog322.Seed (p i) (k - 2))) ∧
        ∀ i, p i ≤ C * (k + s + 1) ^ 24 := by
  obtain ⟨C, hC, hfamily⟩ := bounded_seed_prime_family k hk
  refine ⟨C, hC, ?_⟩
  intro s
  obtain ⟨p, σ, hinj, _, hbound⟩ := hfamily s
  exact ⟨p, hinj, (fun i ↦ ⟨σ i⟩), hbound⟩

-- Boundary and even-degree sanity checks.
example : Nonempty (Polylog322.Seed 5 0) := by
  simpa using prime_class_seed 2 5 (by norm_num) (by norm_num)
    (by norm_num [Nat.ModEq]) (by norm_num)

example : Nonempty (Polylog322.Seed 17 2) := by
  simpa using prime_class_seed 4 17 (by norm_num) (by norm_num)
    (by norm_num [Nat.ModEq]) (by norm_num)


end APSeed322
