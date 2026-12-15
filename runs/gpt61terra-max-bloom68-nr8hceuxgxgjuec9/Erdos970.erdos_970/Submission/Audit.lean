import Submission.Spec
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Int.ModEq

/-!
# An axiom-audited check of the Erdős 970 specification

The factorial bound below is elementary and far weaker than the quadratic
bound in the conjecture.  Its purpose is to show that the infimum is not taken
over the empty set.  It deliberately does not use either `sorry`-backed
statement from `Submission.Spec`.
-/

namespace Erdos970Audit

open Erdos970

/-- Every interval of length `(k + 1)!` works, uniformly in the modulus. -/
theorem factorial_is_bound (k : ℕ) : IsJacobsthalBound k (k + 1).factorial := by
  classical
  intro n hn hncard a
  let D := k.factorial
  have hDpos : 0 < (D : ℤ) := by
    exact_mod_cast (Nat.factorial_pos k)
  let b : ℕ := ((1 - a) % (D : ℤ)).toNat
  have hbcast : (b : ℤ) = (1 - a) % (D : ℤ) := by
    dsimp [b]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hDpos))
  have hblt : b < D := by
    have hh : (b : ℤ) < (D : ℤ) := by
      rw [hbcast]
      exact Int.emod_lt_of_pos _ hDpos
    exact_mod_cast hh
  let offset (t : Fin (k + 1)) : ℕ := b + (t : ℕ) * D
  let x (t : Fin (k + 1)) : ℤ := a + (offset t : ℤ)
  have offset_lt (t : Fin (k + 1)) : offset t < (k + 1).factorial := by
    calc
      offset t = b + (t : ℕ) * D := rfl
      _ ≤ b + k * D := Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_of_lt_succ t.isLt)) b
      _ < D + k * D := Nat.add_lt_add_right hblt _
      _ = (k + 1).factorial := by simp only [D, Nat.factorial_succ]; ring
  have hbase : a + (b : ℤ) ≡ 1 [ZMOD (D : ℤ)] := by
    have hh := (Int.mod_modEq (1 - a) (D : ℤ)).add_left a
    simpa [hbcast] using hh
  have hxmod (t : Fin (k + 1)) : x t ≡ 1 [ZMOD (D : ℤ)] := by
    have hmul : ((t : ℕ) : ℤ) * (D : ℤ) ≡ 0 [ZMOD (D : ℤ)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      exact ⟨(t : ℕ), by ring⟩
    have hh := hbase.add hmul
    simpa [x, offset, Int.natCast_add, Int.natCast_mul, add_assoc] using hh
  by_contra hno
  have hncp (t : Fin (k + 1)) : ¬ (x t).natAbs.Coprime n := by
    intro hc
    apply hno
    exact ⟨offset t, offset_lt t, hc⟩
  have each_prime (t : Fin (k + 1)) : ∃ p ∈ n.primeFactors, p ∣ (x t).natAbs := by
    obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hncp t)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, ne_of_gt hn⟩, hpx⟩
  choose p hp_mem hp_div using each_prime
  have hp_prime (t : Fin (k + 1)) : (p t).Prime := Nat.prime_of_mem_primeFactors (hp_mem t)
  have hp_gt (t : Fin (k + 1)) : k < p t := by
    by_contra h
    have hp_le : p t ≤ k := Nat.le_of_not_gt h
    have hpD : (p t : ℤ) ∣ (D : ℤ) := by
      exact_mod_cast ((hp_prime t).dvd_factorial.mpr hp_le)
    have hx1 : x t ≡ 1 [ZMOD (p t : ℤ)] := (hxmod t).of_dvd hpD
    have hx0 : x t ≡ 0 [ZMOD (p t : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr (hp_div t))
    have hp_one_int : (p t : ℤ) ∣ (1 : ℤ) := by
      have hh := (hx0.symm.trans hx1).dvd
      simpa using hh
    have hp_one : p t ∣ 1 := by exact_mod_cast hp_one_int
    exact (hp_prime t).not_dvd_one hp_one
  have pinj : Function.Injective p := by
    intro t u htu
    have ht0 : x t ≡ 0 [ZMOD (p t : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr (hp_div t))
    have hu0 : x u ≡ 0 [ZMOD (p t : ℤ)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      apply Int.natCast_dvd.mpr
      simpa [htu] using hp_div u
    have hxx : x t ≡ x u [ZMOD (p t : ℤ)] := ht0.trans hu0.symm
    have hmulI : ((t : ℕ) : ℤ) * (D : ℤ) ≡ ((u : ℕ) : ℤ) * (D : ℤ)
        [ZMOD (p t : ℤ)] := by
      apply Int.ModEq.add_left_cancel' (a + (b : ℤ))
      simpa [x, offset, Int.natCast_add, Int.natCast_mul, add_assoc] using hxx
    have hmulN : (t : ℕ) * D ≡ (u : ℕ) * D [MOD p t] := by
      apply Int.natCast_modEq_iff.mp
      simpa only [Int.natCast_mul] using hmulI
    have htuN : (t : ℕ) ≡ (u : ℕ) [MOD p t] :=
      Nat.ModEq.cancel_right_of_coprime ((hp_prime t).coprime_factorial_of_lt (hp_gt t)) hmulN
    apply Fin.ext
    exact htuN.eq_of_lt_of_lt
      (lt_of_le_of_lt (Nat.le_of_lt_succ t.isLt) (hp_gt t))
      (lt_of_le_of_lt (Nat.le_of_lt_succ u.isLt) (hp_gt t))
  have hcard := Fintype.card_le_of_injective
    (fun t : Fin (k + 1) => (⟨p t, hp_mem t⟩ : ↥n.primeFactors))
    (by
      intro t u h
      apply pinj
      exact congrArg Subtype.val h)
  have hcard' : k + 1 ≤ n.primeFactors.card := by
    simpa using hcard
  omega

/-- In particular, the set defining the infimum is never empty. -/
theorem bound_set_nonempty (k : ℕ) : {m : ℕ | IsJacobsthalBound k m}.Nonempty :=
  ⟨(k + 1).factorial, factorial_is_bound k⟩

/-- The infimum is attained and is itself a genuine bound. -/
theorem function_is_bound (k : ℕ) : IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (bound_set_nonempty k)

/-- Zero cannot be a bound because the modulus `1` is allowed. -/
theorem zero_not_bound (k : ℕ) : ¬ IsJacobsthalBound k 0 := by
  intro h
  obtain ⟨i, hi, _⟩ := h 1 (by decide) (by simp) 0
  omega

/-- The infimum never takes its empty-set value. -/
theorem function_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  have hh := function_is_bound k
  by_contra h
  have hz : jacobsthalFunction k = 0 := by omega
  apply zero_not_bound k
  simpa [hz] using hh

/-- Explicit elementary upper bound; it does not establish the quadratic conjecture. -/
theorem function_le_factorial (k : ℕ) : jacobsthalFunction k ≤ (k + 1).factorial := by
  exact Nat.sInf_le (factorial_is_bound k)

/-- For positive moduli, coprimality depends only on distinct prime factors. -/
theorem coprime_iff_avoids_prime_factors (m n : ℕ) (hn : n ≠ 0) :
    m.Coprime n ↔ ∀ p ∈ n.primeFactors, ¬ p ∣ m := by
  constructor
  · intro h p hp hpm
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.not_coprime_of_dvd_of_dvd hpprime.one_lt hpm hpn) h
  · intro h
    by_contra hnc
    obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩) hpm

/-- Prime powers cause no change to any coprimality test. -/
theorem same_prime_factors_same_coprimality (m n n' : ℕ) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (heq : n.primeFactors = n'.primeFactors) : m.Coprime n ↔ m.Coprime n' := by
  rw [coprime_iff_avoids_prime_factors m n hn,
    coprime_iff_avoids_prime_factors m n' hn', heq]

/-- A positive number with no prime factors is exactly one. -/
theorem positive_zero_prime_factors (n : ℕ) (hn : 0 < n)
    (h : n.primeFactors.card = 0) : n = 1 := by
  have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp h
  rcases Nat.primeFactors_eq_empty.mp hempty with hzero | hone
  · omega
  · exact hone

/-- Testing at nonnegative starts is equivalent to testing at all integer starts. -/
def NaturalStartBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℕ, ∃ i : ℕ, i < m ∧ (a + i).Coprime n

/-- Shifting a start by multiples of a positive modulus preserves coprimality. -/
theorem coprime_shift_mod (a : ℤ) (i n : ℕ) :
    (a + i).natAbs.Coprime n ↔ ((a % (n : ℤ)) + i).natAbs.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
  have hg : Int.gcd (a + (i : ℤ)) (n : ℤ) =
      Int.gcd ((a % (n : ℤ)) + (i : ℤ)) (n : ℤ) := by
    calc
      Int.gcd (a + (i : ℤ)) (n : ℤ) =
          Int.gcd ((a + (i : ℤ)) % (n : ℤ)) (n : ℤ) := (Int.gcd_emod _ _).symm
      _ = Int.gcd (((a % (n : ℤ)) + (i : ℤ)) % (n : ℤ)) (n : ℤ) := by
        simp only [Int.add_emod, Int.emod_emod]
      _ = Int.gcd ((a % (n : ℤ)) + (i : ℤ)) (n : ℤ) := Int.gcd_emod _ _
  simpa [Int.gcd_def] using congrArg (fun v : ℕ => v = 1) hg

/-- The integer and natural formulations yield exactly the same bounds. -/
theorem int_iff_nat_starts (k m : ℕ) : IsJacobsthalBound k m ↔ NaturalStartBound k m := by
  constructor
  · intro h n hn hc a
    obtain ⟨i, hi, hci⟩ := h n hn hc (a : ℤ)
    exact ⟨i, hi, by simpa only [← Int.natCast_add, Int.natAbs_natCast] using hci⟩
  · intro h n hn hc a
    have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    let r : ℕ := (a % (n : ℤ)).toNat
    have hr : (r : ℤ) = a % (n : ℤ) := by
      dsimp [r]
      exact Int.toNat_of_nonneg (Int.emod_nonneg a hnz)
    obtain ⟨i, hi, hci⟩ := h n hn hc r
    refine ⟨i, hi, (coprime_shift_mod a i n).mpr ?_⟩
    rw [← hr]
    simpa only [← Int.natCast_add, Int.natAbs_natCast] using hci

/-- The modulus `(k+1)!` supplies a run of `k` non-coprime integers, 2 through k+1. -/
theorem self_not_bound (k : ℕ) : ¬ IsJacobsthalBound k k := by
  intro h
  have hcard : ((k + 1).factorial).primeFactors.card ≤ k := by
    have hsub : ((k + 1).factorial).primeFactors ⊆ Finset.Icc 2 (k + 1) := by
      intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hpdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_Icc.mpr ⟨hpprime.two_le, hpprime.dvd_factorial.mp hpdvd⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  obtain ⟨i, hi, hc⟩ := h ((k + 1).factorial) (Nat.factorial_pos _) hcard 2
  have hcNat : (2 + i).Coprime ((k + 1).factorial) := by
    have heq : (2 : ℤ) + (i : ℤ) = ((2 + i : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [heq, Int.natAbs_natCast] at hc
    exact hc
  have hdiv : 2 + i ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  exact (Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2 + i) dvd_rfl hdiv) hcNat

/-- A simple linear lower bound, valid even at `k = 0`. -/
theorem function_ge_succ (k : ℕ) : k + 1 ≤ jacobsthalFunction k := by
  by_contra h
  have hle : jacobsthalFunction k ≤ k := by omega
  apply self_not_bound k
  intro n hn hc a
  obtain ⟨i, hi, hci⟩ := function_is_bound k n hn hc a
  exact ⟨i, lt_of_lt_of_le hi hle, hci⟩

theorem function_zero : jacobsthalFunction 0 = 1 := by
  have h := function_le_factorial 0
  have hl := function_ge_succ 0
  norm_num at h hl
  omega

theorem function_one : jacobsthalFunction 1 = 2 := by
  have h := function_le_factorial 1
  have hl := function_ge_succ 1
  norm_num at h hl
  omega

/-- The defining `sInf` is the least bound, not merely an arbitrary lower bound. -/
theorem bound_iff_function_le (k m : ℕ) :
    IsJacobsthalBound k m ↔ jacobsthalFunction k ≤ m := by
  constructor
  · intro h
    exact Nat.sInf_le h
  · intro h n hn hc a
    obtain ⟨i, hi, hci⟩ := function_is_bound k n hn hc a
    exact ⟨i, lt_of_lt_of_le hi h, hci⟩

/-- Among `k+1` pairwise-coprime naturals, one is coprime to any positive `n`
with at most `k` distinct prime factors. -/
theorem coprime_among_pairwise (k n : ℕ) (hn : n ≠ 0)
    (hcard : n.primeFactors.card ≤ k) (v : Fin (k + 1) → ℕ)
    (hpair : ∀ t u, t ≠ u → (v t).Coprime (v u)) :
    ∃ t, (v t).Coprime n := by
  classical
  by_contra hno
  have each_prime (t : Fin (k + 1)) : ∃ p ∈ n.primeFactors, p ∣ v t := by
    have hnc : ¬ (v t).Coprime n := by
      intro hc
      exact hno ⟨t, hc⟩
    obtain ⟨p, hp, hpt, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpt⟩
  choose p hp_mem hp_div using each_prime
  have pinj : Function.Injective p := by
    intro t u htu
    by_contra hne
    have hpprime := Nat.prime_of_mem_primeFactors (hp_mem t)
    have hpudvd : p t ∣ v u := by simpa [htu] using hp_div u
    exact (Nat.not_coprime_of_dvd_of_dvd hpprime.one_lt (hp_div t) hpudvd) (hpair t u hne)
  have h := Fintype.card_le_of_injective
    (fun t : Fin (k + 1) => (⟨p t, hp_mem t⟩ : ↥n.primeFactors))
    (by
      intro t u h
      apply pinj
      exact congrArg Subtype.val h)
  have hh : k + 1 ≤ n.primeFactors.card := by simpa using h
  omega

/-- In any four consecutive integers one can find an odd-even-odd triple. -/
theorem four_is_bound_at_two : IsJacobsthalBound 2 4 := by
  classical
  apply (int_iff_nat_starts 2 4).mpr
  intro n hn hcard a
  let d : ℕ := if Odd a then 0 else 1
  have hd : d ≤ 1 := by dsimp [d]; split_ifs <;> omega
  have hbodd : Odd (a + d) := by
    by_cases ha : Odd a
    · simp [d, ha]
    · simpa [d, ha] using (Nat.odd_add_one.mpr ha)
  let b := a + d
  have h01 : b.Coprime (b + 1) := by simp [Nat.coprime_self_add_right]
  have h02 : b.Coprime (b + 2) := by
    rw [Nat.coprime_self_add_right, Nat.coprime_two_right]
    exact hbodd
  have h12 : (b + 1).Coprime (b + 2) := by
    have h := (Nat.coprime_self_add_right (m := b + 1) (n := 1)).mpr (by simp)
    simpa [add_assoc] using h
  have h10 := h01.symm
  have h20 := h02.symm
  have h21 := h12.symm
  have hpair (t u : Fin 3) (htu : t ≠ u) : (b + (t : ℕ)).Coprime (b + (u : ℕ)) := by
    fin_cases t <;> fin_cases u <;> simp_all <;> assumption
  obtain ⟨t, ht⟩ := coprime_among_pairwise 2 n (ne_of_gt hn) hcard (fun t => b + t) hpair
  refine ⟨d + (t : ℕ), ?_, ?_⟩
  · have htt := t.isLt
    omega
  · simpa [b, add_assoc] using ht

/-- For `n=6`, the interval `2,3,4` has no coprime element. -/
theorem three_not_bound_at_two : ¬ IsJacobsthalBound 2 3 := by
  intro h
  have hc : (6 : ℕ).primeFactors.card ≤ 2 := by
    have h6 : (6 : ℕ).primeFactors = {2, 3} := by
      have hp := Nat.primeFactors_mul (a := 2) (b := 3) (by decide) (by decide)
      simp only [show 2 * 3 = (6 : ℕ) by decide, Nat.Prime.primeFactors Nat.prime_two,
        Nat.Prime.primeFactors Nat.prime_three] at hp
      exact hp.trans (by ext x; simp)
    simp [h6]
  obtain ⟨i, hi, hci⟩ := h 6 (by decide) hc 2
  interval_cases i <;> norm_num [Nat.Coprime] at hci

theorem function_two_ge_four : 4 ≤ jacobsthalFunction 2 := by
  by_contra h
  have hle : jacobsthalFunction 2 ≤ 3 := by omega
  exact three_not_bound_at_two ((bound_iff_function_le 2 3).mpr hle)

/-- Exact value at two prime factors. -/
theorem function_two : jacobsthalFunction 2 = 4 := by
  exact le_antisymm (Nat.sInf_le four_is_bound_at_two) function_two_ge_four

/-- The real-constant conjecture is exactly a uniform natural-coefficient interval bound. -/
theorem conjecture_iff_nat_interval_bound :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
      ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → IsJacobsthalBound k (A * k ^ 2) := by
  constructor
  · rintro ⟨C, hCpos, hC⟩
    obtain ⟨A, hA⟩ := exists_nat_gt C
    have hApos : 0 < A := by
      have hh : (0 : ℝ) < A := lt_trans hCpos hA
      exact_mod_cast hh
    refine ⟨A, hApos, ?_⟩
    intro k hk
    apply (bound_iff_function_le _ _).mpr
    have hh : (jacobsthalFunction k : ℝ) ≤ (A : ℝ) * (k : ℝ) ^ 2 :=
      (hC k hk).trans (mul_le_mul_of_nonneg_right (le_of_lt hA) (sq_nonneg (k : ℝ)))
    exact_mod_cast hh
  · rintro ⟨A, hApos, hA⟩
    refine ⟨(A : ℝ), by exact_mod_cast hApos, ?_⟩
    intro k hk
    have hh := (bound_iff_function_le k (A * k ^ 2)).mp (hA k hk)
    exact_mod_cast hh

/-- The preceding equivalence is for the type of the supplied theorem, without using its proof. -/
theorem spec_type_iff_nat_interval_bound :
    (type_of% @Erdos970.erdos_970) ↔
      ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → IsJacobsthalBound k (A * k ^ 2) :=
  conjecture_iff_nat_interval_bound

/-- A disproof requires arbitrarily large quadratic-scale bad intervals. -/
theorem neg_conjecture_iff_bad_intervals :
    (¬ ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
      ∀ A : ℕ, 0 < A → ∃ k : ℕ, 0 < k ∧ ∃ n : ℕ,
        0 < n ∧ n.primeFactors.card ≤ k ∧ ∃ a : ℤ,
          ∀ i : ℕ, i < A * k ^ 2 → ¬ (a + i).natAbs.Coprime n := by
  rw [conjecture_iff_nat_interval_bound]
  simp only [IsJacobsthalBound]
  push Not
  rfl

/-- The bad-interval criterion also matches the exact supplied negated theorem type. -/
theorem neg_spec_type_iff_bad_intervals :
    (¬ (type_of% @Erdos970.erdos_970)) ↔
      ∀ A : ℕ, 0 < A → ∃ k : ℕ, 0 < k ∧ ∃ n : ℕ,
        0 < n ∧ n.primeFactors.card ≤ k ∧ ∃ a : ℤ,
          ∀ i : ℕ, i < A * k ^ 2 → ¬ (a + i).natAbs.Coprime n :=
  neg_conjecture_iff_bad_intervals

/-- A constant in the quadratic estimate would have to be at least two. -/
theorem quadratic_constant_ge_two {C : ℝ}
    (h : ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) : 2 ≤ C := by
  have hh := h 1 (by decide)
  rw [function_one] at hh
  norm_num at hh
  exact hh

/-- This deliberately omits the guard from the actual specification. -/
def BoundWithoutPositiveGuard (k m : ℕ) : Prop :=
  ∀ n : ℕ, n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/-- The counterfactual unguarded set really is empty: take n=0 and a=2. -/
theorem unguarded_set_empty (k : ℕ) : {m : ℕ | BoundWithoutPositiveGuard k m} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨i, _, hc⟩ := hm 0 (by simp) 2
  have hcNat : (2 + i).Coprime 0 := by
    have heq : (2 : ℤ) + (i : ℤ) = ((2 + i : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [heq, Int.natAbs_natCast] at hc
    exact hc
  have h : 2 + i = 1 := (Nat.coprime_zero_right _).mp hcNat
  omega

/-- Consequently `sInf` of that *different* set is zero. -/
theorem unguarded_sInf_zero (k : ℕ) : sInf {m : ℕ | BoundWithoutPositiveGuard k m} = 0 := by
  rw [unguarded_set_empty, Nat.sInf_empty]

#print axioms factorial_is_bound
#print axioms bound_set_nonempty
#print axioms function_is_bound
#print axioms zero_not_bound
#print axioms function_pos
#print axioms function_le_factorial
#print axioms coprime_iff_avoids_prime_factors
#print axioms same_prime_factors_same_coprimality
#print axioms positive_zero_prime_factors
#print axioms coprime_shift_mod
#print axioms int_iff_nat_starts
#print axioms self_not_bound
#print axioms function_ge_succ
#print axioms function_zero
#print axioms function_one
#print axioms bound_iff_function_le
#print axioms coprime_among_pairwise
#print axioms four_is_bound_at_two
#print axioms three_not_bound_at_two
#print axioms function_two_ge_four
#print axioms function_two
#print axioms conjecture_iff_nat_interval_bound
#print axioms spec_type_iff_nat_interval_bound
#print axioms neg_conjecture_iff_bad_intervals
#print axioms neg_spec_type_iff_bad_intervals
#print axioms quadratic_constant_ge_two
#print axioms unguarded_set_empty
#print axioms unguarded_sInf_zero

end Erdos970Audit
