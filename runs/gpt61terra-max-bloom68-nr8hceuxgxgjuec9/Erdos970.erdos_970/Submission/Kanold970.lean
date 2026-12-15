import Submission.Audit
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kanold's Jacobsthal bound, with an independent partial sieve

This file proves the classical bound `jacobsthalFunction k ≤ 2^k` in the
unchanged Erdős 970 specification. It uses no proof of either sorry-backed
target statement. In fact it proves the additional explicit estimate

`jacobsthalFunction k ≤ (k+1)^3 * 2^(k/3+2)`,

where `/` is natural-number division. Thus the proof is asymptotically
stronger than `2^k`. It also proves a counterexample to the tempting, but
false, fixed-modulus recurrence `J(p*n) ≤ 2*J(n)`.

## Proof outline

For a finite set `Q` of primes let `ρ(Q) = ∏ (1 - 1/q)`. Exact
inclusion-exclusion and the fact that a residue class has discrepancy less
than one imply that the number of integers in any interval of length `L`
which are divisible by `d` and avoid `Q` differs from `L ρ(Q)/d` by less
than `2^|Q|`, whenever `d` is coprime to all primes of `Q`. If disjoint prime
sets `Q,R` cover the interval, a union bound for the `R` classes gives

`L ρ(Q) (1 - ∑_{p∈R} 1/p) < (|R|+1) 2^|Q|`.

Split the prime divisors at `k`: `Q = {p ≤ k}` and `R = {p > k}`. Then
`ρ(Q) ≥ 1/(k+1)`, `∑_{p∈R} 1/p ≤ k/(k+1)`, and
`|Q| ≤ floor(k/3)+2` (every prime other than 2 and 3 lies in one of two
reduced residue classes modulo 6). These inequalities yield the displayed
cubic-times-exponential bound, which is at most `2^k` for all `k ≥ 23`.

For smaller `k`, restrict first to odd moduli. Lengths 8 and 16 follow by
counting multiples; lengths `2^5` and `2^6` use a sieve by 3. For
`7 ≤ k ≤ 22`, oversieve by 3 and 5 and apply the partial sieve inequality.
Only finite, exact rational estimates are needed. Specifically, for primes
`p ≥ B`, a set `R` of size at most `K` satisfies

`∑_{p∈R} 1/p ≤ K/T + ∑_{B≤p≤T, p prime} (1/p - 1/T)`.

The checked bounds `(B,K,T,upper)` are `(5,4,13,13/25)`,
`(5,5,17,3/5)`, `(5,6,23,2/3)`, `(7,7,23,13/25)`,
`(7,12,37,2/3)` and `(7,22,59,4/5)`. The finite prime sets and the
rational inequalities are checked in the kernel. Finally, if 2 divides a modulus,
choose the odd positions of the interval. Those positions form a progression
with step 2, which is invertible modulo the product of the odd prime factors;
therefore the bound at `k-1` applies to them. This yields the result by
induction without assuming an invalid recurrence for arbitrary new primes.

The initial primorial bound and the fixed-modulus example are retained as
independent elementary results. The example is `J(5005)=5` and
`J(15015)≥11`, with `15015=3*5005` and `3 ∤ 5005`.

The sieve is elementary and is related to the inclusion-exclusion discussion
in Paseman, arXiv:1311.5944. Costello–Watts, arXiv:1306.1064, record
Kanold's `2^k` result; Ziller, arXiv:1903.11973, discusses the distinct
conjectural recurrence for the *uniform maximum*.
-/

open Finset
open scoped BigOperators

namespace Erdos970Kanold

open Erdos970 Erdos970Audit

/-- An interval of this primorial length works for every admissible modulus. -/
theorem primorial_is_bound (k : ℕ) : IsJacobsthalBound k ((k + 1) * primorial k) := by
  classical
  intro n hn hncard a
  let D := primorial k
  have hDpos : 0 < (D : ℤ) := by
    exact_mod_cast (primorial_pos k)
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
  have offset_lt (t : Fin (k + 1)) : offset t < (k + 1) * primorial k := by
    calc
      offset t = b + (t : ℕ) * D := rfl
      _ ≤ b + k * D := Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_of_lt_succ t.isLt)) b
      _ < D + k * D := Nat.add_lt_add_right hblt _
      _ = (k + 1) * primorial k := by simp only [D]; ring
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
      exact_mod_cast ((hp_prime t).dvd_primorial_iff.mpr hp_le)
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
      Nat.ModEq.cancel_right_of_coprime ((hp_prime t).coprime_iff_not_dvd.mpr
        (fun hdiv => (Nat.not_le_of_gt (hp_gt t)) ((hp_prime t).dvd_primorial_iff.mp hdiv))) hmulN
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


/-- The sharper bound in terms of the complete primorial. -/
theorem function_le_primorial (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1) * primorial k :=
  Nat.sInf_le (primorial_is_bound k)

/-- An explicit exponential bound valid at every index, including zero. -/
theorem function_le_four_pow (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1) * 4 ^ k :=
  (function_le_primorial k).trans (Nat.mul_le_mul_left (k + 1) (primorial_le_four_pow k))

theorem rough_interval_nat_local (k n : ℕ) (hn : n ≠ 0)
    (hcard : n.primeFactors.card ≤ k)
    (hlarge : ∀ p ∈ n.primeFactors, k < p) (a : ℕ) :
    ∃ i : ℕ, i < k + 1 ∧ (a + i).Coprime n := by
  classical
  by_contra hno
  have each_prime (t : Fin (k + 1)) : ∃ p ∈ n.primeFactors, p ∣ a + (t : ℕ) := by
    have hnc : ¬ (a + (t : ℕ)).Coprime n := by
      intro hc
      exact hno ⟨t, t.isLt, hc⟩
    obtain ⟨p, hp, hpt, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpt⟩
  choose p hp_mem hp_div using each_prime
  have pinj : Function.Injective p := by
    intro t u htu
    have ht0 : a + (t : ℕ) ≡ 0 [MOD p t] := Nat.modEq_zero_iff_dvd.mpr (hp_div t)
    have hu0 : a + (u : ℕ) ≡ 0 [MOD p t] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      simpa [htu] using hp_div u
    have htuN : (t : ℕ) ≡ (u : ℕ) [MOD p t] :=
      Nat.ModEq.add_left_cancel' a (ht0.trans hu0.symm)
    apply Fin.ext
    exact htuN.eq_of_lt_of_lt
      (lt_of_le_of_lt (Nat.le_of_lt_succ t.isLt) (hlarge _ (hp_mem t)))
      (lt_of_le_of_lt (Nat.le_of_lt_succ u.isLt) (hlarge _ (hp_mem t)))
  have hc := Fintype.card_le_of_injective
    (fun t : Fin (k + 1) => (⟨p t, hp_mem t⟩ : ↥n.primeFactors))
    (by
      intro t u h
      apply pinj
      exact congrArg Subtype.val h)
  have hc' : k + 1 ≤ n.primeFactors.card := by simpa using hc
  omega

/-- The same rough-modulus bound for all integer starts. -/
theorem rough_interval_int_local (k n : ℕ) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k)
    (hlarge : ∀ p ∈ n.primeFactors, k < p) (a : ℤ) :
    ∃ i : ℕ, i < k + 1 ∧ (a + i).natAbs.Coprime n := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  let r : ℕ := (a % (n : ℤ)).toNat
  have hr : (r : ℤ) = a % (n : ℤ) := by
    dsimp [r]
    exact Int.toNat_of_nonneg (Int.emod_nonneg a hnz)
  obtain ⟨i, hi, hci⟩ := rough_interval_nat_local k n (ne_of_gt hn) hcard hlarge r
  refine ⟨i, hi, (coprime_shift_mod a i n).mpr ?_⟩
  rw [← hr]
  simpa only [← Int.natCast_add, Int.natAbs_natCast] using hci


/-- A fixed-modulus interval condition (no restriction on the number of primes). -/
def ModulusBound (n m : ℕ) : Prop :=
  ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/-- Classical Jacobsthal function of one modulus, distinguished from `h(k)`. -/
noncomputable def modulusJacobsthal (n : ℕ) : ℕ :=
  sInf {m : ℕ | ModulusBound n m}

/-- For a positive modulus, the infimum is attained. -/
theorem modulusJacobsthal_is_bound {n : ℕ} (hn : 0 < n) :
    ModulusBound n (modulusJacobsthal n) := by
  unfold modulusJacobsthal
  change sInf {m : ℕ | ModulusBound n m} ∈ {m : ℕ | ModulusBound n m}
  apply Nat.sInf_mem
  exact ⟨_, primorial_is_bound n.primeFactors.card n hn (le_refl _)⟩

/-- A single fixed-modulus bound majorizes the fixed-modulus function. -/
theorem modulusJacobsthal_le {n m : ℕ} (h : ModulusBound n m) :
    modulusJacobsthal n ≤ m := Nat.sInf_le h

/-- Any failed fixed-modulus bound lies strictly below its Jacobsthal value. -/
theorem lt_modulusJacobsthal {n m : ℕ} (hn : 0 < n) (h : ¬ ModulusBound n m) :
    m < modulusJacobsthal n := by
  by_contra hnot
  have hh := modulusJacobsthal_is_bound hn
  apply h
  intro a
  obtain ⟨i, hi, hc⟩ := hh a
  exact ⟨i, lt_of_lt_of_le hi (Nat.le_of_not_gt hnot), hc⟩

/-- The four prime factors of the concrete counterexample. -/
theorem primeFactors_5005 : (5005 : ℕ).primeFactors = {5, 7, 11, 13} := by
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  change ((5 * 7) * (11 * 13) : ℕ).primeFactors = _
  rw [Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    h5.primeFactors, h7.primeFactors, h11.primeFactors, h13.primeFactors]
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Every five consecutive integers contain one coprime to `5*7*11*13`. -/
theorem bound_5005 : ModulusBound 5005 5 := by
  intro a
  apply rough_interval_int_local 4 5005 (by decide) ?_ ?_ a
  · rw [primeFactors_5005]; decide
  · intro p hp
    rw [primeFactors_5005] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- The interval `[504,508)` has no integer coprime to 5005. -/
theorem not_bound_5005_four : ¬ ModulusBound 5005 4 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 504
  have hc' : (504 + i).Coprime 5005 := by
    have heq : (504 : ℤ) + (i : ℤ) = ((504 + i : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [heq, Int.natAbs_natCast] at hc
    exact hc
  interval_cases i <;> norm_num [Nat.Coprime] at hc'

/-- The fixed-modulus Jacobsthal value is exactly five. -/
theorem modulusJacobsthal_5005 : modulusJacobsthal 5005 = 5 := by
  have hu := modulusJacobsthal_le bound_5005
  have hl := lt_modulusJacobsthal (by decide : 0 < 5005) not_bound_5005_four
  omega

/-- `2778,...,2787` are all non-coprime to `3*5005 = 15015`. -/
theorem not_bound_15015_ten : ¬ ModulusBound 15015 10 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 2778
  have hc' : (2778 + i).Coprime 15015 := by
    have heq : (2778 : ℤ) + (i : ℤ) = ((2778 + i : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [heq, Int.natAbs_natCast] at hc
    exact hc
  interval_cases i <;> norm_num [Nat.Coprime] at hc'

/-- The interval above forces the fixed-modulus gap to be at least eleven. -/
theorem modulusJacobsthal_15015_ge_eleven : 11 ≤ modulusJacobsthal 15015 := by
  have h := lt_modulusJacobsthal (by decide : 0 < 15015) not_bound_15015_ten
  omega

/-- Multiplication by a new prime need not at most double the fixed-modulus gap. -/
theorem no_fixed_modulus_doubling :
    ∃ n p : ℕ, 0 < n ∧ p.Prime ∧ n.Coprime p ∧
      2 * modulusJacobsthal n < modulusJacobsthal (p * n) := by
  refine ⟨5005, 3, by decide, by decide, by decide, ?_⟩
  rw [modulusJacobsthal_5005]
  norm_num only
  exact lt_modulusJacobsthal (by decide : 0 < 15015) not_bound_15015_ten

/-- A residue class in a consecutive integer interval differs from its expected
    size by strictly less than one. -/
theorem count_dvd_discrepancy (a L d : ℕ) (hd : 0 < d) :
    |(((Ico a (a + L)).filter (fun x ↦ d ∣ x)).card : ℚ) - (L : ℚ) / d| < 1 := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hceil_le : ⌈(a : ℚ) / d⌉ ≤ ⌈((a + L : ℕ) : ℚ) / d⌉ := by
    apply Int.ceil_mono
    apply div_le_div_of_nonneg_right _ (le_of_lt hdQ)
    exact_mod_cast Nat.le_add_right a L
  have hcard := Nat.Ico_filter_modEq_card a (a + L) hd 0
  have hc : ((((Ico a (a + L)).filter (fun x ↦ d ∣ x)).card : ℕ) : ℤ) =
       ⌈((a + L : ℕ) : ℚ) / d⌉ - ⌈(a : ℚ) / d⌉ := by
    simpa only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero,
      max_eq_left (sub_nonneg.mpr hceil_le)] using hcard
  have hcQ : ((((Ico a (a + L)).filter (fun x ↦ d ∣ x)).card : ℕ) : ℚ) =
       (⌈((a + L : ℕ) : ℚ) / d⌉ : ℚ) - (⌈(a : ℚ) / d⌉ : ℚ) := by
    exact_mod_cast hc
  rw [hcQ]
  apply abs_lt.mpr
  have h1 := Int.le_ceil ((a : ℚ) / d)
  have h2 := Int.ceil_lt_add_one ((a : ℚ) / d)
  have h3 := Int.le_ceil (((a + L : ℕ) : ℚ) / d)
  have h4 := Int.ceil_lt_add_one (((a + L : ℕ) : ℚ) / d)
  have had : (((a + L : ℕ) : ℚ) / d) = (a : ℚ) / d + (L : ℚ) / d := by
    rw [Nat.cast_add, add_div]
  constructor <;> linarith

/-- Product of a finite set of primes. -/
def subproduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

lemma subproduct_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    0 < subproduct S := by
  apply Finset.prod_pos
  intro p hp
  exact (hs p hp).pos

lemma subproduct_dvd_iff {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (x : ℕ) :
    subproduct S ∣ x ↔ ∀ p ∈ S, p ∣ x := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem id hp) h
  · intro h
    exact Finset.prod_primes_dvd x (fun p hp ↦ (hs p hp).prime) h

/-- Product of divisibility indicators picks out divisibility by the prime product. -/
lemma prod_indicator (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (x : ℕ) :
    (∏ p ∈ S, (if p ∣ x then 1 else 0 : ℚ)) =
      if subproduct S ∣ x then 1 else 0 := by
  classical
  by_cases hx : ∀ p ∈ S, p ∣ x
  · have hdiv := (subproduct_dvd_iff hs x).mpr hx
    simp only [if_pos hdiv]
    apply Finset.prod_eq_one
    intro p hp
    simp [hx p hp]
  · have hn : ¬ subproduct S ∣ x := fun h ↦ hx ((subproduct_dvd_iff hs x).mp h)
    rw [if_neg hn]
    push Not at hx
    obtain ⟨p, hp, hpnot⟩ := hx
    apply Finset.prod_eq_zero hp
    simp [hpnot]


/-- The expected proportion of points avoiding all the primes. -/
def density (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 - (p : ℚ)⁻¹)

lemma density_expansion (P : Finset ℕ) :
    density P = ∑ S ∈ P.powerset, (-1 : ℚ) ^ S.card * ((subproduct S : ℕ) : ℚ)⁻¹ := by
  classical
  unfold density
  rw [Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_inv_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  congr 2
  simp [subproduct, Nat.cast_prod]


lemma density_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) : 0 ≤ density P := by
  unfold density
  apply Finset.prod_nonneg
  intro p hp
  apply sub_nonneg.mpr
  apply inv_le_one_of_one_le₀
  have hp1 : 1 ≤ p := (by omega : 1 ≤ 2).trans (hP p hp)
  exact_mod_cast hp1

/-- A crude Euler-product lower bound using only distinct integers ≥ 2:
    `∏ (1-1/p) ≥ 1/(|P|+1)`. -/
theorem density_lower (P : Finset ℕ) : (∀ p ∈ P, 2 ≤ p) →
    (1 : ℚ) ≤ ((P.card : ℚ) + 1) * density P := by
  classical
  induction P using Finset.strongInduction with
  | H P IH =>
    intro hP
    by_cases hem : P.Nonempty
    · let p : ℕ := P.max' hem
      have hpmem : p ∈ P := Finset.max'_mem P hem
      let Q := P.erase p
      have hQlt : Q ⊂ P := Finset.erase_ssubset hpmem
      have hQpr : ∀ q ∈ Q, 2 ≤ q := by
        intro q hq
        exact hP q (Finset.mem_of_mem_erase hq)
      have hQbound := IH Q hQlt hQpr
      have hQnonneg : 0 ≤ density Q := density_nonneg hQpr
      have hQcard : Q.card + 1 = P.card := Finset.card_erase_add_one hpmem
      have hsub : P ⊆ Icc 2 p := by
        intro q hq
        exact Finset.mem_Icc.mpr ⟨hP q hq, Finset.le_max' P q hq⟩
      have hcardp : P.card + 1 ≤ p := by
        have h := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h
        have hp2 := hP p hpmem
        omega
      have hpSize : Q.card + 2 ≤ p := by omega
      have hpQpos : (0 : ℚ) < p := by
        have hp2 := hP p hpmem
        exact_mod_cast (by omega : 0 < p)
      have hpQsize : ((Q.card : ℚ) + 2) ≤ (p : ℚ) := by exact_mod_cast hpSize
      have hdiv : ((Q.card : ℚ) + 2) / p ≤ 1 := (div_le_one hpQpos).mpr hpQsize
      have hratio : ((Q.card : ℚ) + 1) ≤ ((Q.card : ℚ) + 2) * (1 - (p : ℚ)⁻¹) := by
        rw [div_eq_mul_inv] at hdiv
        nlinarith
      have hmult := mul_le_mul_of_nonneg_right hratio hQnonneg
      have hDecomp : density P = (1 - (p : ℚ)⁻¹) * density Q := by
        unfold density
        exact (Finset.mul_prod_erase P (fun q ↦ (1 - (q : ℚ)⁻¹)) hpmem).symm
      calc
        (1 : ℚ) ≤ ((Q.card : ℚ) + 1) * density Q := hQbound
        _ ≤ (((Q.card : ℚ) + 2) * (1 - (p : ℚ)⁻¹)) * density Q := hmult
        _ = ((P.card : ℚ) + 1) * density P := by
          rw [hDecomp]
          have hcQ : (Q.card : ℚ) + 1 = P.card := by exact_mod_cast hQcard
          rw [← hcQ]
          ring
    · have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
      simp [hPempty, density]


/-- A finite set of numbers ≥ 5 in the two reduced residue classes modulo 6
    has maximum at least three times its cardinality plus one. -/
lemma card_wheel6_max (P : Finset ℕ) (hem : P.Nonempty)
    (hP : ∀ p ∈ P, 5 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5)) :
    3 * P.card + 1 ≤ P.max' hem := by
  classical
  let p := P.max' hem
  have hp : p ∈ P := Finset.max'_mem P hem
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := (hP p hp).2
  have hmap : Set.MapsTo (fun q : ℕ ↦ q / 3) ↑P ↑(Icc 1 (p / 3)) := by
    intro q hq
    change q / 3 ∈ Icc 1 (p / 3)
    have hq5 := (hP q hq).1
    have hq6 := (hP q hq).2
    have hqp : q ≤ p := Finset.le_max' P q hq
    apply Finset.mem_Icc.mpr
    omega
  have hinj : Set.InjOn (fun q : ℕ ↦ q / 3) ↑P := by
    intro q hq r hr hqr
    change q / 3 = r / 3 at hqr
    have hq6 := (hP q hq).2
    have hr6 := (hP r hr).2
    omega
  have hc := Finset.card_le_card_of_injOn (fun q : ℕ ↦ q / 3) hmap hinj
  rw [Nat.card_Icc] at hc
  change 3 * P.card + 1 ≤ p
  omega


/-- Every prime except 2 and 3 lies in a reduced residue class modulo 6. -/
lemma prime_wheel6 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    5 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5) := by
  have hp4 : p ≠ 4 := by
    intro heq
    subst p
    norm_num at hp
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hnot3 : ¬ 3 ∣ p := by
    intro hdiv
    exact hp3 ((hp.dvd_iff_eq (by decide)).mp hdiv)
  have hmod3 : p % 3 ≠ 0 := by
    intro hh
    exact hnot3 (Nat.dvd_of_mod_eq_zero hh)
  constructor
  · exact hp5
  · omega


/-- The integers of `[a,a+L)` divisible by `d` and avoiding every prime in `Q`. -/
def survivors (Q : Finset ℕ) (a L d : ℕ) : Finset ℕ :=
  (Ico a (a + L)).filter (fun x ↦ d ∣ x ∧ ∀ q ∈ Q, ¬ q ∣ x)

lemma indicator_avoids (Q : Finset ℕ) (x : ℕ) :
    (∏ q ∈ Q, (1 - if q ∣ x then 1 else 0 : ℚ)) =
      if ∀ q ∈ Q, ¬ q ∣ x then 1 else 0 := by
  classical
  by_cases h : ∀ q ∈ Q, ¬ q ∣ x
  · simp only [if_pos h]
    apply Finset.prod_eq_one
    intro q hq
    simp [h q hq]
  · simp only [if_neg h]
    push Not at h
    obtain ⟨q, hq, hqx⟩ := h
    apply Finset.prod_eq_zero hq
    simp [hqx]

lemma indicator_coprime_mul {d e x : ℕ} (hcop : d.Coprime e) :
    ((if d ∣ x then 1 else 0 : ℚ) * (if e ∣ x then 1 else 0)) =
      if d * e ∣ x then 1 else 0 := by
  have heq : d * e ∣ x ↔ d ∣ x ∧ e ∣ x := by
    constructor
    · intro hh
      exact ⟨dvd_trans (dvd_mul_right d e) hh, dvd_trans (dvd_mul_left e d) hh⟩
    · rintro ⟨hd, he⟩
      exact hcop.mul_dvd_of_dvd_of_dvd hd he
  by_cases hd : d ∣ x <;> by_cases he : e ∣ x <;> simp [hd, he, heq]

/-- Exact inclusion–exclusion for survivors, also requiring divisibility by `d`. -/
theorem survivors_inclusion_exclusion (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (a L d : ℕ)
    (hcop : ∀ q ∈ Q, d.Coprime q) :
    ((survivors Q a L d).card : ℚ) =
      ∑ S ∈ Q.powerset, (-1 : ℚ) ^ S.card *
        (((Ico a (a + L)).filter (fun x ↦ d * subproduct S ∣ x)).card : ℚ) := by
  classical
  have hpoint (x : ℕ) :
      ((if d ∣ x then 1 else 0 : ℚ) *
        (if ∀ q ∈ Q, ¬ q ∣ x then 1 else 0)) =
      ∑ S ∈ Q.powerset, (-1 : ℚ) ^ S.card *
        (if d * subproduct S ∣ x then 1 else 0) := by
    rw [← indicator_avoids Q x, Finset.prod_sub]
    simp only [Finset.prod_const_one, mul_one]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hSsub := Finset.mem_powerset.mp hS
    have hScop : d.Coprime (subproduct S) := by
      unfold subproduct
      exact Nat.Coprime.prod_right (fun q hq ↦ hcop q (hSsub hq))
    rw [prod_indicator S (fun q hq ↦ hQ q (hSsub hq)) x]
    rw [← indicator_coprime_mul hScop]
    ring
  calc
    ((survivors Q a L d).card : ℚ) =
        ∑ x ∈ Ico a (a + L),
          (if d ∣ x ∧ ∀ q ∈ Q, ¬ q ∣ x then 1 else 0 : ℚ) := by
      simp only [survivors, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ x ∈ Ico a (a + L),
          (if d ∣ x then 1 else 0 : ℚ) *
            (if ∀ q ∈ Q, ¬ q ∣ x then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hd : d ∣ x <;> by_cases ha : ∀ q ∈ Q, ¬ q ∣ x <;> simp [hd, ha]
    _ = ∑ x ∈ Ico a (a + L), ∑ S ∈ Q.powerset,
          (-1 : ℚ) ^ S.card * (if d * subproduct S ∣ x then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hpoint x
    _ = ∑ S ∈ Q.powerset, ∑ x ∈ Ico a (a + L),
          (-1 : ℚ) ^ S.card * (if d * subproduct S ∣ x then 1 else 0) := Finset.sum_comm
    _ = ∑ S ∈ Q.powerset, (-1 : ℚ) ^ S.card *
        (((Ico a (a + L)).filter (fun x ↦ d * subproduct S ∣ x)).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]


/-- The partial sieve is uniform over intervals and over a coprime progression. -/
theorem survivors_discrepancy (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (a L d : ℕ) (hd : 0 < d)
    (hcop : ∀ q ∈ Q, d.Coprime q) :
    |((survivors Q a L d).card : ℚ) - ((L : ℚ) / d) * density Q|
      < (2 : ℚ) ^ Q.card := by
  classical
  have hterm (S : Finset ℕ) (hS : S ∈ Q.powerset) :
      |(-1 : ℚ) ^ S.card *
        ((((Ico a (a + L)).filter (fun x ↦ d * subproduct S ∣ x)).card : ℚ) -
          (L : ℚ) / (d * subproduct S : ℕ))| < 1 := by
    have hsprime : ∀ q ∈ S, q.Prime := fun q hq ↦ hQ q ((Finset.mem_powerset.mp hS) hq)
    have hdis := count_dvd_discrepancy a L (d * subproduct S)
      (Nat.mul_pos hd (subproduct_pos hsprime))
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hdis
  have heq : ((survivors Q a L d).card : ℚ) - ((L : ℚ) / d) * density Q =
      ∑ S ∈ Q.powerset, (-1 : ℚ) ^ S.card *
        ((((Ico a (a + L)).filter (fun x ↦ d * subproduct S ∣ x)).card : ℚ) -
          (L : ℚ) / (d * subproduct S : ℕ)) := by
    rw [survivors_inclusion_exclusion Q hQ a L d hcop, density_expansion, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq]
  calc
    |∑ S ∈ Q.powerset, (-1 : ℚ) ^ S.card *
        ((((Ico a (a + L)).filter (fun x ↦ d * subproduct S ∣ x)).card : ℚ) -
          (L : ℚ) / (d * subproduct S : ℕ))| ≤
      ∑ S ∈ Q.powerset, |(-1 : ℚ) ^ S.card *
        ((((Ico a (a + L)).filter (fun x ↦ d * subproduct S ∣ x)).card : ℚ) -
          (L : ℚ) / (d * subproduct S : ℕ))| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _S ∈ Q.powerset, (1 : ℚ) :=
      Finset.sum_lt_sum_of_nonempty ⟨∅, by simp⟩ hterm
    _ = (2 : ℚ) ^ Q.card := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset,
        Nat.cast_pow, Nat.cast_ofNat]


/-- Partial sieve inequality: sieve by `Q`, then use a union bound over the
    remaining prime classes `R`. The sets need not exhaust a given modulus:
    this permits oversieving by any convenient small primes. -/
theorem partial_sieve_cover (Q R : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hR : ∀ p ∈ R, p.Prime)
    (hdisj : Disjoint Q R) (a L : ℕ)
    (cover : ∀ x ∈ Ico a (a + L),
      (∃ q ∈ Q, q ∣ x) ∨ (∃ p ∈ R, p ∣ x)) :
    (L : ℚ) * density Q * (1 - ∑ p ∈ R, (p : ℚ)⁻¹) <
      ((R.card : ℚ) + 1) * (2 : ℚ) ^ Q.card := by
  classical
  have hsubset : survivors Q a L 1 ⊆ R.biUnion (fun p ↦ survivors Q a L p) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxavoid := hx'.2.2
    rcases cover x hx'.1 with ⟨q, hq, hqx⟩ | ⟨p, hp, hpx⟩
    · exact False.elim (hxavoid q hq hqx)
    · apply Finset.mem_biUnion.mpr
      exact ⟨p, hp, Finset.mem_filter.mpr ⟨hx'.1, hpx, hxavoid⟩⟩
  have hcard : (survivors Q a L 1).card ≤ ∑ p ∈ R, (survivors Q a L p).card :=
    (Finset.card_le_card hsubset).trans Finset.card_biUnion_le
  have hcardQ : ((survivors Q a L 1).card : ℚ) ≤
      ∑ p ∈ R, ((survivors Q a L p).card : ℚ) := by
    exact_mod_cast hcard
  have hmain := survivors_discrepancy Q hQ a L 1 (by decide) (fun q hq ↦ Nat.coprime_one_left q)
  have hlow : (L : ℚ) * density Q <
      ((survivors Q a L 1).card : ℚ) + (2 : ℚ) ^ Q.card := by
    have hh := (abs_lt.mp hmain).1
    simp only [Nat.cast_one, div_one] at hh
    linarith
  have hupp (p : ℕ) (hp : p ∈ R) :
      ((survivors Q a L p).card : ℚ) ≤
        ((L : ℚ) / p) * density Q + (2 : ℚ) ^ Q.card := by
    have hcop : ∀ q ∈ Q, p.Coprime q := by
      intro q hq
      apply (Nat.coprime_primes (hR p hp) (hQ q hq)).mpr
      intro heq
      subst p
      exact (Finset.disjoint_left.mp hdisj hq) hp
    have hdis := survivors_discrepancy Q hQ a L p (hR p hp).pos hcop
    have hh := (abs_lt.mp hdis).2
    linarith
  have hsum := Finset.sum_le_sum hupp
  have hsumEq : (∑ p ∈ R, (((L : ℚ) / p) * density Q + (2 : ℚ) ^ Q.card)) =
      ((L : ℚ) * density Q) * (∑ p ∈ R, (p : ℚ)⁻¹) +
        (R.card : ℚ) * (2 : ℚ) ^ Q.card := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    simp only [div_eq_mul_inv]
    ring
  rw [hsumEq] at hsum
  nlinarith


/-- At most `t/3+2` primes can lie below `t`, using only the wheel mod 6. -/
theorem small_prime_card (P : Finset ℕ) (t : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hsmall : ∀ p ∈ P, p ≤ t) :
    P.card ≤ t / 3 + 2 := by
  classical
  let P2 := P.erase 2
  let Q := P2.erase 3
  have hP2card : P.card ≤ P2.card + 1 := by
    by_cases h : 2 ∈ P
    · have heq : P2.card + 1 = P.card := Finset.card_erase_add_one h
      omega
    · have heq : P2.card = P.card := congrArg Finset.card (Finset.erase_eq_of_notMem h)
      omega
  have hQcard : P2.card ≤ Q.card + 1 := by
    by_cases h : 3 ∈ P2
    · have heq : Q.card + 1 = P2.card := Finset.card_erase_add_one h
      omega
    · have heq : Q.card = P2.card := congrArg Finset.card (Finset.erase_eq_of_notMem h)
      omega
  by_cases hem : Q.Nonempty
  · have hQpr : ∀ p ∈ Q, 5 ≤ p ∧ (p % 6 = 1 ∨ p % 6 = 5) := by
      intro p hp
      have hp2' : p ∈ P2 := Finset.mem_of_mem_erase hp
      have hpP : p ∈ P := Finset.mem_of_mem_erase hp2'
      exact prime_wheel6 (hP p hpP) (Finset.mem_erase.mp hp2').1 (Finset.mem_erase.mp hp).1
    have hmax := card_wheel6_max Q hem hQpr
    have hmaxsmall : Q.max' hem ≤ t := by
      have hm : Q.max' hem ∈ P :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.max'_mem Q hem))
      exact hsmall _ hm
    omega
  · have hQempty : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    simp only [hQempty, Finset.card_empty] at hQcard
    omega


/-- With at most `k` primes exceeding `k`, their reciprocal sum is at most
    `k/(k+1)`. -/
theorem reciprocal_large (R : Finset ℕ) (k : ℕ)
    (hR : R.card ≤ k) (hlarge : ∀ p ∈ R, k < p) :
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤ (k : ℚ) / ((k : ℚ) + 1) := by
  have hdenpos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hpoint (p : ℕ) (hp : p ∈ R) : (p : ℚ)⁻¹ ≤ ((k : ℚ) + 1)⁻¹ := by
    have hsizeNat := hlarge p hp
    have hsize : (k : ℚ) + 1 ≤ (p : ℚ) := by exact_mod_cast hsizeNat
    have hppos : (0 : ℚ) < p := by linarith
    exact (inv_le_inv₀ hppos hdenpos).mpr hsize
  have hsum := Finset.sum_le_card_nsmul R (fun p : ℕ ↦ (p : ℚ)⁻¹)
    (((k : ℚ) + 1)⁻¹) hpoint
  simp only [nsmul_eq_mul] at hsum
  have hcard : (R.card : ℚ) ≤ k := by exact_mod_cast hR
  have hmul := mul_le_mul_of_nonneg_right hcard (le_of_lt (inv_pos.mpr hdenpos))
  calc
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤ (R.card : ℚ) * ((k : ℚ) + 1)⁻¹ := hsum
    _ ≤ (k : ℚ) * ((k : ℚ) + 1)⁻¹ := hmul
    _ = (k : ℚ) / ((k : ℚ) + 1) := by rw [div_eq_mul_inv]

/-- Length obtained by sieving primes up to `k`, then using a union bound
    for all remaining prime classes. -/
def partialSieveLength (k : ℕ) : ℕ := (k + 1) ^ 3 * 2 ^ (k / 3 + 2)

/-- An elementary universal bound with growth `poly(k) * 2^(k/3)`. -/
theorem partial_sieve_is_bound (k : ℕ) :
    Erdos970.IsJacobsthalBound k (partialSieveLength k) := by
  classical
  apply (Erdos970Audit.int_iff_nat_starts k (partialSieveLength k)).mpr
  intro n hn hcard a
  by_contra hno
  let P : Finset ℕ := n.primeFactors
  let Q : Finset ℕ := P.filter (fun p ↦ p ≤ k)
  let R : Finset ℕ := P.filter (fun p ↦ k < p)
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hR : ∀ p ∈ R, p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hRcard : R.card ≤ k := (Finset.card_filter_le P _).trans hcard
  have hQcard : Q.card ≤ k / 3 + 2 :=
    small_prime_card Q k hQ (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hdisj : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro p hp hpr
    have hpq := (Finset.mem_filter.mp hp).2
    have hpr := (Finset.mem_filter.mp hpr).2
    omega
  have cover : ∀ x ∈ Ico a (a + partialSieveLength k),
      (∃ q ∈ Q, q ∣ x) ∨ (∃ p ∈ R, p ∣ x) := by
    intro x hx
    have hxa := (Finset.mem_Ico.mp hx).1
    have hxlt := (Finset.mem_Ico.mp hx).2
    let i := x - a
    have heq : a + i = x := by dsimp [i]; omega
    have hi : i < partialSieveLength k := by dsimp [i]; omega
    have hncp : ¬ x.Coprime n := by
      intro hc
      apply hno
      exact ⟨i, hi, heq ▸ hc⟩
    obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncp
    have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp, hpn, ne_of_gt hn⟩
    by_cases hsmall : p ≤ k
    · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hpP, hsmall⟩, hpx⟩
    · exact Or.inr ⟨p, Finset.mem_filter.mpr ⟨hpP, by omega⟩, hpx⟩
  have hsieve := partial_sieve_cover Q R hQ hR hdisj a (partialSieveLength k) cover
  have hrecip := reciprocal_large R k hRcard (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hgap : (1 : ℚ) ≤ ((k : ℚ) + 1) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹) := by
    have hh := (le_div_iff₀ (show (0 : ℚ) < (k : ℚ) + 1 by positivity)).mp hrecip
    nlinarith
  have hQk : Q.card ≤ k := (Finset.card_filter_le P _).trans hcard
  have hden := density_lower Q (fun q hq ↦ (hQ q hq).two_le)
  have hden0 : 0 ≤ density Q := density_nonneg (fun q hq ↦ (hQ q hq).two_le)
  have hden1 : (1 : ℚ) ≤ ((k : ℚ) + 1) * density Q := by
    have hQkQ : (Q.card : ℚ) ≤ k := by exact_mod_cast hQk
    nlinarith [mul_nonneg (sub_nonneg.mpr hQkQ) hden0]
  have hpair : (1 : ℚ) ≤ (((k : ℚ) + 1) * density Q) *
      (((k : ℚ) + 1) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) :=
    one_le_mul_of_one_le_of_one_le hden1 hgap
  have hpow : (2 : ℚ) ^ Q.card ≤ (2 : ℚ) ^ (k / 3 + 2) :=
    pow_le_pow_right₀ (by norm_num) hQcard
  have hRcardQ : (R.card : ℚ) ≤ k := by exact_mod_cast hRcard
  have hpairMul := mul_le_mul_of_nonneg_right hpair
    (show (0 : ℚ) ≤ ((k : ℚ) + 1) * (2 : ℚ) ^ (k / 3 + 2) by positivity)
  have hpowMul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℚ) ≤ (k : ℚ) + 1)
  have hcardMul := mul_le_mul_of_nonneg_right (by linarith :
    (R.card : ℚ) + 1 ≤ (k : ℚ) + 1) (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ Q.card)
  have hLcast : (partialSieveLength k : ℚ) =
      ((k : ℚ) + 1) ^ 3 * (2 : ℚ) ^ (k / 3 + 2) := by
    simp only [partialSieveLength, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one]
  have hLfact : (partialSieveLength k : ℚ) * density Q *
      (1 - ∑ p ∈ R, (p : ℚ)⁻¹) =
      (((k : ℚ) + 1) * density Q) * (((k : ℚ) + 1) *
        (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) *
        (((k : ℚ) + 1) * (2 : ℚ) ^ (k / 3 + 2)) := by
    rw [hLcast]
    ring
  rw [hLfact] at hsieve
  nlinarith

theorem function_le_partial_sieve (k : ℕ) :
    Erdos970.jacobsthalFunction k ≤ partialSieveLength k :=
  Nat.sInf_le (partial_sieve_is_bound k)

/-- The exponential slack dominates the cubic factor once `k ≥ 23`. -/
lemma polynomial_le_pow_two_thirds (k : ℕ) (hk : 23 ≤ k) :
    4 * (k + 1) ^ 3 ≤ 2 ^ (k - k / 3) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 26
    · interval_cases k <;> norm_num
    · let j := k - 3
      have hjk : j + 3 = k := by dsimp [j]; omega
      have hj23 : 23 ≤ j := by omega
      have hjlt : j < k := by omega
      have hprev := ih j hjlt hj23
      have hdiff : k - k / 3 = (j - j / 3) + 2 := by omega
      have hlin : 2 * (k + 1) ≤ 3 * (j + 1) := by omega
      have hp := Nat.pow_le_pow_left hlin 3
      have hp' : 8 * (k + 1) ^ 3 ≤ 27 * (j + 1) ^ 3 := by
        simpa only [mul_pow, show (2 : ℕ) ^ 3 = 8 by decide,
          show (3 : ℕ) ^ 3 = 27 by decide] using hp
      have hcube : (k + 1) ^ 3 ≤ 4 * (j + 1) ^ 3 := by omega
      calc
        4 * (k + 1) ^ 3 ≤ 4 * (4 * (j + 1) ^ 3) := Nat.mul_le_mul_left 4 hcube
        _ ≤ 4 * 2 ^ (j - j / 3) := Nat.mul_le_mul_left 4 hprev
        _ = 2 ^ (k - k / 3) := by rw [hdiff, pow_add]; norm_num; ring

/-- Kanold's exponential bound in the range `k ≥ 23`. -/
theorem partial_length_le_two_pow (k : ℕ) (hk : 23 ≤ k) :
    partialSieveLength k ≤ 2 ^ k := by
  have hpoly := polynomial_le_pow_two_thirds k hk
  have hsplit : k / 3 + (k - k / 3) = k := by omega
  calc
    partialSieveLength k = (4 * (k + 1) ^ 3) * 2 ^ (k / 3) := by
      simp only [partialSieveLength, pow_add]
      ring
    _ ≤ 2 ^ (k - k / 3) * 2 ^ (k / 3) := Nat.mul_le_mul_right _ hpoly
    _ = 2 ^ k := by rw [← pow_add, add_comm, hsplit]

theorem two_pow_is_bound_of_large (k : ℕ) (hk : 23 ≤ k) :
    Erdos970.IsJacobsthalBound k (2 ^ k) := by
  apply (Erdos970Audit.bound_iff_function_le k _).mpr
  exact (function_le_partial_sieve k).trans (partial_length_le_two_pow k hk)

theorem function_le_two_pow_of_large (k : ℕ) (hk : 23 ≤ k) :
    Erdos970.jacobsthalFunction k ≤ 2 ^ k :=
  (function_le_partial_sieve k).trans (partial_length_le_two_pow k hk)

/-- For a finite set of primes bounded below by `B`, majorize reciprocal sum
    by a baseline `1/T` plus the excess from the finitely many primes ≤ `T`. -/
theorem reciprocal_majorant (R : Finset ℕ) (B T : ℕ) (hT : 0 < T)
    (hR : ∀ p ∈ R, p.Prime ∧ B ≤ p) :
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤ (R.card : ℚ) * (T : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE T).filter (fun p ↦ B ≤ p),
        ((p : ℚ)⁻¹ - (T : ℚ)⁻¹) := by
  classical
  let S : Finset ℕ := (Nat.primesLE T).filter (fun p ↦ B ≤ p)
  let V : Finset ℕ := R.filter (fun p ↦ p ≤ T)
  have hTQ : (0 : ℚ) < T := by exact_mod_cast hT
  have hpoint (p : ℕ) (hp : p ∈ R) :
      (p : ℚ)⁻¹ ≤ (T : ℚ)⁻¹ +
        if p ≤ T then ((p : ℚ)⁻¹ - (T : ℚ)⁻¹) else 0 := by
    by_cases hle : p ≤ T
    · simp [hle]
    · have hpPos : (0 : ℚ) < p := by exact_mod_cast (hR p hp).1.pos
      have hTp : (T : ℚ) ≤ p := by exact_mod_cast (by omega : T ≤ p)
      have hh : (p : ℚ)⁻¹ ≤ (T : ℚ)⁻¹ := (inv_le_inv₀ hpPos hTQ).mpr hTp
      simp only [if_neg hle, add_zero]
      exact hh
  have hsum := Finset.sum_le_sum hpoint
  have hsumEq : (∑ p ∈ R, ((T : ℚ)⁻¹ +
      if p ≤ T then ((p : ℚ)⁻¹ - (T : ℚ)⁻¹) else 0)) =
      (R.card : ℚ) * (T : ℚ)⁻¹ +
        ∑ p ∈ V, ((p : ℚ)⁻¹ - (T : ℚ)⁻¹) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsumEq] at hsum
  have hsubset : V ⊆ S := by
    intro p hp
    have hpR := (Finset.mem_filter.mp hp).1
    have hpT := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpT, (hR p hpR).1⟩, (hR p hpR).2⟩
  have hnonneg (p : ℕ) (hp : p ∈ S) :
      0 ≤ (p : ℚ)⁻¹ - (T : ℚ)⁻¹ := by
    have hpPrime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hpT := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
    have hpPos : (0 : ℚ) < p := by exact_mod_cast hpPrime.pos
    have hpTQ : (p : ℚ) ≤ T := by exact_mod_cast hpT
    exact sub_nonneg.mpr ((inv_le_inv₀ hTQ hpPos).mpr hpTQ)
  have hsmall := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p hp _ ↦ hnonneg p hp)
  dsimp only [S] at hsmall
  linarith


theorem numeric_7 :
    (7 : ℚ) * (23 : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE 23).filter (fun p ↦ 7 ≤ p),
        ((p : ℚ)⁻¹ - (23 : ℚ)⁻¹) ≤ 13 / 25 := by
  have hs : (Nat.primesLE 23).filter (fun p ↦ 7 ≤ p) = {7, 11, 13, 17, 19, 23} := by decide
  rw [hs]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem numeric_12 :
    (12 : ℚ) * (37 : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE 37).filter (fun p ↦ 7 ≤ p),
        ((p : ℚ)⁻¹ - (37 : ℚ)⁻¹) ≤ 2 / 3 := by
  have hs : (Nat.primesLE 37).filter (fun p ↦ 7 ≤ p) = {7, 11, 13, 17, 19, 23, 29, 31, 37} := by decide
  rw [hs]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem numeric_22 :
    (22 : ℚ) * (59 : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE 59).filter (fun p ↦ 7 ≤ p),
        ((p : ℚ)⁻¹ - (59 : ℚ)⁻¹) ≤ 4 / 5 := by
  have hs : (Nat.primesLE 59).filter (fun p ↦ 7 ≤ p) = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59} := by decide
  rw [hs]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem numeric_5_4 :
    (4 : ℚ) * (13 : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE 13).filter (fun p ↦ 5 ≤ p),
        ((p : ℚ)⁻¹ - (13 : ℚ)⁻¹) ≤ 13 / 25 := by
  have hs : (Nat.primesLE 13).filter (fun p ↦ 5 ≤ p) = {5, 7, 11, 13} := by decide
  rw [hs]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem numeric_5_5 :
    (5 : ℚ) * (17 : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE 17).filter (fun p ↦ 5 ≤ p),
        ((p : ℚ)⁻¹ - (17 : ℚ)⁻¹) ≤ 3 / 5 := by
  have hs : (Nat.primesLE 17).filter (fun p ↦ 5 ≤ p) = {5, 7, 11, 13, 17} := by decide
  rw [hs]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

theorem numeric_5_6 :
    (6 : ℚ) * (23 : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE 23).filter (fun p ↦ 5 ≤ p),
        ((p : ℚ)⁻¹ - (23 : ℚ)⁻¹) ≤ 2 / 3 := by
  have hs : (Nat.primesLE 23).filter (fun p ↦ 5 ≤ p) = {5, 7, 11, 13, 17, 19, 23} := by decide
  rw [hs]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- A checked finite numerical majorant bounds every eligible reciprocal sum. -/
theorem reciprocal_bound_of_table (R : Finset ℕ) (B T K : ℕ) (u : ℚ)
    (hT : 0 < T) (hR : ∀ p ∈ R, p.Prime ∧ B ≤ p) (hcard : R.card ≤ K)
    (htable : (K : ℚ) * (T : ℚ)⁻¹ +
      ∑ p ∈ (Nat.primesLE T).filter (fun p ↦ B ≤ p),
        ((p : ℚ)⁻¹ - (T : ℚ)⁻¹) ≤ u) :
    (∑ p ∈ R, (p : ℚ)⁻¹) ≤ u := by
  have hbase := reciprocal_majorant R B T hT hR
  have hcardQ : (R.card : ℚ) ≤ K := by exact_mod_cast hcard
  have hTQ : (0 : ℚ) ≤ (T : ℚ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hcardQ hTQ
  linarith


/-- Restriction of the uniform interval property to moduli not divisible by 2. -/
def OddModulusBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k → 2 ∉ n.primeFactors →
    ∀ a : ℕ, ∃ i : ℕ, i < m ∧ (a + i).Coprime n

lemma prime_ge_seven (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    7 ≤ p := by
  have h4 : p ≠ 4 := by intro h; subst p; norm_num at hp
  have h6 : p ≠ 6 := by intro h; subst p; norm_num at hp
  have hmin := hp.two_le
  omega

lemma interval_prime_cover (n a L : ℕ) (hn : 0 < n)
    (hno : ¬ ∃ i : ℕ, i < L ∧ (a + i).Coprime n) :
    ∀ x ∈ Ico a (a + L), ∃ p ∈ n.primeFactors, p ∣ x := by
  intro x hx
  have hxa := (Finset.mem_Ico.mp hx).1
  have hxlt := (Finset.mem_Ico.mp hx).2
  let i := x - a
  have heq : a + i = x := by dsimp [i]; omega
  have hi : i < L := by dsimp [i]; omega
  have hncp : ¬ x.Coprime n := by
    intro hc
    apply hno
    exact ⟨i, hi, heq ▸ hc⟩
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncp
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, ne_of_gt hn⟩, hpx⟩

/-- Oversieving by 3 and 5 handles odd moduli with 7 to 22 prime factors. -/
theorem odd_bound_7_to_22 (k : ℕ) (hk7 : 7 ≤ k) (hk22 : k ≤ 22) :
    OddModulusBound k (2 ^ k) := by
  classical
  intro n hn hcard h2 a
  by_contra hno
  let P : Finset ℕ := n.primeFactors
  let Q : Finset ℕ := {3, 5}
  let R : Finset ℕ := P \ Q
  have hQ : ∀ q ∈ Q, q.Prime := by
    intro q hq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  have hR : ∀ p ∈ R, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have hR7 : ∀ p ∈ R, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hPP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have hnQ : p ∉ Q := (Finset.mem_sdiff.mp hp).2
    have hp2 : p ≠ 2 := fun heq ↦ h2 (heq ▸ hPP)
    have hp3 : p ≠ 3 := by
      intro heq
      apply hnQ
      simp [Q, heq]
    have hp5 : p ≠ 5 := by
      intro heq
      apply hnQ
      simp [Q, heq]
    exact ⟨hR p hp, prime_ge_seven p (hR p hp) hp2 hp3 hp5⟩
  have hRcard : R.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hcard
  have hdisj : Disjoint Q R := Finset.disjoint_sdiff
  have cover : ∀ x ∈ Ico a (a + 2 ^ k),
      (∃ q ∈ Q, q ∣ x) ∨ (∃ p ∈ R, p ∣ x) := by
    intro x hx
    obtain ⟨p, hpP, hpx⟩ := interval_prime_cover n a (2 ^ k) hn hno x hx
    by_cases hpQ : p ∈ Q
    · exact Or.inl ⟨p, hpQ, hpx⟩
    · exact Or.inr ⟨p, Finset.mem_sdiff.mpr ⟨hpP, hpQ⟩, hpx⟩
  have hsieve := partial_sieve_cover Q R hQ hR hdisj a (2 ^ k) cover
  have hden : density Q = (8 / 15 : ℚ) := by norm_num [density, Q]
  have hqc : Q.card = 2 := by simp [Q]
  rw [hden, hqc] at hsieve
  have hcardQ : (R.card : ℚ) ≤ k := by exact_mod_cast hRcard
  have htarget : ((k : ℚ) + 1) * 4 ≤
      (2 : ℚ) ^ k * (8 / 15) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹) := by
    by_cases hk1 : k ≤ 7
    · have hrec : (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 13 / 25 :=
        reciprocal_bound_of_table R 7 23 7 (13 / 25) (by decide) hR7 (by omega) numeric_7
      have hnum : ((k : ℚ) + 1) * 4 ≤ (2 : ℚ) ^ k * (8 / 15) * (1 - 13 / 25) := by
        have : k = 7 := by omega
        subst k
        norm_num
      have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℚ) - 13 / 25 ≤
        1 - ∑ p ∈ R, (p : ℚ)⁻¹) (show (0 : ℚ) ≤ (2 : ℚ) ^ k * (8 / 15) by positivity)
      exact hnum.trans hmul
    · by_cases hk2 : k ≤ 8
      · have hrec : (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 2 / 3 :=
          reciprocal_bound_of_table R 7 37 12 (2 / 3) (by decide) hR7 (by omega) numeric_12
        have hnum : ((k : ℚ) + 1) * 4 ≤ (2 : ℚ) ^ k * (8 / 15) * (1 - 2 / 3) := by
          have hk8 : k = 8 := by omega
          subst k
          norm_num
        have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℚ) - 2 / 3 ≤
          1 - ∑ p ∈ R, (p : ℚ)⁻¹) (show (0 : ℚ) ≤ (2 : ℚ) ^ k * (8 / 15) by positivity)
        exact hnum.trans hmul
      · have hrec : (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 4 / 5 :=
          reciprocal_bound_of_table R 7 59 22 (4 / 5) (by decide) hR7 (by omega) numeric_22
        have hnum : ((k : ℚ) + 1) * 4 ≤ (2 : ℚ) ^ k * (8 / 15) * (1 - 4 / 5) := by
          interval_cases k <;> norm_num at *
        have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℚ) - 4 / 5 ≤
          1 - ∑ p ∈ R, (p : ℚ)⁻¹) (show (0 : ℚ) ≤ (2 : ℚ) ^ k * (8 / 15) by positivity)
        exact hnum.trans hmul
  push_cast at hsieve
  norm_num at hsieve
  nlinarith


lemma prime_ge_five (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    5 ≤ p := by
  have h4 : p ≠ 4 := by intro h; subst p; norm_num at hp
  have hmin := hp.two_le
  omega

/-- An odd modulus with 5 or 6 prime factors is handled by sieving at 3. -/
theorem odd_bound_5_to_6 (k : ℕ) (hk5 : 5 ≤ k) (hk6 : k ≤ 6) :
    OddModulusBound k (2 ^ k) := by
  classical
  intro n hn hcard h2 a
  by_contra hno
  let P : Finset ℕ := n.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hPcard : P.card ≤ k := hcard
  have hcover := interval_prime_cover n a (2 ^ k) hn hno
  by_cases h3 : 3 ∈ P
  · let Q : Finset ℕ := {3}
    let R : Finset ℕ := P.erase 3
    have hQ : ∀ p ∈ Q, p.Prime := by
      intro p hp
      simp only [Q, Finset.mem_singleton] at hp
      subst p
      decide
    have hR : ∀ p ∈ R, p.Prime := fun p hp ↦ hP p (Finset.mem_of_mem_erase hp)
    have hR5 : ∀ p ∈ R, p.Prime ∧ 5 ≤ p := by
      intro p hp
      have hpP : p ∈ P := Finset.mem_of_mem_erase hp
      have hp2 : p ≠ 2 := fun heq ↦ h2 (heq ▸ hpP)
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      exact ⟨hR p hp, prime_ge_five p (hR p hp) hp2 hp3⟩
    have hRcard : R.card + 1 ≤ k := by
      have hh : R.card + 1 = P.card := Finset.card_erase_add_one h3
      omega
    have hdisj : Disjoint Q R := by
      apply Finset.disjoint_left.mpr
      intro p hp hpr
      have hp3 : p = 3 := by simpa [Q] using hp
      have hpne : p ≠ 3 := (Finset.mem_erase.mp hpr).1
      exact hpne hp3
    have cover : ∀ x ∈ Ico a (a + 2 ^ k),
        (∃ q ∈ Q, q ∣ x) ∨ (∃ p ∈ R, p ∣ x) := by
      intro x hx
      obtain ⟨p, hpP, hpx⟩ := hcover x hx
      by_cases hp3 : p = 3
      · exact Or.inl ⟨p, by simp [Q, hp3], hpx⟩
      · exact Or.inr ⟨p, Finset.mem_erase.mpr ⟨hp3, hpP⟩, hpx⟩
    have hsieve := partial_sieve_cover Q R hQ hR hdisj a (2 ^ k) cover
    have hden : density Q = (2 / 3 : ℚ) := by norm_num [density, Q]
    have hqc : Q.card = 1 := by simp [Q]
    rw [hden, hqc] at hsieve
    have hcardQ : (R.card : ℚ) + 1 ≤ k := by exact_mod_cast hRcard
    have htarget : (k : ℚ) * 2 ≤
        (2 : ℚ) ^ k * (2 / 3) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹) := by
      by_cases hk : k = 5
      · subst k
        have hrec : (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 13 / 25 :=
          reciprocal_bound_of_table R 5 13 4 (13 / 25) (by decide) hR5 (by omega) numeric_5_4
        have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℚ) - 13 / 25 ≤
          1 - ∑ p ∈ R, (p : ℚ)⁻¹) (show (0 : ℚ) ≤ (2 : ℚ) ^ 5 * (2 / 3) by positivity)
        norm_num at hmul ⊢
        linarith
      · have hk' : k = 6 := by omega
        subst k
        have hrec : (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 3 / 5 :=
          reciprocal_bound_of_table R 5 17 5 (3 / 5) (by decide) hR5 (by omega) numeric_5_5
        have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℚ) - 3 / 5 ≤
          1 - ∑ p ∈ R, (p : ℚ)⁻¹) (show (0 : ℚ) ≤ (2 : ℚ) ^ 6 * (2 / 3) by positivity)
        norm_num at hmul ⊢
        linarith
    push_cast at hsieve
    norm_num at hsieve
    nlinarith
  · let Q : Finset ℕ := ∅
    let R : Finset ℕ := P
    have hR5 : ∀ p ∈ R, p.Prime ∧ 5 ≤ p := by
      intro p hp
      have hp2 : p ≠ 2 := fun heq ↦ h2 (heq ▸ hp)
      have hp3 : p ≠ 3 := fun heq ↦ h3 (heq ▸ hp)
      exact ⟨hP p hp, prime_ge_five p (hP p hp) hp2 hp3⟩
    have cover : ∀ x ∈ Ico a (a + 2 ^ k),
        (∃ q ∈ Q, q ∣ x) ∨ (∃ p ∈ R, p ∣ x) := by
      intro x hx
      exact Or.inr (hcover x hx)
    have hsieve := partial_sieve_cover Q R (by simp [Q]) hP (by simp [Q]) a (2 ^ k) cover
    have hRcard : R.card ≤ k := hPcard
    have hrec : (∑ p ∈ R, (p : ℚ)⁻¹) ≤ 2 / 3 :=
      reciprocal_bound_of_table R 5 23 6 (2 / 3) (by decide) hR5 (by omega) numeric_5_6
    have hcardQ : (R.card : ℚ) ≤ k := by exact_mod_cast hcard
    have hnum : ((k : ℚ) + 1) ≤ (2 : ℚ) ^ k * (1 - 2 / 3) := by
      interval_cases k <;> norm_num at *
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (1 : ℚ) - 2 / 3 ≤
      1 - ∑ p ∈ R, (p : ℚ)⁻¹) (show (0 : ℚ) ≤ (2 : ℚ) ^ k by positivity)
    simp only [Q, density, Finset.prod_empty, Finset.card_empty, pow_zero, mul_one] at hsieve
    push_cast at hsieve
    nlinarith


/-- At most `c` multiples of `d` appear when the interval length is ≤ `c*d`. -/
lemma count_multiples_le (a L d c : ℕ) (hd : 0 < d) (hsize : L ≤ c * d) :
    ((Ico a (a + L)).filter (fun x ↦ d ∣ x)).card ≤ c := by
  have hdis := count_dvd_discrepancy a L d hd
  have hupper := (abs_lt.mp hdis).2
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hsizeQ : (L : ℚ) ≤ (c : ℚ) * d := by exact_mod_cast hsize
  have hdiv : (L : ℚ) / d ≤ c := (div_le_iff₀ hdQ).mpr hsizeQ
  have hq : (((Ico a (a + L)).filter (fun x ↦ d ∣ x)).card : ℚ) < (c : ℚ) + 1 := by
    linarith
  have hn : ((Ico a (a + L)).filter (fun x ↦ d ∣ x)).card < c + 1 := by exact_mod_cast hq
  omega

/-- Baseline cost plus three exceptional prime costs. -/
lemma exceptional_weight_sum (P : Finset ℕ) (b e3 e5 e7 : ℕ) :
    (∑ p ∈ P, (b + (if p = 3 then e3 else 0) +
      (if p = 5 then e5 else 0) + (if p = 7 then e7 else 0))) ≤
      P.card * b + e3 + e5 + e7 := by
  classical
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
  simp only [Nat.cast_id]
  have h3 : (if 3 ∈ P then e3 else 0) ≤ e3 := by split_ifs <;> omega
  have h5 : (if 5 ∈ P then e5 else 0) ≤ e5 := by split_ifs <;> omega
  have h7 : (if 7 ∈ P then e7 else 0) ≤ e7 := by split_ifs <;> omega
  omega

lemma prime_ge_eight (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) : 8 ≤ p := by
  have h4 : p ≠ 4 := by intro h; subst p; norm_num at hp
  have h6 : p ≠ 6 := by intro h; subst p; norm_num at hp
  have hmin := hp.two_le
  omega

lemma cover_card_le_sum (P : Finset ℕ) (a L : ℕ)
    (cover : ∀ x ∈ Ico a (a + L), ∃ p ∈ P, p ∣ x) :
    L ≤ ∑ p ∈ P, ((Ico a (a + L)).filter (fun x ↦ p ∣ x)).card := by
  classical
  have hsub : Ico a (a + L) ⊆ P.biUnion (fun p ↦ (Ico a (a + L)).filter (fun x ↦ p ∣ x)) := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hx, hpx⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simpa [Nat.card_Ico] using hcard

/-- Direct count for at most three odd prime factors in eight positions. -/
theorem odd_bound_three : OddModulusBound 3 8 := by
  classical
  intro n hn hcard h2 a
  by_contra hno
  let P := n.primeFactors
  have hPcard : P.card ≤ 3 := hcard
  have hcover := interval_prime_cover n a 8 hn hno
  have hlower := cover_card_le_sum P a 8 hcover
  let weight (p : ℕ) := 1 + (if p = 3 then 2 else 0) +
    (if p = 5 then 1 else 0) + (if p = 7 then 1 else 0)
  have hpoint (p : ℕ) (hp : p ∈ P) :
      ((Ico a (a + 8)).filter (fun x ↦ p ∣ x)).card ≤ weight p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun hh ↦ h2 (hh ▸ hp)
    by_cases hp3 : p = 3
    · subst p
      simpa [weight] using count_multiples_le a 8 3 3 (by decide) (by decide)
    · by_cases hp5 : p = 5
      · subst p
        simpa [weight] using count_multiples_le a 8 5 2 (by decide) (by decide)
      · by_cases hp7 : p = 7
        · subst p
          simpa [weight] using count_multiples_le a 8 7 2 (by decide) (by decide)
        · have hp8 := prime_ge_eight p hprime hp2 hp3 hp5 hp7
          have hh := count_multiples_le a 8 p 1 hprime.pos (by omega)
          simpa [weight, hp3, hp5, hp7] using hh
  have hupp := Finset.sum_le_sum hpoint
  have hw := exceptional_weight_sum P 1 2 1 1
  change (∑ p ∈ P, weight p) ≤ P.card * 1 + 2 + 1 + 1 at hw
  omega

/-- Direct count for at most four odd prime factors in sixteen positions. -/
theorem odd_bound_four : OddModulusBound 4 16 := by
  classical
  intro n hn hcard h2 a
  by_contra hno
  let P := n.primeFactors
  have hPcard : P.card ≤ 4 := hcard
  have hcover := interval_prime_cover n a 16 hn hno
  have hlower := cover_card_le_sum P a 16 hcover
  let weight (p : ℕ) := 2 + (if p = 3 then 4 else 0) +
    (if p = 5 then 2 else 0) + (if p = 7 then 1 else 0)
  have hpoint (p : ℕ) (hp : p ∈ P) :
      ((Ico a (a + 16)).filter (fun x ↦ p ∣ x)).card ≤ weight p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun hh ↦ h2 (hh ▸ hp)
    by_cases hp3 : p = 3
    · subst p
      simpa [weight] using count_multiples_le a 16 3 6 (by decide) (by decide)
    · by_cases hp5 : p = 5
      · subst p
        simpa [weight] using count_multiples_le a 16 5 4 (by decide) (by decide)
      · by_cases hp7 : p = 7
        · subst p
          simpa [weight] using count_multiples_le a 16 7 3 (by decide) (by decide)
        · have hp8 := prime_ge_eight p hprime hp2 hp3 hp5 hp7
          have hh := count_multiples_le a 16 p 2 hprime.pos (by omega)
          simpa [weight, hp3, hp5, hp7] using hh
  have hupp := Finset.sum_le_sum hpoint
  have hw := exceptional_weight_sum P 2 4 2 1
  change (∑ p ∈ P, weight p) ≤ P.card * 2 + 4 + 2 + 1 at hw
  omega


/-- The `2^k` length holds for every odd modulus. -/
theorem odd_bound_all (k : ℕ) : OddModulusBound k (2 ^ k) := by
  by_cases hlarge : 23 ≤ k
  · intro n hn hcard h2 a
    exact (int_iff_nat_starts k (2 ^ k)).mp (two_pow_is_bound_of_large k hlarge) n hn hcard a
  · by_cases h7 : 7 ≤ k
    · exact odd_bound_7_to_22 k h7 (by omega)
    · by_cases h5 : 5 ≤ k
      · exact odd_bound_5_to_6 k h5 (by omega)
      · by_cases h3 : k = 3
        · subst k
          simpa using odd_bound_three
        · by_cases h4 : k = 4
          · subst k
            simpa using odd_bound_four
          · have hk2 : k ≤ 2 := by omega
            have hsmall : jacobsthalFunction k ≤ 2 ^ k := by
              interval_cases k <;> norm_num [function_zero, function_one, function_two]
            intro n hn hcard h2 a
            exact (int_iff_nat_starts k (2 ^ k)).mp ((bound_iff_function_le k _).mpr hsmall)
              n hn hcard a

/-- Adding the prime 2 to a set of odd prime factors at most doubles a
    uniform bound. This is a special parity identity, not the false general
    fixed-modulus recurrence. -/
theorem even_modulus_double (j m n a : ℕ) (hm : IsJacobsthalBound j m)
    (hn : 0 < n) (hcard : n.primeFactors.card ≤ j + 1)
    (h2 : 2 ∈ n.primeFactors) :
    ∃ i : ℕ, i < 2 * m ∧ (a + i).Coprime n := by
  classical
  let Q := n.primeFactors.erase 2
  let d := subproduct Q
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  have hdpos : 0 < d := subproduct_pos hQ
  have hdfactors : d.primeFactors = Q := Nat.primeFactors_prod hQ
  have hdcard : d.primeFactors.card ≤ j := by
    rw [hdfactors]
    have hh : Q.card + 1 = n.primeFactors.card := Finset.card_erase_add_one h2
    omega
  have hdcop : d.Coprime 2 := by
    dsimp [d, subproduct]
    apply Nat.Coprime.prod_left
    intro q hq
    apply (Nat.coprime_primes (hQ q hq) Nat.prime_two).mpr
    exact (Finset.mem_erase.mp hq).1
  have hdodd : Odd d := Nat.coprime_two_right.mp hdcop
  let e := if Odd a then 0 else 1
  have he : e ≤ 1 := by dsimp [e]; split_ifs <;> omega
  let b := a + e
  have hbodd : Odd b := by
    by_cases ha : Odd a
    · simp [b, e, ha]
    · simpa [b, e, ha] using (Nat.odd_add_one.mpr ha)
  let z := (b + d) / 2
  have hz : 2 * z = b + d := by
    exact Nat.two_mul_div_two_of_even (hbodd.add_odd hdodd)
  obtain ⟨t, ht, hzt⟩ := (int_iff_nat_starts j m).mp hm d hdpos hdcard z
  have h2d : Nat.Coprime 2 d := hdcop.symm
  have hprod : (2 * (z + t)).Coprime d := h2d.mul_left hzt
  have hvalue : 2 * (z + t) = (b + 2 * t) + d := by omega
  rw [hvalue] at hprod
  have hcd : (b + 2 * t).Coprime d := Nat.coprime_add_self_left.mp hprod
  have hxodd : Odd (b + 2 * t) := by
    have hbmod := Nat.odd_iff.mp hbodd
    apply Nat.odd_iff.mpr
    omega
  have hcopn : (b + 2 * t).Coprime n := by
    apply (coprime_iff_avoids_prime_factors _ n (ne_of_gt hn)).mpr
    intro p hp
    by_cases hp2 : p = 2
    · subst p
      exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_right.mpr hxodd).symm
    · have hpQ : p ∈ Q := Finset.mem_erase.mpr ⟨hp2, hp⟩
      have hpd : p ∈ d.primeFactors := by rw [hdfactors]; exact hpQ
      exact (coprime_iff_avoids_prime_factors _ d (ne_of_gt hdpos)).mp hcd p hpd
  refine ⟨e + 2 * t, by omega, ?_⟩
  simpa [b, Nat.add_assoc] using hcopn

/-- Kanold's classical bound: every interval of length `2^k` contains an
    integer coprime to any positive modulus with at most `k` prime factors. -/
theorem kanold_is_bound (k : ℕ) : IsJacobsthalBound k (2 ^ k) := by
  induction k with
  | zero =>
    apply (int_iff_nat_starts 0 (2 ^ 0)).mpr
    intro n hn hcard a
    exact odd_bound_all 0 n hn hcard (by
      intro h2
      have hh := Finset.card_pos.mpr ⟨2, h2⟩
      omega) a
  | succ k ih =>
    apply (int_iff_nat_starts (k + 1) (2 ^ (k + 1))).mpr
    intro n hn hcard a
    by_cases h2 : 2 ∈ n.primeFactors
    · have hh := even_modulus_double k (2 ^ k) n a ih hn hcard h2
      simpa only [pow_succ, mul_comm] using hh
    · exact odd_bound_all (k + 1) n hn hcard h2 a

/-- Kanold's classical exponential upper bound for the specification. -/
theorem jacobsthalFunction_le_two_pow (k : ℕ) :
    jacobsthalFunction k ≤ 2 ^ k :=
  Nat.sInf_le (kanold_is_bound k)

/-- Combining the classical and the sharper partial-sieve estimates. -/
theorem jacobsthalFunction_le_min (k : ℕ) :
    jacobsthalFunction k ≤ min (2 ^ k) (partialSieveLength k) :=
  le_min (jacobsthalFunction_le_two_pow k) (function_le_partial_sieve k)

/-- The minimum of the two explicit lengths is itself an interval bound. -/
theorem min_is_bound (k : ℕ) : IsJacobsthalBound k (min (2 ^ k) (partialSieveLength k)) :=
  (bound_iff_function_le k _).mpr (jacobsthalFunction_le_min k)

#print axioms count_dvd_discrepancy
#print axioms partial_sieve_cover
#print axioms partial_sieve_is_bound
#print axioms function_le_partial_sieve
#print axioms two_pow_is_bound_of_large
#print axioms odd_bound_all
#print axioms even_modulus_double
#print axioms kanold_is_bound
#print axioms jacobsthalFunction_le_two_pow
#print axioms jacobsthalFunction_le_min
#print axioms min_is_bound
#print axioms numeric_22
#print axioms primorial_is_bound
#print axioms function_le_primorial
#print axioms no_fixed_modulus_doubling
#print axioms modulusJacobsthal_5005
#print axioms modulusJacobsthal_15015_ge_eleven
#print axioms not_bound_15015_ten

end Erdos970Kanold
