import Mathlib
import Submission.VerifiedBounds

/-!
# Stronger elementary lower benchmark for normalized prime gaps

This self-contained project-compatible module combines the independently
checked finite CRT cover and theta argument.  It imports the exact specification
only through `Submission.VerifiedBounds`, and does not use either admitted target
proof.  Its main unconditional result gives cofinal normalized gaps above every
fixed `B < 2`. This module does not prove unboundedness or the 0 limit;
the later `Submission.Westzynthius` module establishes unboundedness.
The original independently developed sources are `Erdos5_CoverReduction.lean`,
`Erdos5_DoubleCover.lean`, and `Erdos5_ThetaCover.lean` under `/workspace`.
Internal namespaces are renamed to coexist with those independent modules.
-/

/-
# A CRT covering reduction for large normalized prime gaps

The finite CRT and consecutive-prime steps below are unconditional. Their
final implications take explicitly named covering propositions as hypotheses.
This section supplies the reductions; the later `Submission.Westzynthius`
sieve construction proves the covering propositions.

For the classical construction see Ford, Green, Konyagin, Maynard and Tao,
*Long gaps between primes*, Definition 2.1 and Lemma 2.2 (the corresponding
source in the local corpus is `/corpus/src/1412.5029/1412.5029.tex`).
-/

open Filter Finset Real
open scoped Topology Function

namespace Erdos5ProjectCoverReduction

/-- A choice of one congruence class for every prime up to `y` covers the
positive offsets through `H`.  The class of `i` for prime `p` is written
`-a p (mod p)`; the displayed divisibility avoids subtraction. -/
def PrimeCover (y H : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ i : ℕ, 1 ≤ i → i ≤ H →
    ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p ∣ a p + i

/-- Increasing the cutoff or shortening the interval preserves a cover. -/
theorem primeCover_mono {y y' H H' : ℕ} (hy : y ≤ y') (hH : H' ≤ H)
    (hcover : PrimeCover y H) : PrimeCover y' H' := by
  obtain ⟨a, ha⟩ := hcover
  refine ⟨a, ?_⟩
  intro i hi hi'
  obtain ⟨p, hp, hpy, hd⟩ := ha i hi (hi'.trans hH)
  exact ⟨p, hp, hpy.trans hy, hd⟩

/-- The final finite stage of an Erdős--Rankin cover: if all surviving
points lie in `S` and there are at least `S.card` unused primes in `T`, one
can assign a different unused prime to each survivor.  This lemma proves no
estimate on the number of survivors. -/
theorem finish_cover_by_unused_primes (y H : ℕ) (a : ℕ → ℕ)
    (S T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ y)
    (hres : ∀ i : ℕ, 1 ≤ i → i ≤ H →
      i ∈ S ∨ ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p ∉ T ∧ p ∣ a p + i)
    (hcard : S.card ≤ T.card) : PrimeCover y H := by
  classical
  have hcard' : Fintype.card ↥S ≤ Fintype.card ↥T := by simpa using hcard
  obtain ⟨f : ↥S ↪ ↥T⟩ := Function.Embedding.nonempty_of_card_le hcard'
  let b : ℕ → ℕ := fun p =>
    if h : ∃ i : ↥S, (f i : ℕ) = p then
      (p - 1) * ((Classical.choose h : ↥S) : ℕ)
    else a p
  refine ⟨b, ?_⟩
  intro i hi hHi
  rcases hres i hi hHi with hiS | ⟨p, hp, hpy, hpT, hd⟩
  · let si : ↥S := ⟨i, hiS⟩
    let p : ℕ := f si
    have hpT : p ∈ T := (f si).property
    have ⟨hp, hpy⟩ := hT p hpT
    have hex : ∃ j : ↥S, (f j : ℕ) = p := ⟨si, rfl⟩
    have heq : Classical.choose hex = si := by
      apply f.injective
      apply Subtype.ext
      exact Classical.choose_spec hex
    have hb : b p = (p - 1) * i := by
      dsimp [b]
      rw [dif_pos hex, heq]
    have hmul : (p - 1) * i + i = p * i := by
      calc
        _ = ((p - 1) + 1) * i := by simp [Nat.add_mul]
        _ = p * i := by rw [Nat.sub_add_cancel hp.one_le]
    refine ⟨p, hp, hpy, ?_⟩
    rw [hb, hmul]
    exact dvd_mul_right p i
  · have hnot : ¬ ∃ j : ↥S, (f j : ℕ) = p := by
      rintro ⟨j, hj⟩
      apply hpT
      simpa only [hj] using (f j).property
    have hb : b p = a p := by
      dsimp only [b]
      rw [dif_neg hnot]
    exact ⟨p, hp, hpy, by simpa only [hb] using hd⟩

/-- The elementary factorial-type cover is linear, not superlinear. -/
theorem factorial_prime_cover (y : ℕ) : PrimeCover y (y - 1) := by
  refine ⟨fun _ => 1, ?_⟩
  intro i hi hiy
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show i + 1 ≠ 1 by omega)
  have hp_le : p ≤ i + 1 := Nat.le_of_dvd (by omega) hd
  have hi_le : i + 1 ≤ y := by omega
  exact ⟨p, hp, hp_le.trans hi_le, by simpa [Nat.add_comm] using hd⟩

/-- CRT translates the selected residue classes into an actual interval of
non-coprime residues of the primorial, with a controlled positive anchor. -/
theorem cover_yields_primorial_wheel_interval {y H : ℕ} (hcover : PrimeCover y H) :
    ∃ A : ℕ, primorial y ≤ A ∧ A < 2 * primorial y ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ H → ¬ (A + i).Coprime (primorial y) := by
  classical
  obtain ⟨a, ha⟩ := hcover
  let s : Finset ℕ := Nat.primesLE y
  have hnonzero : ∀ p ∈ s, (id p) ≠ 0 := by
    intro p hp
    exact (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpair : Set.Pairwise (↑s : Set ℕ) (Nat.Coprime on id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).2 hpq
  let r := Nat.chineseRemainderOfFinset a id s hnonzero hpair
  have hrlt : (r : ℕ) < primorial y := by
    have h := Nat.chineseRemainderOfFinset_lt_prod a id hnonzero hpair
    simpa [r, s, primorial_eq_prod_primesLE] using h
  let A : ℕ := primorial y + r
  have hAmod (p : ℕ) (hp : p.Prime) (hpy : p ≤ y) : A ≡ a p [MOD p] := by
    have hpP : p ∣ primorial y := hp.dvd_primorial_iff.2 hpy
    have h₁ : A ≡ (r : ℕ) [MOD p] := by
      simpa [A] using hpP.modEq_zero_nat.add (Nat.ModEq.refl (r : ℕ))
    have h₂ : (r : ℕ) ≡ a p [MOD p] := by
      exact r.property p (Nat.mem_primesLE.2 ⟨hpy, hp⟩)
    exact h₁.trans h₂
  refine ⟨A, by dsimp [A]; omega, by dsimp [A]; omega, ?_⟩
  intro i hi hHi
  obtain ⟨p, hp, hpy, hd⟩ := ha i hi hHi
  have hd' : p ∣ A + i := Nat.modEq_zero_iff_dvd.1
    (((hAmod p hp hpy).add_right i).trans hd.modEq_zero_nat)
  exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hd', hp.dvd_primorial_iff.2 hpy⟩

/-- The prime-residue covering problem is exactly the existence of a
primorial-wheel interval; no connection with primality has yet been used. -/
theorem primeCover_iff_primorial_wheel (y H : ℕ) :
    PrimeCover y H ↔
      ∃ A : ℕ, primorial y ≤ A ∧ A < 2 * primorial y ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ H → ¬ (A + i).Coprime (primorial y) := by
  constructor
  · exact cover_yields_primorial_wheel_interval
  · rintro ⟨A, _, _, hvoid⟩
    refine ⟨fun _ => A, ?_⟩
    intro i hi hHi
    obtain ⟨p, hp, hd, hdP⟩ := Nat.Prime.not_coprime_iff_dvd.1 (hvoid i hi hHi)
    exact ⟨p, hp, hp.dvd_primorial_iff.1 hdP, hd⟩

/-- A covering yields a composite interval immediately after an anchor in
`[primorial y, 2 * primorial y)`.  No primality of either endpoint is assumed. -/
theorem cover_yields_composite_interval {y H : ℕ} (hcover : PrimeCover y H) :
    ∃ A : ℕ, primorial y ≤ A ∧ A < 2 * primorial y ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ H → ¬ (A + i).Prime := by
  obtain ⟨A, hPA, hAbound, hvoid⟩ := cover_yields_primorial_wheel_interval hcover
  refine ⟨A, hPA, hAbound, ?_⟩
  intro i hi hHi
  obtain ⟨p, hp, hd, hdP⟩ := Nat.Prime.not_coprime_iff_dvd.1 (hvoid i hi hHi)
  have hpy : p ≤ y := hp.dvd_primorial_iff.1 hdP
  have hp_lt : p < A + i := by
    have hP := le_primorial_self (n := y)
    omega
  exact Nat.not_prime_of_dvd_of_lt hd hp.two_le hp_lt

/-- A finite prime cover yields an actual consecutive-prime gap, with its
left prime and index controlled by the primorial. -/
theorem cover_yields_consecutive_gap {N y H : ℕ}
    (hN : Nat.nth Nat.Prime N ≤ primorial y) (hcover : PrimeCover y H) :
    ∃ n : ℕ, N ≤ n ∧ Nat.nth Nat.Prime n < 2 * primorial y ∧
      H + 1 ≤ primeGap n := by
  obtain ⟨A, hPA, hAbound, hcomposite⟩ := cover_yields_composite_interval hcover
  let k : ℕ := Nat.count Nat.Prime (A + 1)
  have hNk : N < k := by
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
    change Nat.nth Nat.Prime N < A + 1
    omega
  have hk : 0 < k := by omega
  have hprev : Nat.nth Nat.Prime (k - 1) ≤ A := by
    have h := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := A + 1)
      (show k - 1 < Nat.count Nat.Prime (A + 1) by change k - 1 < k; omega)
    omega
  have hnext : A + 1 ≤ Nat.nth Nat.Prime k :=
    Nat.le_nth_count Nat.infinite_setOfPred_prime (A + 1)
  have hnext_far : A + H + 1 ≤ Nat.nth Nat.Prime k := by
    by_contra h
    let i : ℕ := Nat.nth Nat.Prime k - A
    have hi : 1 ≤ i := by dsimp [i]; omega
    have hHi : i ≤ H := by dsimp [i]; omega
    have heq : A + i = Nat.nth Nat.Prime k := by dsimp [i]; omega
    exact hcomposite i hi hHi (heq ▸ Nat.prime_nth_prime k)
  refine ⟨k - 1, by omega, lt_of_le_of_lt hprev hAbound, ?_⟩
  dsimp [primeGap]
  have hks : k - 1 + 1 = k := by omega
  rw [hks]
  omega

/-- Quantitative form of the CRT implication.  The factor `log 4` comes
from the elementary estimate `primorial y ≤ 4^y`, rather than the prime
number theorem. -/
theorem cover_yields_normalized_gap {N y H : ℕ} (hN2 : 2 ≤ N)
    (hN : Nat.nth Nat.Prime N ≤ primorial y) (hcover : PrimeCover y H) :
    ∃ n : ℕ, N ≤ n ∧
      (H : ℝ) / (((y : ℝ) + 1) * Real.log 4) <
        (primeGap n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨n, hnN, hpbound, hgap⟩ := cover_yields_consecutive_gap hN hcover
  have hn2 : 2 ≤ n := hN2.trans hnN
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1R
  have hnum : (H : ℝ) < primeGap n := by
    exact_mod_cast (show H < primeGap n by omega)
  have hnprime : n ≤ Nat.nth Nat.Prime n := by
    have h := Nat.add_two_le_nth_prime n
    omega
  have hnupper : n ≤ 2 * 4 ^ y :=
    hnprime.trans (hpbound.le.trans (Nat.mul_le_mul_left 2 (primorial_le_four_pow y)))
  have hnupperR : (n : ℝ) ≤ 2 * (4 : ℝ) ^ y := by exact_mod_cast hnupper
  have hlog2_le_log4 : Real.log (2 : ℝ) ≤ Real.log 4 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlogupper : Real.log (n : ℝ) ≤ ((y : ℝ) + 1) * Real.log 4 := by
    calc
      _ ≤ Real.log (2 * (4 : ℝ) ^ y) := Real.log_le_log hnR hnupperR
      _ = Real.log 2 + (y : ℝ) * Real.log 4 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ _ := by nlinarith
  have hweak : (H : ℝ) / (((y : ℝ) + 1) * Real.log 4) ≤
      (H : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogn hlogupper
  exact ⟨n, hnN, hweak.trans_lt (div_lt_div_of_pos_right hnum hlogn)⟩

/-- The covering input: for every integer `K`, there are arbitrarily large
prime cutoffs `y` admitting a cover of `[1,K(y+1)]`. The later sieve
construction proves this proposition separately from the CRT reduction. -/
def SuperlinearPrimeCovers : Prop :=
  ∀ K Y : ℕ, ∃ y : ℕ, Y ≤ y ∧ PrimeCover y (K * (y + 1))

/-- Existence of covers of arbitrarily large multiples of the cutoff;
no cofinality condition is imposed in the definition. This is equivalent to
`SuperlinearPrimeCovers` by the next theorem. -/
def UnboundedCoverMultiples : Prop :=
  ∀ K : ℕ, ∃ y : ℕ, PrimeCover y (K * (y + 1))

/-- Large covering multiples automatically suffice at arbitrarily large
cutoffs: enlarge a small cutoff and ask initially for a larger multiple. -/
theorem unbounded_covers_iff_superlinear :
    UnboundedCoverMultiples ↔ SuperlinearPrimeCovers := by
  constructor
  · intro h K Y
    obtain ⟨y, hy⟩ := h (K * (Y + 1))
    have hfac : max Y y + 1 ≤ (Y + 1) * (y + 1) := by
      rw [← max_add_add_right]
      exact max_le (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.le_mul_of_pos_left _ (by omega))
    have hlen : K * (max Y y + 1) ≤ (K * (Y + 1)) * (y + 1) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left K hfac
    exact ⟨max Y y, le_max_left _ _, primeCover_mono (le_max_right _ _) hlen hy⟩
  · intro h K
    obtain ⟨y, _, hy⟩ := h K 0
    exact ⟨y, hy⟩

/-- The explicitly assumed superlinear covering input implies cofinal
unboundedness of normalized consecutive-prime gaps. This reduction is
conditional; the later sieve construction supplies the premise. -/
theorem superlinear_covers_imply_unbounded (hcover : SuperlinearPrimeCovers) :
    ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      B < (primeGap n : ℝ) / Real.log (n : ℝ) := by
  intro B N
  let B' : ℝ := max B 0
  have hB : B ≤ B' := le_max_left _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (B' * Real.log 4)
  let N' : ℕ := max N 2
  have hN2 : 2 ≤ N' := le_max_right _ _
  obtain ⟨y, hy, hycover⟩ := hcover K (Nat.nth Nat.Prime N')
  have hN : Nat.nth Nat.Prime N' ≤ primorial y := hy.trans le_primorial_self
  obtain ⟨n, hnN, hgap⟩ := cover_yields_normalized_gap hN2 hN hycover
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hypos : 0 < (y : ℝ) + 1 := by positivity
  have hratio : ((K * (y + 1) : ℕ) : ℝ) /
      (((y : ℝ) + 1) * Real.log 4) = (K : ℝ) / Real.log 4 := by
    push_cast
    field_simp
  rw [hratio] at hgap
  have hKratio : B' < (K : ℝ) / Real.log 4 := (lt_div_iff₀ hlog4).2 hK
  exact ⟨n, (le_max_left _ _).trans hnN, (hB.trans_lt hKratio).trans hgap⟩

/-- The same conditional implication with the weaker-looking, equivalent
non-cofinal covering hypothesis. -/
theorem unbounded_cover_multiples_imply_unbounded (hcover : UnboundedCoverMultiples) :
    ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      B < (primeGap n : ℝ) / Real.log (n : ℝ) :=
  superlinear_covers_imply_unbounded (unbounded_covers_iff_superlinear.1 hcover)

#print axioms primeCover_mono
#print axioms finish_cover_by_unused_primes
#print axioms factorial_prime_cover
#print axioms cover_yields_primorial_wheel_interval
#print axioms primeCover_iff_primorial_wheel
#print axioms cover_yields_composite_interval
#print axioms cover_yields_consecutive_gap
#print axioms cover_yields_normalized_gap
#print axioms unbounded_covers_iff_superlinear
#print axioms superlinear_covers_imply_unbounded
#print axioms unbounded_cover_multiples_imply_unbounded

end Erdos5ProjectCoverReduction


/-
# An elementary two-prime primorial cover

This file is independent of `Submission` and assumes no prime-gap theorem.
Two reserved primes cover the offsets adjacent to the centre, while smaller
prime divisors cover the rest.  This is a finite construction, not the
superlinear cover required for Westzynthius.
-/

open Filter Finset Real Set
open scoped Topology Asymptotics

namespace Erdos5ProjectDoubleCover

open Erdos5ProjectCoverReduction
open Erdos5BoundsLower

/-- Given two primes `3 ≤ r < q`, residue classes modulo primes up to `q`
cover the `2r-1` offsets centred at `r`. -/
theorem double_prime_cover {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hr3 : 3 ≤ r) (hrq : r < q) : PrimeCover q (2 * r - 1) := by
  let a : ℕ → ℕ := fun p =>
    if p = r then 1 else if p = q then (p - 1) * (r + 1) else (p - 1) * r
  have hcenter (p : ℕ) (hp : p.Prime) (hpr : p ≠ r) (hpq : p ≠ q) :
      p ∣ a p + r := by
    have heq : (p - 1) * r + r = p * r := by
      calc
        _ = ((p - 1) + 1) * r := by simp [Nat.add_mul]
        _ = p * r := by rw [Nat.sub_add_cancel hp.one_le]
    simp only [a, if_neg hpr, if_neg hpq, heq]
    exact dvd_mul_right p r
  refine ⟨a, ?_⟩
  intro i hi hI
  by_cases hcenter_i : i = r
  · subst i
    have h2r : 2 < r := by omega
    have h2q : 2 < q := by omega
    exact ⟨2, Nat.prime_two, by omega, hcenter 2 Nat.prime_two (by omega) (by omega)⟩
  by_cases hleft_one : i + 1 = r
  · refine ⟨r, hr, hrq.le, ?_⟩
    have heq : 1 + i = r := by omega
    simp only [a, if_pos rfl, heq, dvd_refl]
  by_cases hright_one : i = r + 1
  · subst i
    refine ⟨q, hq, le_rfl, ?_⟩
    have hqr : q ≠ r := by omega
    have heq : (q - 1) * (r + 1) + (r + 1) = q * (r + 1) := by
      calc
        _ = ((q - 1) + 1) * (r + 1) := by simp [Nat.add_mul]
        _ = q * (r + 1) := by rw [Nat.sub_add_cancel hq.one_le]
    simpa only [a, if_neg hqr, ↓reduceIte, heq] using dvd_mul_right q (r + 1)
  by_cases hil : i < r
  · have hd2 : 2 ≤ r - i := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show r - i ≠ 1 by omega)
    have hpd_le : p ≤ r - i := Nat.le_of_dvd (by omega) hpd
    have hpr : p < r := by omega
    have hpq : p < q := hpr.trans hrq
    have hmod : i ≡ r [MOD p] := (Nat.modEq_iff_dvd' hil.le).2 hpd
    have hdiv : p ∣ a p + i := Nat.modEq_zero_iff_dvd.1
      ((hmod.add_left (a p)).trans (hcenter p hp (by omega) (by omega)).modEq_zero_nat)
    exact ⟨p, hp, hpq.le, hdiv⟩
  · have hir : r ≤ i := le_of_not_gt hil
    have hd2 : 2 ≤ i - r := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show i - r ≠ 1 by omega)
    have hpd_le : p ≤ i - r := Nat.le_of_dvd (by omega) hpd
    have hpr : p < r := by omega
    have hpq : p < q := hpr.trans hrq
    have hmod : i ≡ r [MOD p] := ((Nat.modEq_iff_dvd' hir).2 hpd).symm
    have hdiv : p ∣ a p + i := Nat.modEq_zero_iff_dvd.1
      ((hmod.add_left (a p)).trans (hcenter p hp (by omega) (by omega)).modEq_zero_nat)
    exact ⟨p, hp, hpq.le, hdiv⟩

/-- Arbitrarily late consecutive primes have arbitrarily small relative
separation.  This uses the already proved cofinal normalized-gap bound and
`log n = o(n)`, not the prime number theorem. -/
theorem frequently_close_adjacent_primes (ε : ℝ) (hε : 0 < ε) :
    ∀ N : ℕ, ∃ j ≥ N,
      (Nat.nth Nat.Prime (j + 1) : ℝ) <
        (1 + ε) * (Nat.nth Nat.Prime j : ℝ) := by
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ (ε / 4) * ‖(n : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (Real.isLittleO_log_id_atTop.bound (show 0 < ε / 4 by positivity))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hsmall
  intro N
  obtain ⟨j, hj, hgap⟩ := Erdos5BoundsUpper.normalizedGap_frequently_lt
    2 (by norm_num) (max (max N T) 2)
  have hjN : N ≤ j := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hj
  have hjT : T ≤ j := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hj
  have hj2 : 2 ≤ j := (le_max_right _ _).trans hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj1R : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos hj1R
  have hs := hT j hjT
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogj.le, abs_of_nonneg hjR.le] at hs
  have hlogsmall : 2 * Real.log (j : ℝ) < ε * (j : ℝ) := by
    nlinarith [mul_pos hε hjR]
  have hgap' : (primeGap j : ℝ) < 2 * Real.log (j : ℝ) :=
    (div_lt_iff₀ hlogj).1 hgap
  have hcast : (primeGap j : ℝ) =
      (Nat.nth Nat.Prime (j + 1) : ℝ) - Nat.nth Nat.Prime j := by
    dsimp [primeGap]
    rw [Nat.cast_sub (le_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)))]
  have hjp : (j : ℝ) ≤ Nat.nth Nat.Prime j := by
    exact_mod_cast (show j ≤ Nat.nth Nat.Prime j by
      have := Nat.add_two_le_nth_prime j
      omega)
  have hscale := mul_le_mul_of_nonneg_left hjp hε.le
  rw [hcast] at hgap'
  exact ⟨j, hjN, by nlinarith⟩

/-- The two-prime covering construction improves the unconditional lower
benchmark for the normalized gap limsup from 1 to `1 / log 2`.  This is still
finite and is not Westzynthius' unboundedness theorem. -/
theorem normalizedGap_frequently_gt_below_log_two_inv (B : ℝ)
    (hB : B < 1 / Real.log 2) :
    ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n := by
  intro N
  by_cases hB0 : 0 ≤ B
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 2
      norm_num at h
      exact h
    let C : ℝ := B * Real.log 4
    have hC0 : 0 ≤ C := mul_nonneg hB0 hlog4.le
    have hC2 : C < 2 := by
      have h := (lt_div_iff₀ hlog2).1 hB
      dsimp [C]
      rw [hlog4eq]
      nlinarith
    let ε : ℝ := (2 - C) / (4 * (C + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hcoef : C * (1 + 2 * ε) < 2 - ε := by
      have heq : ε * (4 * (C + 1)) = 2 - C := by
        dsimp [ε]
        field_simp
      have hp : 0 < ε * (2 * C + 3) := by positivity
      nlinarith
    obtain ⟨T, hT⟩ := exists_nat_gt (1 / ε)
    have hT' : 1 < ε * (T : ℝ) := by
      have hh := (div_lt_iff₀ hε).1 hT
      nlinarith
    let N' : ℕ := max N 2
    have hN2 : 2 ≤ N' := le_max_right _ _
    obtain ⟨j, hj, hclose⟩ := frequently_close_adjacent_primes ε hε (max N' T)
    have hNj : N' ≤ j := (le_max_left _ _).trans hj
    have hTj : T ≤ j := (le_max_right _ _).trans hj
    let r : ℕ := Nat.nth Nat.Prime j
    let q : ℕ := Nat.nth Nat.Prime (j + 1)
    have hr : r.Prime := Nat.prime_nth_prime j
    have hq : q.Prime := Nat.prime_nth_prime (j + 1)
    have hrq : r < q := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
    have hradj : j ≤ r := by have h := Nat.add_two_le_nth_prime j; dsimp [r]; omega
    have hr3 : 3 ≤ r := by
      have h := Nat.add_two_le_nth_prime j
      have hj2 := hN2.trans hNj
      dsimp [r]
      omega
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
    have hTr : (T : ℝ) ≤ r := by exact_mod_cast hTj.trans hradj
    have hone : 1 < ε * (r : ℝ) :=
      hT'.trans_le (mul_le_mul_of_nonneg_left hTr hε.le)
    change (q : ℝ) < (1 + ε) * (r : ℝ) at hclose
    have hqbound : (q : ℝ) + 1 < (1 + 2 * ε) * (r : ℝ) := by nlinarith
    have hindex : Nat.nth Nat.Prime N' ≤ primorial q := by
      have hh : Nat.nth Nat.Prime N' ≤ r :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime hNj
      exact hh.trans (hrq.le.trans le_primorial_self)
    obtain ⟨n, hn, hgap⟩ :=
      cover_yields_normalized_gap hN2 hindex (double_prime_cover hr hq hr3 hrq)
    have hD : 0 < ((q : ℝ) + 1) * Real.log 4 := by positivity
    have hH : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ 2 * r by omega)]
      push_cast
      ring
    have hqmul := mul_le_mul_of_nonneg_left hqbound.le hC0
    have hcoefmul := mul_lt_mul_of_pos_right hcoef hrR
    have hlast : (2 - ε) * (r : ℝ) < 2 * (r : ℝ) - 1 := by nlinarith
    have hnum : B * (((q : ℝ) + 1) * Real.log 4) < ((2 * r - 1 : ℕ) : ℝ) := by
      calc
        _ = C * ((q : ℝ) + 1) := by dsimp [C]; ring
        _ ≤ C * ((1 + 2 * ε) * (r : ℝ)) := hqmul
        _ = (C * (1 + 2 * ε)) * (r : ℝ) := by ring
        _ < (2 - ε) * (r : ℝ) := hcoefmul
        _ < 2 * (r : ℝ) - 1 := hlast
        _ = _ := hH.symm
    have hBratio : B < ((2 * r - 1 : ℕ) : ℝ) /
        (((q : ℝ) + 1) * Real.log 4) := (lt_div_iff₀ hD).2 hnum
    exact ⟨n, (le_max_left _ _).trans hn, hBratio.trans hgap⟩
  · have hnonneg : 0 ≤ normalizedGap N :=
      div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    exact ⟨N, le_rfl, by linarith⟩

#print axioms double_prime_cover
#print axioms frequently_close_adjacent_primes
#print axioms normalizedGap_frequently_gt_below_log_two_inv

end Erdos5ProjectDoubleCover


/-
# A sharper elementary benchmark for normalized prime gaps

This file is independent of `Submission` and assumes no prime-gap theorem.
It replaces the uniform `log 4` bound on the logarithm of a primorial by
Chebyshev's theta function, and derives a cofinal upper estimate for theta
from elementary Mertens and `log p_n / log n → 1`.  No prime number theorem
is used.  The finite benchmark is not a proof of Westzynthius.
-/

open Filter Finset Real Set
open scoped Topology Asymptotics

namespace Erdos5ProjectThetaCover

open Erdos5ProjectCoverReduction Erdos5BoundsLower Erdos5ProjectDoubleCover

/-- A prime cover yields a normalized gap bounded below by the length divided
by `log 2 + θ(y)`.  This retains the exact logarithm of the primorial. -/
theorem cover_yields_theta_normalized_gap {N y H : ℕ} (hN2 : 2 ≤ N)
    (hN : Nat.nth Nat.Prime N ≤ primorial y) (hcover : PrimeCover y H) :
    ∃ n : ℕ, N ≤ n ∧
      (H : ℝ) / (Real.log 2 + Chebyshev.theta y) < normalizedGap n := by
  obtain ⟨n, hnN, hpbound, hgap⟩ := cover_yields_consecutive_gap hN hcover
  have hn2 : 2 ≤ n := hN2.trans hnN
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1R
  have hnum : (H : ℝ) < primeGap n := by
    exact_mod_cast (show H < primeGap n by omega)
  have hnprime : n ≤ Nat.nth Nat.Prime n := by
    have h := Nat.add_two_le_nth_prime n
    omega
  have hnupperR : (n : ℝ) ≤ 2 * (primorial y : ℝ) := by
    exact_mod_cast hnprime.trans hpbound.le
  have hP : (0 : ℝ) < primorial y := by exact_mod_cast primorial_pos y
  have hlogupper : Real.log (n : ℝ) ≤ Real.log 2 + Chebyshev.theta y := by
    calc
      _ ≤ Real.log (2 * (primorial y : ℝ)) := Real.log_le_log hnR hnupperR
      _ = _ := by
        rw [Real.log_mul (by norm_num) hP.ne', Chebyshev.theta_eq_log_primorial]
        simp only [Nat.floor_natCast]
  have hweak : (H : ℝ) / (Real.log 2 + Chebyshev.theta y) ≤
      (H : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogn hlogupper
  exact ⟨n, hnN, hweak.trans_lt (div_lt_div_of_pos_right hnum hlogn)⟩

/-- For every `δ > 0`, arbitrarily late primes `q` have `θ(q) < (1+δ)q`.
This is a cofinal statement, not the prime number theorem. -/
theorem frequently_theta_prime_lt (δ : ℝ) (hδ : 0 < δ) :
    ∀ N : ℕ, ∃ j ≥ N,
      Chebyshev.theta (Nat.nth Nat.Prime j) <
        (1 + δ) * (Nat.nth Nat.Prime j : ℝ) := by
  let D : ℝ := min δ 1
  have hD : 0 < D := lt_min hδ (by norm_num)
  have hD1 : D ≤ 1 := min_le_right _ _
  have hDδ : D ≤ δ := min_le_left _ _
  let d : ℝ := D / 8
  have hd : 0 < d := by dsimp [d]; positivity
  have hdsmall : d ≤ 1 / 8 := by dsimp [d]; linarith
  have hD_eq : D = 8 * d := by dsimp [d]; ring
  have hcoef : (1 + d) * (1 + d) < (1 + D) * (1 - d) := by
    have hh : 0 ≤ d * (1 / 8 - d) := mul_nonneg hd.le (by linarith)
    nlinarith
  have ha : 0 < 1 - d := by linarith
  have ha1 : 1 - d < 1 := by linarith
  have hfreq : ∀ T : ℕ, ∃ j ≥ T,
      (1 - d) * (j : ℝ) * Real.log j < (Nat.nth Nat.Prime j : ℝ) := by
    intro T
    by_contra h
    push Not at h
    exact not_eventually_prime_upper_below_one (1 - d) ha ha1
      (Filter.eventually_atTop.2 ⟨T, h⟩)
  have hratio : ∀ᶠ j : ℕ in atTop,
      Real.log (Nat.nth Nat.Prime j) / Real.log j ≤ 1 + d :=
    Erdos5BoundsLogNorm.log_prime_over_log_index.eventually_le_const (by linarith)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hratio
  obtain ⟨U, hU⟩ := exists_nat_gt (1 / d)
  have hU' : 1 < d * (U : ℝ) := by
    have hh := (div_lt_iff₀ hd).1 hU
    nlinarith
  intro N
  obtain ⟨j, hj, hp⟩ := hfreq (max (max N T) (max U 2))
  have hjN : N ≤ j := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hj
  have hjT : T ≤ j := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hj
  have hjU : U ≤ j := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hj
  have hj2 : 2 ≤ j := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj1R : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos hj1R
  have hppos : (0 : ℝ) < Nat.nth Nat.Prime j := by
    exact_mod_cast (Nat.prime_nth_prime j).pos
  have hlogp_nonneg : 0 ≤ Real.log (Nat.nth Nat.Prime j) := Real.log_natCast_nonneg _
  have hlogp : Real.log (Nat.nth Nat.Prime j) ≤ (1 + d) * Real.log j :=
    (div_le_iff₀ hlogj).1 (hT j hjT)
  have hUj : (U : ℝ) ≤ j := by exact_mod_cast hjU
  have hjone : (j : ℝ) + 1 ≤ (1 + d) * (j : ℝ) := by
    have h := hU'.trans_le (mul_le_mul_of_nonneg_left hUj hd.le)
    nlinarith
  have hpi : Nat.primeCounting (Nat.nth Nat.Prime j) = j + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime j
  have hθ := Chebyshev.theta_le_pi_mul_log (Nat.nth Nat.Prime j)
  rw [hpi] at hθ
  push_cast at hθ
  have hprod : ((j : ℝ) + 1) * Real.log (Nat.nth Nat.Prime j) ≤
      ((1 + d) * (j : ℝ)) * ((1 + d) * Real.log j) :=
    mul_le_mul hjone hlogp hlogp_nonneg (by positivity)
  have hcoefmul := mul_lt_mul_of_pos_right hcoef (mul_pos hjR hlogj)
  have hprime_mul := mul_lt_mul_of_pos_left hp (show 0 < 1 + D by positivity)
  have hθD : Chebyshev.theta (Nat.nth Nat.Prime j) <
      (1 + D) * (Nat.nth Nat.Prime j : ℝ) := by
    calc
      _ ≤ ((j : ℝ) + 1) * Real.log (Nat.nth Nat.Prime j) := hθ
      _ ≤ ((1 + d) * (j : ℝ)) * ((1 + d) * Real.log j) := hprod
      _ = ((1 + d) * (1 + d)) * ((j : ℝ) * Real.log j) := by ring
      _ < ((1 + D) * (1 - d)) * ((j : ℝ) * Real.log j) := hcoefmul
      _ = (1 + D) * ((1 - d) * (j : ℝ) * Real.log j) := by ring
      _ < (1 + D) * (Nat.nth Nat.Prime j : ℝ) := hprime_mul
  have hDmul : (1 + D) * (Nat.nth Nat.Prime j : ℝ) ≤
      (1 + δ) * (Nat.nth Nat.Prime j : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hppos.le
  exact ⟨j, hjN, hθD.trans_le hDmul⟩

/-- Under an eventual upper bound on normalized gaps, adjacent primes are
uniformly close relative to their size. -/
theorem eventually_close_adjacent_primes (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε)
    (hbound : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime (n + 1) : ℝ) <
        (1 + ε) * (Nat.nth Nat.Prime n : ℝ) := by
  let c : ℝ := ε / (2 * (B + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hceq : c * (2 * (B + 1)) = ε := by dsimp [c]; field_simp
  have hcoef : B * c < ε := by nlinarith [mul_nonneg hB hc.le]
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ c * ‖(n : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [hsmall, hbound, eventually_ge_atTop 2] with n hs hgap hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1R
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogn.le, abs_of_nonneg hnR.le] at hs
  have hscaled := mul_le_mul_of_nonneg_left hs hB
  have hscale2 := mul_lt_mul_of_pos_right hcoef hnR
  have hlogsmall : B * Real.log (n : ℝ) < ε * (n : ℝ) := by nlinarith
  have hgap' : (primeGap n : ℝ) ≤ B * Real.log (n : ℝ) :=
    (div_le_iff₀ hlogn).1 hgap
  have hcast : (primeGap n : ℝ) =
      (Nat.nth Nat.Prime (n + 1) : ℝ) - Nat.nth Nat.Prime n := by
    dsimp [primeGap]
    rw [Nat.cast_sub (le_of_lt ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)))]
  have hnp : (n : ℝ) ≤ Nat.nth Nat.Prime n := by
    exact_mod_cast (show n ≤ Nat.nth Nat.Prime n by
      have h := Nat.add_two_le_nth_prime n
      omega)
  have hnps := mul_le_mul_of_nonneg_left hnp hε.le
  rw [hcast] at hgap'
  nlinarith

/-- Normalized prime gaps exceed every fixed `B < 2` arbitrarily far out.
The argument is elementary and uses a two-prime residue cover together with
a cofinal theta estimate.  This finite lower benchmark is not Westzynthius. -/
theorem normalizedGap_frequently_gt_below_two (B : ℝ) (hB : B < 2) :
    ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n := by
  intro N
  by_cases hB0 : 0 ≤ B
  · by_contra h
    have hbound : ∀ n ≥ N, normalizedGap n ≤ B := by
      simpa only [not_exists, not_and, not_lt] using h
    have hevent : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ B :=
      Filter.eventually_atTop.2 ⟨N, hbound⟩
    let t : ℝ := (2 - B) / 16
    have ht : 0 < t := by dsimp [t]; positivity
    have ht_le : t ≤ 1 / 8 := by dsimp [t]; linarith
    have hteq : B + 16 * t = 2 := by dsimp [t]; ring
    have htsq : t * t ≤ t := by
      have hh : 0 ≤ t * (1 - t) := mul_nonneg ht.le (by linarith)
      nlinarith
    have hBtsq : B * (t * t) ≤ B * t := mul_le_mul_of_nonneg_left htsq hB0
    have hBt : B * t ≤ 2 * t := mul_le_mul_of_nonneg_right hB.le ht.le
    have hcoef : B * ((1 + t) * (1 + t)) < 2 - t := by
      nlinarith
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
      (eventually_close_adjacent_primes B t hB0 ht hevent)
    obtain ⟨U, hU⟩ := exists_nat_gt ((B * Real.log 2 + 1) / t)
    have hU' : B * Real.log 2 + 1 < t * (U : ℝ) := by
      have hh := (div_lt_iff₀ ht).1 hU
      nlinarith
    let N' : ℕ := max N 2
    let W : ℕ := max (max N' T) U
    obtain ⟨k, hk, hθ⟩ := frequently_theta_prime_lt t ht (W + 1)
    let j : ℕ := k - 1
    have hjW : W ≤ j := by dsimp [j]; omega
    have hjN : N' ≤ j := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hjW
    have hjT : T ≤ j := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hjW
    have hjU : U ≤ j := (le_max_right _ _).trans hjW
    have hjk : j + 1 = k := by dsimp [j]; omega
    let r : ℕ := Nat.nth Nat.Prime j
    let q : ℕ := Nat.nth Nat.Prime k
    have hr : r.Prime := Nat.prime_nth_prime j
    have hq : q.Prime := Nat.prime_nth_prime k
    have hrq : r < q := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
    have hjr : j ≤ r := by have hh := Nat.add_two_le_nth_prime j; dsimp [r]; omega
    have hr3 : 3 ≤ r := by
      have hh := Nat.add_two_le_nth_prime j
      have hj2 : 2 ≤ j := (le_max_right N 2).trans hjN
      dsimp [r]
      omega
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
    have hUr : (U : ℝ) ≤ r := by exact_mod_cast hjU.trans hjr
    have hconst : B * Real.log 2 + 1 < t * (r : ℝ) :=
      hU'.trans_le (mul_le_mul_of_nonneg_left hUr ht.le)
    have hclose : (q : ℝ) < (1 + t) * (r : ℝ) := by
      have hh := hT j hjT
      rw [hjk] at hh
      exact hh
    change Chebyshev.theta q < (1 + t) * (q : ℝ) at hθ
    have hθbound : Chebyshev.theta q ≤ ((1 + t) * (1 + t)) * (r : ℝ) := by
      calc
        _ ≤ (1 + t) * (q : ℝ) := hθ.le
        _ ≤ (1 + t) * ((1 + t) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hclose.le (by positivity)
        _ = _ := by ring
    have hindex : Nat.nth Nat.Prime N' ≤ primorial q := by
      have hh : Nat.nth Nat.Prime N' ≤ r :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime hjN
      exact hh.trans (hrq.le.trans le_primorial_self)
    obtain ⟨n, hn, hgap⟩ := cover_yields_theta_normalized_gap
      (le_max_right N 2) hindex (double_prime_cover hr hq hr3 hrq)
    have hD : 0 < Real.log 2 + Chebyshev.theta q := by
      have hh := Chebyshev.theta_nonneg (q : ℝ)
      have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have hH : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ 2 * r by omega)]
      push_cast
      ring
    have hθmul := mul_le_mul_of_nonneg_left hθbound hB0
    have hcoefmul := mul_lt_mul_of_pos_right hcoef hrR
    have hnum : B * (Real.log 2 + Chebyshev.theta q) < ((2 * r - 1 : ℕ) : ℝ) := by
      rw [hH]
      nlinarith
    have hBratio : B < ((2 * r - 1 : ℕ) : ℝ) /
        (Real.log 2 + Chebyshev.theta q) := (lt_div_iff₀ hD).2 hnum
    have hnN : N ≤ n := (le_max_left N 2).trans hn
    exact (not_lt_of_ge (hbound n hnN)) (hBratio.trans hgap)
  · have hnonneg : 0 ≤ normalizedGap N :=
      div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    exact ⟨N, le_rfl, by linarith⟩

/-- The normalized-gap sequence cannot converge to any finite real value. -/
theorem normalizedGap_not_tendsto (C : ℝ) :
    ¬ Tendsto normalizedGap atTop (𝓝 C) := by
  intro hlim
  by_cases hC : C < (3 : ℝ) / 2
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_lt_const hC)
    obtain ⟨n, hn, hlarge⟩ := normalizedGap_frequently_gt_below_two
      (3 / 2) (by norm_num) N
    exact (not_lt_of_ge hlarge.le) (hN n hn)
  · have hC' : (5 : ℝ) / 4 < C := by linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_const_lt hC')
    obtain ⟨n, hn, hsmall⟩ := Erdos5BoundsUpper.normalizedGap_frequently_lt
      (5 / 4) (by norm_num) N
    exact (not_lt_of_ge hsmall.le) (hN n hn)

/-- If the normalized gaps are eventually at most `M`, some finite
subsequential limit belongs to `[2,M]`.  This result is conditional. -/
theorem finite_large_cluster_of_eventually_bounded_two (M : ℝ)
    (hbound : ∀ᶠ n : ℕ in atTop, normalizedGap n ≤ M) :
    ∃ C : ℝ, 2 ≤ C ∧ C ≤ M ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C) := by
  let S : Set ℝ := {c | MapClusterPt c atTop normalizedGap}
  have hclosed : IsClosed S := isClosed_setOfPred_clusterPt
  have hbdd : BddAbove S := by
    refine ⟨M, ?_⟩
    intro c hc
    exact isClosed_Iic.mem_of_mapClusterPt hc hbound
  have hcluster (b : ℝ) (hb : b < 2) : ∃ c ∈ S, b ≤ c := by
    have hf : ∃ᶠ n : ℕ in atTop, normalizedGap n ∈ Set.Icc b M := by
      rw [Filter.frequently_atTop]
      intro k
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hbound
      obtain ⟨n, hn, hbig⟩ := normalizedGap_frequently_gt_below_two b hb (max N k)
      exact ⟨n, (le_max_right _ _).trans hn, hbig.le,
        hN n ((le_max_left _ _).trans hn)⟩
    obtain ⟨c, hc, φ, hφ, hlim⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc b M)).tendsto_subseq' hf
    have hcS : c ∈ S := hlim.mapClusterPt.of_comp hφ.tendsto_atTop
    exact ⟨c, hcS, hc.1⟩
  have hne : S.Nonempty := by
    obtain ⟨c, hc, _⟩ := hcluster 0 (by norm_num)
    exact ⟨c, hc⟩
  have hsup : sSup S ∈ S := hclosed.csSup_mem hne hbdd
  have hsup_ge : 2 ≤ sSup S := by
    by_contra h
    have hlt : sSup S < 2 := lt_of_not_ge h
    let b := (sSup S + 2) / 2
    have hb : b < 2 := by dsimp [b]; linarith
    obtain ⟨c, hc, hbc⟩ := hcluster b hb
    have hcSup : c ≤ sSup S := le_csSup hbdd hc
    dsimp [b] at hbc
    linarith
  have hsup_le : sSup S ≤ M := isClosed_Iic.mem_of_mapClusterPt hsup hbound
  obtain ⟨n, hn, hlim⟩ := MapClusterPt.tendsto_subseq hsup
  exact ⟨sSup S, hsup_ge, hsup_le, n, hn, by simpa only [Function.comp_def] using hlim⟩

/-- Either the normalized gaps are cofinally unbounded, or they have a
finite subsequential limit at least `2`.  This does not prove either disjunct. -/
theorem unbounded_or_finite_cluster_ge_two :
    (∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n) ∨
      (∃ C : ℝ, 2 ≤ C ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)) := by
  by_cases h : ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < normalizedGap n
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨B, N, hbound⟩ := h
    obtain ⟨C, hC, _, n, hn, hlim⟩ := finite_large_cluster_of_eventually_bounded_two B
      (Filter.eventually_atTop.2 ⟨N, hbound⟩)
    exact ⟨C, hC, n, hn, hlim⟩

#print axioms cover_yields_theta_normalized_gap
#print axioms frequently_theta_prime_lt
#print axioms eventually_close_adjacent_primes
#print axioms normalizedGap_frequently_gt_below_two
#print axioms normalizedGap_not_tendsto
#print axioms finite_large_cluster_of_eventually_bounded_two
#print axioms unbounded_or_finite_cluster_ge_two

end Erdos5ProjectThetaCover
open Filter Set
open scoped Topology

namespace Erdos5

/-- Cofinal normalized gaps exceed every fixed `B < 2`. -/
theorem normalizedGap_frequently_gt_below_two (B : ℝ) (hB : B < 2) :
    ∀ N : ℕ, ∃ n ≥ N, B < Erdos5.normalizedGap n :=
  Erdos5ProjectThetaCover.normalizedGap_frequently_gt_below_two B hB

/-- The weaker elementary bound using `primorial y ≤ 4^y`. -/
theorem normalizedGap_frequently_gt_below_log_two_inv (B : ℝ)
    (hB : B < 1 / Real.log 2) :
    ∀ N : ℕ, ∃ n ≥ N, B < Erdos5.normalizedGap n :=
  Erdos5ProjectDoubleCover.normalizedGap_frequently_gt_below_log_two_inv B hB

/-- The full normalized-gap sequence has no finite real limit. -/
theorem normalizedGap_not_tendsto (C : ℝ) :
    ¬ Tendsto Erdos5.normalizedGap atTop (𝓝 C) :=
  Erdos5ProjectThetaCover.normalizedGap_not_tendsto C

/-- An eventual upper bound forces a finite subsequential limit in `[2,M]`. -/
theorem finite_large_cluster_of_eventually_bounded_two (M : ℝ)
    (hbound : ∀ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ≤ M) :
    ∃ C : ℝ, 2 ≤ C ∧ C ≤ M ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) :=
  Erdos5ProjectThetaCover.finite_large_cluster_of_eventually_bounded_two M hbound

/-- A conditional dichotomy; neither disjunct is established separately here. -/
theorem unbounded_or_finite_cluster_ge_two :
    (∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < Erdos5.normalizedGap n) ∨
      (∃ C : ℝ, 2 ≤ C ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C)) :=
  Erdos5ProjectThetaCover.unbounded_or_finite_cluster_ge_two

/-- The full unboundedness conclusion follows from the covering hypothesis;
`Submission.Westzynthius` later proves that hypothesis. -/
theorem normalizedGap_unbounded_of_covering_hypothesis
    (hcover : Erdos5ProjectCoverReduction.UnboundedCoverMultiples) :
    ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < Erdos5.normalizedGap n :=
  Erdos5ProjectCoverReduction.unbounded_cover_multiples_imply_unbounded hcover

#print axioms normalizedGap_frequently_gt_below_two
#print axioms normalizedGap_frequently_gt_below_log_two_inv
#print axioms normalizedGap_not_tendsto
#print axioms finite_large_cluster_of_eventually_bounded_two
#print axioms unbounded_or_finite_cluster_ge_two
#print axioms normalizedGap_unbounded_of_covering_hypothesis

end Erdos5
