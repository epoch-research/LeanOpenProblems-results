import Submission.PrimeCoverBasic

/-!
# Prime covers and intervals without coprime integers

A cover assigns one arbitrary integer residue to each member of a finite set of
primes. The Chinese remainder theorem turns these independent phases into a
single translated interval, with modulus the product of the covering primes.
Conversely, the prime factors of any positive modulus cover an interval without
coprime integers, using the constant phase given by the negative translation.

`exists_nonCoprime_interval_iff_cover` is the exact existential equivalence, and
`isJacobsthalBound_iff_no_cover` is its universal, expanded Jacobsthal-bound form.
There are no positivity assumptions on the cardinality bound or interval length.
The empty product is `1`, so empty covers and intervals are included.

This file neither imports nor uses `Submission.Spec`.
-/

namespace PrimeCoverBasic

/-- The residues `r p` for `p ∈ s` cover all natural indices `0 ≤ i < L`.
Primality of the members of `s` is imposed separately in the theorems below;
there is no restriction on the integer phases `r`. -/
def Covers (s : Finset ℕ) (r : ℕ → ℤ) (L : ℕ) : Prop :=
  ∀ i : ℕ, i < L → ∃ p ∈ s, (p : ℤ) ∣ (i : ℤ) - r p

@[simp] theorem covers_zero (s : Finset ℕ) (r : ℕ → ℤ) : Covers s r 0 := by
  simp [Covers]

@[simp] theorem covers_empty (r : ℕ → ℤ) (L : ℕ) : Covers ∅ r L ↔ L = 0 := by
  constructor
  · intro h
    by_contra hL
    have := h 0 (Nat.pos_of_ne_zero hL)
    simp at this
  · rintro rfl
    exact covers_zero _ _

/-- For a positive natural modulus, noncoprimality is exactly divisibility by
one of its prime factors, with integer divisibility handling either sign. -/
theorem not_coprime_iff_mem_primeFactors_dvd (n : ℕ) (hn : 0 < n) (b : ℤ) :
    ¬ b.natAbs.Coprime n ↔ ∃ p ∈ n.primeFactors, (p : ℤ) ∣ b := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  constructor
  · rintro ⟨p, hp, hpb, hpn⟩
    exact ⟨p, hp.mem_primeFactors hpn hn.ne', Int.natCast_dvd.mpr hpb⟩
  · rintro ⟨p, hps, hpb⟩
    exact ⟨p, Nat.prime_of_mem_primeFactors hps, Int.natCast_dvd.mp hpb,
      Nat.dvd_of_mem_primeFactors hps⟩

/-- The forward correspondence uses the prime factors of `n` and the constant
residue `-a`. -/
theorem covers_primeFactors_iff (n : ℕ) (hn : 0 < n) (a : ℤ) (L : ℕ) :
    Covers n.primeFactors (fun _ => -a) L ↔
      ∀ i : ℕ, i < L → ¬ (a + (i : ℤ)).natAbs.Coprime n := by
  unfold Covers
  refine forall_congr' fun i => ?_
  exact imp_congr_right fun _ => by
    simpa only [sub_neg_eq_add, add_comm] using
      (not_coprime_iff_mem_primeFactors_dvd n hn (a + (i : ℤ))).symm

/-- CRT realizes arbitrary integer phases by a single shift `a`, chosen in the
interval from `0` (inclusive) to the product of the primes (exclusive).
The divisibility condition is precisely `a ≡ -r p` modulo `p`. -/
theorem exists_residue_shift (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (r : ℕ → ℤ) :
    ∃ a : ℤ, 0 ≤ a ∧ a < (∏ p ∈ s, p : ℕ) ∧
      ∀ p ∈ s, (p : ℤ) ∣ a + r p := by
  let t : ℕ → ℕ := fun p => ((-r p) % (p : ℤ)).toNat
  have hs : ∀ p ∈ s, id p ≠ 0 := fun p hp => (hprime p hp).ne_zero
  have hpair : Set.Pairwise (↑s : Set ℕ) (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  let a := Nat.chineseRemainderOfFinset t id s hs hpair
  refine ⟨(a.val : ℤ), Int.natCast_nonneg _, ?_, ?_⟩
  · exact_mod_cast (Nat.chineseRemainderOfFinset_lt_prod t id hs hpair)
  · intro p hp
    have ht : (t p : ℤ) = (-r p) % (p : ℤ) := by
      exact Int.toNat_of_nonneg
        (Int.emod_nonneg _ (by exact_mod_cast (hprime p hp).ne_zero))
    have ha : Int.ModEq (p : ℤ) (a.val : ℤ) (-r p) := by
      apply (Int.natCast_modEq_iff.mpr (a.property p hp)).trans
      rw [ht]
      exact Int.mod_modEq _ _
    simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp ha.symm

/-- Any shift satisfying the CRT congruences identifies the cover with
noncoprimality to the product of the covering primes. -/
theorem covers_iff_nonCoprime_prod (s : Finset ℕ)
    (hprime : ∀ p ∈ s, Nat.Prime p) (r : ℕ → ℤ) (a : ℤ)
    (ha : ∀ p ∈ s, (p : ℤ) ∣ a + r p) (L : ℕ) :
    Covers s r L ↔
      ∀ i : ℕ, i < L → ¬ (a + (i : ℤ)).natAbs.Coprime (∏ p ∈ s, p) := by
  have hn : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hprime p hp).pos
  unfold Covers
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [not_coprime_iff_mem_primeFactors_dvd _ hn, Nat.primeFactors_prod hprime]
  constructor
  · rintro ⟨p, hp, hd⟩
    refine ⟨p, hp, ?_⟩
    have heq : a + (i : ℤ) = (a + r p) + ((i : ℤ) - r p) := by ring
    rw [heq]
    exact dvd_add (ha p hp) hd
  · rintro ⟨p, hp, hd⟩
    refine ⟨p, hp, ?_⟩
    have heq : (i : ℤ) - r p = (a + (i : ℤ)) - (a + r p) := by ring
    rw [heq]
    exact dvd_sub hd (ha p hp)

/-- A prime cover produces a positive modulus with *exactly* the prescribed
prime-factor set. The proof chooses `n = ∏ p ∈ s, p`, including `n = 1` when
`s = ∅`. Thus its number of prime factors is exactly `s.card`. -/
theorem Covers.exists_nonCoprime_interval {s : Finset ℕ} {r : ℕ → ℤ} {L : ℕ}
    (hcover : Covers s r L) (hprime : ∀ p ∈ s, Nat.Prime p) :
    ∃ n : ℕ, 0 < n ∧ n.primeFactors = s ∧
      ∃ a : ℤ, ∀ i : ℕ, i < L → ¬ (a + (i : ℤ)).natAbs.Coprime n := by
  obtain ⟨a, _, _, ha⟩ := exists_residue_shift s hprime r
  refine ⟨∏ p ∈ s, p, Finset.prod_pos (fun p hp => (hprime p hp).pos),
    Nat.primeFactors_prod hprime, a, ?_⟩
  exact (covers_iff_nonCoprime_prod s hprime r a ha L).mp hcover

/-- Exact equivalence between an interval without coprime integers for a
positive modulus with at most `k` distinct prime factors, and a cover of the
indices by at most `k` distinct primes with arbitrary integer residue phases.
This holds for all `k` and `L`, including zero. -/
theorem exists_nonCoprime_interval_iff_cover (k L : ℕ) :
    (∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧
      ∃ a : ℤ, ∀ i : ℕ, i < L → ¬ (a + (i : ℤ)).natAbs.Coprime n) ↔
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p) ∧ Covers s r L := by
  constructor
  · rintro ⟨n, hn, hcard, a, ha⟩
    exact ⟨n.primeFactors, (fun _ => -a), hcard,
      (fun _ hp => Nat.prime_of_mem_primeFactors hp),
      (covers_primeFactors_iff n hn a L).mpr ha⟩
  · rintro ⟨s, r, hcard, hprime, hcover⟩
    obtain ⟨n, hn, hfactor, a, ha⟩ := hcover.exists_nonCoprime_interval hprime
    exact ⟨n, hn, by simpa only [hfactor] using hcard, a, ha⟩

/-- The expanded uniform Jacobsthal-bound condition is equivalent to the
nonexistence of a prime cover. No definitions from the conjecture are needed. -/
theorem isJacobsthalBound_iff_no_cover (k L : ℕ) :
    (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < L ∧ (a + (i : ℤ)).natAbs.Coprime n) ↔
    ¬ (∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p) ∧ Covers s r L) := by
  classical
  rw [← exists_nonCoprime_interval_iff_cover]
  simp only [not_exists, not_and, not_forall, not_not, exists_prop]

end PrimeCoverBasic
