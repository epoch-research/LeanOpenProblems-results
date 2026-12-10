import Submission.PrimeCoverCost

/-!
# Restricting prime covers to a finite prime pool

Large primes in an interval cover serve at most one position each. Once the
small-prime core has been retained, these singleton classes may be replaced
by arbitrary unused primes from a sufficiently large finite pool. This is a
normalization lemma, not an estimate for the minimum covering cost.
-/

namespace PrimeCoverCost

/-- Add one distinct available modulus for each specified position, without
changing any old residue. Primality is not needed for this extension lemma. -/
theorem exists_extension_within (P s : Finset ℕ) (r : ℕ → ℤ) (u : Finset ℕ)
    (hsP : s ⊆ P) (hroom : s.card + u.card ≤ P.card) :
    ∃ t : Finset ℕ, ∃ r' : ℕ → ℤ,
      s ⊆ t ∧ t ⊆ P ∧ t.card = s.card + u.card ∧
      (∀ p ∈ s, r' p = r p) ∧
      ∀ i ∈ u, ∃ p ∈ t, (p : ℤ) ∣ (i : ℤ) - r' p := by
  classical
  induction u using Finset.induction_on generalizing s r with
  | empty =>
      exact ⟨s, r, Finset.Subset.refl _, hsP, by simp,
        (fun _ _ => rfl), by simp⟩
  | @insert i u hi ih =>
      have hcard : s.card < P.card := by
        rw [Finset.card_insert_of_notMem hi] at hroom
        omega
      obtain ⟨p, hpP, hps⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hsub : insert p s ⊆ P := Finset.insert_subset hpP hsP
      have hroom' : (insert p s).card + u.card ≤ P.card := by
        rw [Finset.card_insert_of_notMem hps]
        rw [Finset.card_insert_of_notMem hi] at hroom
        omega
      obtain ⟨t, r', hst, htP, htcard, hr, hu⟩ :=
        ih (insert p s) (Function.update r p (i : ℤ)) hsub hroom'
      refine ⟨t, r', (Finset.subset_insert p s).trans hst, htP, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hps] at htcard
        rw [Finset.card_insert_of_notMem hi]
        omega
      · intro q hq
        have hqp : q ≠ p := fun he => hps (he ▸ hq)
        simpa [hqp] using hr q (Finset.mem_insert_of_mem hq)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · refine ⟨p, hst (Finset.mem_insert_self p s), ?_⟩
          have hrp : r' p = (j : ℤ) := by
            simpa using hr p (Finset.mem_insert_self p s)
          simp [hrp]
        · exact hu j hj

/-- A finite residue assignment can be completed inside a prescribed pool
whenever the pool contains its selected primes and has enough room. -/
theorem assignment_exists_cover_in_pool {L : ℕ} (R : Assignment L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsub : selected R ⊆ P) (hcost : assignmentCost R ≤ P.card) :
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s ⊆ P ∧ s.card = assignmentCost R ∧
      (∀ p ∈ s, Nat.Prime p) ∧ PrimeCoverBasic.Covers s r L := by
  classical
  obtain ⟨s, r, hs, hsP, hcard, hr, hu⟩ :=
    exists_extension_within P (selected R) (fun p => (residue R p : ℤ))
      (uncovered R) hsub hcost
  refine ⟨s, r, hsP, hcard, (fun p hp => hP p (hsP hp)), ?_⟩
  intro i hi
  by_cases hu' : i ∈ uncovered R
  · exact hu i hu'
  · have hc : ∃ p ∈ selected R, (p : ℤ) ∣ (i : ℤ) - (residue R p : ℤ) := by
      simpa only [mem_uncovered, hi, true_and, not_not] using hu'
    obtain ⟨p, hp, hd⟩ := hc
    exact ⟨p, hs hp, by simpa only [hr p hp] using hd⟩

/-- A minimum cover can be chosen inside any prime pool containing all primes
below the interval length and having at least the minimum number of elements. -/
theorem exists_optimal_cover_in_pool (L : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hsmall : ∀ p : ℕ, Nat.Prime p → p < L → p ∈ P)
    (hroom : coverCost L ≤ P.card) :
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s ⊆ P ∧ s.card = coverCost L ∧
      (∀ p ∈ s, Nat.Prime p) ∧ PrimeCoverBasic.Covers s r L := by
  obtain ⟨R, hR⟩ := coverCost_attained L
  have hsub : selected R ⊆ P := by
    intro p hp
    obtain ⟨hpL, hprime, _⟩ := (mem_selected R).mp hp
    exact hsmall p hprime hpL
  obtain ⟨s, r, hs, hcard, hp, hc⟩ :=
    assignment_exists_cover_in_pool R P hP hsub (by simpa only [hR] using hroom)
  exact ⟨s, r, hs, hcard.trans hR, hp, hc⟩

/-- A finite bound on prime sizes follows from a prime-counting hypothesis,
without a primorial-extremality assumption. -/
theorem exists_optimal_cover_primes_le (L B : ℕ) (hLB : L ≤ B + 1)
    (hroom : coverCost L ≤ Nat.primeCounting B) :
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card = coverCost L ∧ (∀ p ∈ s, Nat.Prime p ∧ p ≤ B) ∧
      PrimeCoverBasic.Covers s r L := by
  obtain ⟨s, r, hs, hcard, hp, hc⟩ :=
    exists_optimal_cover_in_pool L (Nat.primesLE B)
      (fun p hp => Nat.prime_of_mem_primesLE hp)
      (fun p hp hpL => Nat.mem_primesLE.mpr ⟨by omega, hp⟩)
      (by simpa using hroom)
  exact ⟨s, r, hcard, (fun p hps => ⟨hp p hps, Nat.le_of_mem_primesLE (hs hps)⟩), hc⟩

/-- In the stated range, excluding covers using primes at most `B` excludes
all covers, even those originally using arbitrarily large singleton primes. -/
theorem coverCost_le_iff_bounded_cover (L k B : ℕ) (hLB : L ≤ B + 1)
    (hkB : k ≤ Nat.primeCounting B) :
    coverCost L ≤ k ↔
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p ∧ p ≤ B) ∧
      PrimeCoverBasic.Covers s r L := by
  constructor
  · intro hk
    obtain ⟨s, r, hcard, hp, hc⟩ :=
      exists_optimal_cover_primes_le L B hLB (hk.trans hkB)
    exact ⟨s, r, hcard.le.trans hk, hp, hc⟩
  · rintro ⟨s, r, hcard, hp, hc⟩
    exact (coverCost_le_card (fun p hps => (hp p hps).1) hc).trans hcard

/-- The polynomial prime-size normalization used in phase-counting arguments
needs only enough primes up to the interval length. -/
theorem coverCost_le_iff_primes_le_length (L k : ℕ)
    (hkL : k ≤ Nat.primeCounting L) :
    coverCost L ≤ k ↔
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p ∧ p ≤ L) ∧
      PrimeCoverBasic.Covers s r L :=
  coverCost_le_iff_bounded_cover L k L (Nat.le_succ L) hkL

/-- An elementary explicit prime-counting lower bound, using Chebyshev rather
than a prime number theorem. The constant is chosen for a simple uniform proof. -/
theorem rank_le_primeCounting_sq (k : ℕ) :
    k ≤ Nat.primeCounting (256 * k ^ 2) := by
  by_cases hk : k = 0
  · subst k
    simp
  have hk1 : 1 ≤ k := by omega
  have hx1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  let N : ℕ := 256 * k ^ 2
  have hN : (N : ℝ) = 256 * (k : ℝ) ^ 2 := by
    simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hN1 : (1 : ℝ) < (N : ℝ) := by nlinarith
  have hlog : Real.log (N : ℝ) ≤ 32 * (k : ℝ) := by
    rw [hN, show (256 : ℝ) * (k : ℝ) ^ 2 = (16 * (k : ℝ)) ^ 2 by ring,
      Real.log_pow]
    have h := Real.log_le_self (show (0 : ℝ) ≤ 16 * (k : ℝ) by positivity)
    norm_num at *
    linarith
  have hsucc : Real.log ((N : ℝ) + 1) ≤ 2 + 32 * (k : ℝ) := by
    calc
      Real.log ((N : ℝ) + 1) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log (N : ℝ) :=
        Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 + 32 * (k : ℝ) :=
        add_le_add (Real.log_le_self (by norm_num)) hlog
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hmain := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ N by positivity)
  have hprod := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ k by positivity)
  have hfrac : (k : ℝ) ≤
      ((N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1)) / Real.log (N : ℝ) := by
    apply (le_div_iff₀ (Real.log_pos hN1)).mpr
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hpi := hfrac.trans (Chebyshev.pi_ge N)
  exact_mod_cast hpi

/-- At the quadratic scale there are enough primes below the interval length
to replace every large singleton modulus. -/
theorem rank_le_primeCounting_of_sq_le {k L : ℕ} (h : 256 * k ^ 2 ≤ L) :
    k ≤ Nat.primeCounting L :=
  (rank_le_primeCounting_sq k).trans (Nat.monotone_primeCounting h)

/-- The bounded-prime test has no additional prime-counting premise once the
interval length is at least `256 k²`. This is still a covering equivalence,
not a proof that such covers do not exist. -/
theorem coverCost_le_iff_primes_le_length_of_sq_le (L k : ℕ)
    (h : 256 * k ^ 2 ≤ L) :
    coverCost L ≤ k ↔
    ∃ s : Finset ℕ, ∃ r : ℕ → ℤ,
      s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p ∧ p ≤ L) ∧
      PrimeCoverBasic.Covers s r L :=
  coverCost_le_iff_primes_le_length L k (rank_le_primeCounting_of_sq_le h)

end PrimeCoverCost
