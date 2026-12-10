import FormalConjecturesUtil

/-!
# An elementary uniform bound for avoiding prime residue classes

For a finite set of at most `k` distinct primes, any choice of one forbidden
integer residue class for each prime leaves an uncovered point in every interval
of `(k + 1)!` consecutive integers. This deliberately weak bound is independent
of the magnitudes of the primes.

The proof uses induction, in the stronger form of avoiding affine linear forms
whose leading coefficients are nonzero modulo the corresponding primes. If all
primes exceed `k`, pigeonhole suffices on `k + 1` points. Otherwise, a progression
of step a small prime avoids that prime and permits induction on the others.

The final theorem has exactly the expanded form of a Jacobsthal bound. This file
does not import or use the definitions or conjectures in `Submission.Spec`.
-/

namespace PrimeCoverBasic

/-- A nonconstant affine form modulo a prime has at most one zero among the
natural numbers strictly below that prime. -/
private lemma eq_of_dvd_affine {p i j : ℕ} {A B : ℤ}
    (hp : p.Prime) (hA : ¬ (p : ℤ) ∣ A) (hi : i < p) (hj : j < p)
    (hdi : (p : ℤ) ∣ A * (i : ℤ) + B)
    (hdj : (p : ℤ) ∣ A * (j : ℤ) + B) : i = j := by
  have hd : (p : ℤ) ∣ A * ((j : ℤ) - (i : ℤ)) := by
    convert Int.dvd_sub hdj hdi using 1
    ring
  have hd' : (p : ℤ) ∣ (j : ℤ) - (i : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_left hA
  exact (Nat.modEq_iff_dvd.mpr hd').eq_of_lt_of_lt hi hj

/-- When all the primes are large, each can exclude at most one of the candidate
points, so pigeonhole gives an uncovered point. -/
private lemma exists_avoiding_affine_of_large_primes (k : ℕ) (s : Finset ℕ)
    (A B : ℕ → ℤ) (hcard : s.card ≤ k)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (hA : ∀ p ∈ s, ¬ (p : ℤ) ∣ A p)
    (hlarge : ∀ p ∈ s, k < p) :
    ∃ i : ℕ, i < k + 1 ∧ ∀ p ∈ s, ¬ (p : ℤ) ∣ A p * (i : ℤ) + B p := by
  classical
  by_contra! h
  have hbad : ∀ i : Fin (k + 1),
      ∃ p : {p : ℕ // p ∈ s}, (p.val : ℤ) ∣ A p.val * (i.val : ℤ) + B p.val := by
    intro i
    obtain ⟨p, hps, hd⟩ := h i.val i.isLt
    exact ⟨⟨p, hps⟩, hd⟩
  choose f hf using hbad
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa using Nat.lt_succ_of_le hcard)
  apply hij
  apply Fin.ext
  have hdj := hf j
  rw [← heq] at hdj
  exact eq_of_dvd_affine (hprime (f i).val (f i).property)
    (hA (f i).val (f i).property)
    (by have := hlarge (f i).val (f i).property; omega)
    (by have := hlarge (f i).val (f i).property; omega)
    (hf i) hdj

/-- Uniform simultaneous avoidance of affine forms modulo distinct primes.
The bound depends only on the number of primes, not on their sizes or on the
coefficients. -/
theorem exists_avoiding_affine (k : ℕ) (s : Finset ℕ) (A B : ℕ → ℤ)
    (hcard : s.card ≤ k) (hprime : ∀ p ∈ s, Nat.Prime p)
    (hA : ∀ p ∈ s, ¬ (p : ℤ) ∣ A p) :
    ∃ i : ℕ, i < (k + 1).factorial ∧
      ∀ p ∈ s, ¬ (p : ℤ) ∣ A p * (i : ℤ) + B p := by
  classical
  induction k generalizing s A B with
  | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst s
      exact ⟨0, by simp, by simp⟩
  | succ k ih =>
      by_cases hsmall : ∃ p ∈ s, p ≤ k + 1
      · obtain ⟨p, hps, hple⟩ := hsmall
        have hp : p.Prime := hprime p hps
        have ht : ∃ t : ℕ, t ≤ 1 ∧ ¬ (p : ℤ) ∣ A p * (t : ℤ) + B p := by
          by_cases hb : (p : ℤ) ∣ B p
          · refine ⟨1, le_rfl, ?_⟩
            intro hd
            apply hA p hps
            simpa using dvd_sub hd hb
          · exact ⟨0, by omega, by simpa using hb⟩
        obtain ⟨t, ht, htavoid⟩ := ht
        have hcard' : (s.erase p).card ≤ k := by
          rw [Finset.card_erase_of_mem hps]
          omega
        have hprime' : ∀ q ∈ s.erase p, Nat.Prime q :=
          fun q hq => hprime q (Finset.mem_of_mem_erase hq)
        have hA' : ∀ q ∈ s.erase p, ¬ (q : ℤ) ∣ A q * (p : ℤ) := by
          intro q hq hd
          obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
          obtain hqa | hqp := (Nat.prime_iff_prime_int.mp (hprime q hqs)).dvd_mul.mp hd
          · exact hA q hqs hqa
          · apply hne
            exact ((hp.dvd_iff_eq (hprime q hqs).ne_one).mp
              (Int.natCast_dvd_natCast.mp hqp)).symm
        obtain ⟨j, hj, hjavoid⟩ := ih (s.erase p)
          (fun q => A q * (p : ℤ)) (fun q => A q * (t : ℤ) + B q)
          hcard' hprime' hA'
        refine ⟨p * j + t, ?_, ?_⟩
        · calc
            p * j + t < p * (k + 1).factorial := by
              have := hp.two_le
              nlinarith [Nat.mul_le_mul_left p (Nat.succ_le_of_lt hj)]
            _ ≤ (k + 1 + 1) * (k + 1).factorial :=
              Nat.mul_le_mul_right _ (by omega)
            _ = (k + 1 + 1).factorial := (Nat.factorial_succ (k + 1)).symm
        · intro q hqs hd
          by_cases hqp : q = p
          · subst q
            apply htavoid
            have hm : (p : ℤ) ∣ A p * (p : ℤ) * (j : ℤ) :=
              ⟨A p * (j : ℤ), by ring⟩
            convert Int.dvd_sub hd hm using 1
            push_cast
            ring
          · apply hjavoid q (Finset.mem_erase.mpr ⟨hqp, hqs⟩)
            convert hd using 1
            push_cast
            ring
      · have hlarge : ∀ p ∈ s, k + 1 < p := by
          intro p hps
          by_contra hp
          exact hsmall ⟨p, hps, by omega⟩
        obtain ⟨i, hi, havoid⟩ := exists_avoiding_affine_of_large_primes
          (k + 1) s A B hcard hprime hA hlarge
        exact ⟨i, hi.trans_le (Nat.self_le_factorial (k + 1 + 1)), havoid⟩

/-- In any interval of `(k + 1)!` consecutive integers, one can simultaneously
avoid one prescribed residue class for each of at most `k` distinct primes.
The condition `¬ (p : ℤ) ∣ a + i - r p` says precisely that `a + i` is not
congruent to the forbidden residue `r p` modulo `p`. -/
theorem exists_avoiding_residues_of_card_le (k : ℕ) (s : Finset ℕ)
    (hcard : s.card ≤ k) (hprime : ∀ p ∈ s, Nat.Prime p)
    (r : ℕ → ℤ) (a : ℤ) :
    ∃ i : ℕ, i < (k + 1).factorial ∧
      ∀ p ∈ s, ¬ (p : ℤ) ∣ a + (i : ℤ) - r p := by
  have hA : ∀ p ∈ s, ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro p hp hd
    exact (hprime p hp).not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  obtain ⟨i, hi, h⟩ := exists_avoiding_affine k s (fun _ => 1)
    (fun p => a - r p) hcard hprime hA
  refine ⟨i, hi, ?_⟩
  intro p hp
  simpa only [one_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h p hp

/-- A cardinality-indexed version of `exists_avoiding_residues_of_card_le`. -/
theorem exists_avoiding_residues (s : Finset ℕ)
    (hprime : ∀ p ∈ s, Nat.Prime p) (r : ℕ → ℤ) (a : ℤ) :
    ∃ i : ℕ, i < (s.card + 1).factorial ∧
      ∀ p ∈ s, ¬ (p : ℤ) ∣ a + (i : ℤ) - r p :=
  exists_avoiding_residues_of_card_le s.card s le_rfl hprime r a

/-- The elementary bound `(k + 1)!`, stated in the exact expanded form of
`Erdos970.IsJacobsthalBound k ((k + 1).factorial)`, without importing that
definition. In particular, the set of uniform Jacobsthal bounds is nonempty
for every `k`, including `k = 0`. -/
theorem isJacobsthalBound_factorial (k : ℕ) :
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < (k + 1).factorial ∧ (a + i).natAbs.Coprime n := by
  intro n hn hcard a
  obtain ⟨i, hi, h⟩ := exists_avoiding_residues_of_card_le k n.primeFactors
    hcard (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun _ => 0) a
  refine ⟨i, hi, Nat.coprime_of_dvd ?_⟩
  intro p hp hpd hpn
  exact h p (hp.mem_primeFactors hpn (Nat.ne_of_gt hn))
    (by simpa using (Int.natCast_dvd.mpr hpd))

end PrimeCoverBasic
