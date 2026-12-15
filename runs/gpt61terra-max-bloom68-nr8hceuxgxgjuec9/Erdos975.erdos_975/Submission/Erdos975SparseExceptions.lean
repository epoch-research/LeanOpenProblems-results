import Submission.Erdos975LocalModel

/-!
# Sparse exceptions from pairwise-disjoint replacement factors

These lemmas isolate a finite arithmetic step in the strengthened local-data
model.  The analytic choice of the factors is not formalized here.
-/

open Finset

namespace Erdos975SparseExceptions

/-- If a divisor of the replacement value was not a divisor of the original,
then some prime of that divisor lies in the replacement factor. -/
theorem exceptional_prime (f r s : ℕ → ℕ) (q n : ℕ) (hq : q ≠ 0)
    (hr : r n ∣ f n) (hdiv : q ∣ r n * s n) (hnot : ¬ q ∣ f n) :
    ∃ p, p ∈ q.primeFactors ∧ p ∣ s n := by
  have hnc : ¬ q.Coprime (s n) := by
    intro hc
    exact hnot (dvd_trans (hc.dvd_of_dvd_mul_right hdiv) hr)
  obtain ⟨p, hp, hpq, hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact ⟨p, hp.mem_primeFactors hpq hq, hps⟩

/-- Replacement factors coprime across distinct indices can create at most
one new occurrence for each prime dividing the modulus. -/
theorem exceptional_indices_card (f r s : ℕ → ℕ) (q : ℕ) (I : Finset ℕ) (hq : q ≠ 0)
    (hr : ∀ n, r n ∣ f n)
    (hcop : ∀ n k, n ≠ k → (s n).Coprime (s k)) :
    (I.filter (fun n ↦ q ∣ r n * s n ∧ ¬ q ∣ f n)).card ≤
      q.primeFactors.card := by
  classical
  let E := I.filter (fun n ↦ q ∣ r n * s n ∧ ¬ q ∣ f n)
  have hex : ∀ n : E, ∃ p, p ∈ q.primeFactors ∧ p ∣ s n.val := by
    intro n
    have hn := (Finset.mem_filter.mp n.property).2
    exact exceptional_prime f r s q n.val hq (hr n.val) hn.1 hn.2
  let W : E → q.primeFactors := fun n ↦ ⟨Classical.choose (hex n),
    (Classical.choose_spec (hex n)).1⟩
  change E.card ≤ q.primeFactors.card
  apply Finset.card_le_card_of_injective (f := W)
  intro n k hw
  apply Subtype.ext
  by_contra hne
  have hp : (W n).val.Prime := Nat.prime_of_mem_primeFactors (W n).property
  have hpn : (W n).val ∣ s n.val := (Classical.choose_spec (hex n)).2
  have hpk : (W n).val ∣ s k.val := by
    have hk : (W k).val ∣ s k.val := (Classical.choose_spec (hex k)).2
    have heq := congrArg Subtype.val hw
    rwa [heq]
  exact ((Nat.Prime.not_coprime_iff_dvd).2 ⟨(W n).val, hp, hpn, hpk⟩)
    (hcop n.val k.val hne)

/-- A global modulus-by-modulus upper comparison, uniform in the cutoff. -/
theorem replacement_count_le_original_add_primeFactors
    (f r s : ℕ → ℕ) (q : ℕ) (I : Finset ℕ) (hq : q ≠ 0)
    (hr : ∀ n, r n ∣ f n)
    (hcop : ∀ n k, n ≠ k → (s n).Coprime (s k)) :
    (I.filter (fun n ↦ q ∣ r n * s n)).card ≤
      (I.filter (fun n ↦ q ∣ f n)).card + q.primeFactors.card := by
  classical
  let D := I.filter (fun n ↦ q ∣ r n * s n)
  have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun n ↦ q ∣ f n)
  have hfirst : (D.filter (fun n ↦ q ∣ f n)).card ≤
      (I.filter (fun n ↦ q ∣ f n)).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, D] at hn ⊢
    exact ⟨hn.1.1, hn.2⟩
  have hsecond : (D.filter (fun n ↦ ¬ q ∣ f n)).card ≤ q.primeFactors.card := by
    have heq : D.filter (fun n ↦ ¬ q ∣ f n) =
        I.filter (fun n ↦ q ∣ r n * s n ∧ ¬ q ∣ f n) := by
      ext n
      simp [D, and_assoc]
    rw [heq]
    exact exceptional_indices_card f r s q I hq hr hcop
  change D.card ≤ _
  omega

/-- Even across arbitrary indices, the *set of observed residue classes*
for the replacement sequence has at most the original root count plus the
number of distinct prime divisors of the modulus. -/
theorem replacement_residues_le_original_add_primeFactors
    (f r s : ℕ → ℕ) (q : ℕ) (I : Finset ℕ) (hq : q ≠ 0)
    (hr : ∀ n, r n ∣ f n)
    (hcop : ∀ n k, n ≠ k → (s n).Coprime (s k))
    (hperiod : ∀ n, q ∣ f n → q ∣ f (n % q)) :
    ((I.filter (fun n ↦ q ∣ r n * s n)).image (fun n ↦ n % q)).card ≤
      ((range q).filter (fun n ↦ q ∣ f n)).card + q.primeFactors.card := by
  classical
  let D := I.filter (fun n ↦ q ∣ r n * s n)
  let F := D.filter (fun n ↦ q ∣ f n)
  let E := D.filter (fun n ↦ ¬ q ∣ f n)
  have hroot : (F.image (fun n ↦ n % q)).card ≤
      ((range q).filter (fun n ↦ q ∣ f n)).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    have hn' := (Finset.mem_filter.mp hn).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)), hperiod n hn'⟩
  have hexc : E.card ≤ q.primeFactors.card := by
    have heq : E = I.filter (fun n ↦ q ∣ r n * s n ∧ ¬ q ∣ f n) := by
      ext n
      simp [E, D, and_assoc]
    rw [heq]
    exact exceptional_indices_card f r s q I hq hr hcop
  have hsplit : F ∪ E = D := by
    exact Finset.filter_union_filter_not_eq _ _
  change (D.image (fun n ↦ n % q)).card ≤ _
  calc
    (D.image (fun n ↦ n % q)).card =
        ((F.image (fun n ↦ n % q)) ∪ (E.image (fun n ↦ n % q))).card := by
          rw [← Finset.image_union, hsplit]
    _ ≤ (F.image (fun n ↦ n % q)).card + (E.image (fun n ↦ n % q)).card :=
          Finset.card_union_le _ _
    _ ≤ ((range q).filter (fun n ↦ q ∣ f n)).card + q.primeFactors.card :=
          Nat.add_le_add hroot (Finset.card_image_le.trans hexc)


/-- If newly introduced primes have at most two original root classes,
then every prime modulus still has at most three observed classes. -/
theorem prime_observed_residues_le_three
    (f r s : ℕ → ℕ) (p : ℕ) (I : Finset ℕ) (hp : p.Prime)
    (hr : ∀ n, r n ∣ f n)
    (hcop : ∀ n k, n ≠ k → (s n).Coprime (s k))
    (hperiod : ∀ n, p ∣ f n → p ∣ f (n % p))
    (hroot3 : ((range p).filter (fun n ↦ p ∣ f n)).card ≤ 3)
    (hselected : (∃ n, p ∣ s n) →
      ((range p).filter (fun n ↦ p ∣ f n)).card ≤ 2) :
    ((I.filter (fun n ↦ p ∣ r n * s n)).image (fun n ↦ n % p)).card ≤ 3 := by
  classical
  by_cases hs : ∃ n, p ∣ s n
  · have h := replacement_residues_le_original_add_primeFactors f r s p I
      hp.ne_zero hr hcop hperiod
    rw [hp.primeFactors, Finset.card_singleton] at h
    have h2 := hselected hs
    omega
  · have hsub : (I.filter (fun n ↦ p ∣ r n * s n)).image (fun n ↦ n % p) ⊆
        (range p).filter (fun n ↦ p ∣ f n) := by
      intro a ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      have hdiv := (Finset.mem_filter.mp hn).2
      have hf : p ∣ f n := by
        by_contra hnot
        obtain ⟨q, hq, hqs⟩ := exceptional_prime f r s p n hp.ne_zero (hr n) hdiv hnot
        have heq : q = p := by simpa [hp.primeFactors] using hq
        subst q
        exact hs ⟨n, hqs⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), hperiod n hf⟩
    exact (Finset.card_le_card hsub).trans hroot3



/-- One and two replacement primes above the cutoff have exactly the same
small divisors, irrespective of the size of the base. -/
theorem one_two_same_small (n r P p q : ℕ) (hr : 0 < r)
    (hP : P.Prime) (hp : p.Prime) (hq : q.Prime)
    (hnP : n < P) (hnp : n < p) (hnq : n < q) :
    (r * P).divisors.filter (fun d ↦ d ≤ n) =
      (r * (p * q)).divisors.filter (fun d ↦ d ≤ n) := by
  rw [Erdos975StrongModel.arbitrary_single_small n r P hr hP hnP,
    Erdos975StrongModel.arbitrary_double_small n r p q hr hp hq hnp hnq]

/-- When the base lies below the cutoff, the one-prime middle is empty
and the two-prime middle has two copies of its divisor set. -/
theorem one_two_middle_counts (n r P p q : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (hP : P.Prime) (hp : p.Prime) (hq : q.Prime)
    (hnP : n < P) (hnp : n < p) (hnq : n < q) (hpq : p ≠ q)
    (hlargeP : n * n < r * P) (hlargepq : n * n < r * (p * q)) :
    ((r * P).divisors.filter (fun d ↦ n < d ∧ n < (r * P) / d)).card = 0 ∧
    ((r * (p * q)).divisors.filter
      (fun d ↦ n < d ∧ n < (r * (p * q)) / d)).card = 2 * r.divisors.card := by
  have hempty : (r.divisors.filter (fun d ↦ n < d)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro d hd
    have hle : d ≤ r := Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1
    omega
  have hPnot : ¬ P ∣ r := Nat.not_dvd_of_pos_of_lt hr (lt_of_le_of_lt hrn hnP)
  have hpnot : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt hr (lt_of_le_of_lt hrn hnp)
  have hqnot : ¬ q ∣ r := Nat.not_dvd_of_pos_of_lt hr (lt_of_le_of_lt hrn hnq)
  constructor
  · have h := Erdos975StrongModel.arbitrary_single_middle n r P hr hP hnP hPnot hlargeP
    simpa [hempty] using h
  · have h := Erdos975StrongModel.arbitrary_double_middle n r p q hr hp hq hnp hnq
      hpnot hqnot hpq hlargepq
    simpa [hempty] using h

#print axioms exceptional_prime
#print axioms exceptional_indices_card
#print axioms replacement_count_le_original_add_primeFactors
#print axioms replacement_residues_le_original_add_primeFactors
#print axioms prime_observed_residues_le_three
#print axioms one_two_same_small
#print axioms one_two_middle_counts

end Erdos975SparseExceptions
