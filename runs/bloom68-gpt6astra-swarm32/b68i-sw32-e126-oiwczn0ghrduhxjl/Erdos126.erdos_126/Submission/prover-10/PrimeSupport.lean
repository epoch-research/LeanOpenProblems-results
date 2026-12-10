import FormalConjecturesUtil

/-!
# Prime support of off-diagonal pair sums

The sum of two distinct natural numbers is positive. Consequently the product of all
such sums from a finite set is positive, even when the set contains zero or has fewer
than two elements. Its prime support is exactly the union of the pair-sum supports.
-/

namespace Nat

/-- The prime support of a finite product of nonzero natural numbers is the union of
its factors' prime supports. -/
lemma primeFactors_prod_eq_biUnion {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    (∏ i ∈ s, g i).primeFactors = s.biUnion (fun i => (g i).primeFactors) := by
  ext p
  simp only [Finset.mem_biUnion, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpdvd, _⟩
    obtain ⟨i, hi, hpi⟩ := hp.prime.exists_mem_finset_dvd hpdvd
    exact ⟨i, hi, hp, hpi, hg i hi⟩
  · rintro ⟨i, hi, hp, hpi, _⟩
    exact ⟨hp, hpi.trans (Finset.dvd_prod_of_mem g hi),
      Finset.prod_ne_zero_iff.mpr hg⟩

end Nat

namespace Erdos126

/-- An off-diagonal pair of natural numbers has positive sum. -/
lemma add_pos_of_mem_offDiag {A : Finset ℕ} {z : ℕ × ℕ} (hz : z ∈ A.offDiag) :
    0 < z.1 + z.2 := by
  have hne : z.1 ≠ z.2 := (Finset.mem_offDiag.mp hz).2.2
  omega

/-- An off-diagonal pair of natural numbers cannot have sum zero. -/
lemma add_ne_zero_of_mem_offDiag {A : Finset ℕ} {z : ℕ × ℕ} (hz : z ∈ A.offDiag) :
    z.1 + z.2 ≠ 0 :=
  (add_pos_of_mem_offDiag hz).ne'

/-- The off-diagonal pair-sum product is positive for every finite set of naturals. -/
lemma offDiag_sum_prod_pos (A : Finset ℕ) :
    0 < ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b) := by
  apply Finset.prod_pos
  intro z hz
  exact add_pos_of_mem_offDiag hz

/-- The off-diagonal pair-sum product is nonzero for every finite set of naturals. -/
lemma offDiag_sum_prod_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 :=
  (offDiag_sum_prod_pos A).ne'

/-- The product has precisely the primes occurring in at least one off-diagonal sum. -/
lemma offDiag_sum_prod_primeFactors (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors =
      A.offDiag.biUnion (fun z => (z.1 + z.2).primeFactors) := by
  apply Nat.primeFactors_prod_eq_biUnion
  intro z hz
  exact add_ne_zero_of_mem_offDiag hz

/-- Each off-diagonal sum's prime support is contained in that of the whole product. -/
lemma primeFactors_add_subset_offDiag_sum_prod {A : Finset ℕ} {z : ℕ × ℕ}
    (hz : z ∈ A.offDiag) :
    (z.1 + z.2).primeFactors ⊆ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors := by
  rw [offDiag_sum_prod_primeFactors]
  exact Finset.subset_biUnion_of_mem (fun z => (z.1 + z.2).primeFactors) hz

/-- A version of prime-support containment with separate membership hypotheses. -/
lemma add_primeFactors_subset_offDiag_sum_prod {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆ (∏ ⟨x, y⟩ ∈ A.offDiag, (x + y)).primeFactors :=
  primeFactors_add_subset_offDiag_sum_prod (A := A) (z := (a, b))
    (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

end Erdos126
