import Submission.Normalization

/-!
Exact consequences of record criticality for certified prime deletion.
A covering by classes from which primes can be removed must have many classes.
This is a lower bound on the number of classes, not the upper bound that would
be needed to settle the original conjecture.
-/

namespace Bounds126

/-- A cardinality-preserving reduction with a certified deleted prime set
inherits the quantitative critical bound. -/
theorem powerCritical_deleted_support {k r : ℕ} {A B C : Finset ℕ}
    (hA : IsPowerCritical k r A) {T : Finset ℕ}
    (hT : T ⊆ (pairProd A).primeFactors) (hcard : C.card = B.card)
    (hsupport : (pairProd C).primeFactors ⊆ (pairProd A).primeFactors \ T) :
    B.card ^ k * 2 ^ T.card ≤ A.card ^ k := by
  have hTr : T.card ≤ r := by
    have h := Finset.card_le_card hT
    change T.card ≤ pairCount A at h
    simpa only [hA.2.1] using h
  have hC : pairCount C ≤ r - T.card := by
    have h := Finset.card_le_card hsupport
    rw [Finset.card_sdiff_of_subset hT] at h
    change pairCount C ≤ pairCount A - T.card at h
    simpa only [hA.2.1] using h
  have hb := hA.2.2 (r - T.card) (Nat.sub_le r _) C hC
  have he : r - (r - T.card) = T.card := by omega
  simpa only [hcard, he] using hb

/-- Covering a critical set by `m` classes, each preserving its cardinality
under reduction to prime budget `q`, forces `2^(r-q) ≤ m^k`. -/
theorem powerCritical_cover_bound {ι : Type*} {k r q : ℕ} {A : Finset ℕ}
    (hA : IsPowerCritical k r A) (hq : q ≤ r)
    (I : Finset ι) (B : ι → Finset ℕ)
    (hcover : A ⊆ I.biUnion B)
    (hreduced : ∀ i ∈ I, ∃ C : Finset ℕ, C.card = (B i).card ∧ pairCount C ≤ q) :
    2 ^ (r - q) ≤ I.card ^ k := by
  have hsize : A.card ≤ I.card * maxCard q := by
    apply (Finset.card_le_card hcover).trans
    apply Finset.card_biUnion_le.trans
    have hsum := I.sum_le_card_nsmul (fun i => (B i).card) (maxCard q) ?_
    · simpa using hsum
    · intro i hi
      obtain ⟨C, hc, hC⟩ := hreduced i hi
      exact le_maxCard ⟨C, hc, hC⟩
  have hsizepow : A.card ^ k ≤ I.card ^ k * maxCard q ^ k := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hsize k
  obtain ⟨C, hC, hqC⟩ := maxCard_attained q
  have hrecord := hA.2.2 q hq C hqC
  rw [hC] at hrecord
  have hproduct : maxCard q ^ k * 2 ^ (r - q) ≤ maxCard q ^ k * I.card ^ k := by
    exact hrecord.trans (by simpa only [mul_comm] using hsizepow)
  exact Nat.le_of_mul_le_mul_left hproduct (pow_pos (maxCard_pos q) k)

/-- A support-level version of the covering bound. Every deleted prime must
be certified for every class; agreement of a different coefficient encoding
alone is not such a certificate. -/
theorem powerCritical_deleted_support_cover {ι : Type*} {k r : ℕ} {A : Finset ℕ}
    (hA : IsPowerCritical k r A) {T : Finset ℕ}
    (hT : T ⊆ (pairProd A).primeFactors) (I : Finset ι) (B : ι → Finset ℕ)
    (hcover : A ⊆ I.biUnion B)
    (hreduced : ∀ i ∈ I, ∃ C : Finset ℕ, C.card = (B i).card ∧
      (pairProd C).primeFactors ⊆ (pairProd A).primeFactors \ T) :
    2 ^ T.card ≤ I.card ^ k := by
  have hTr : T.card ≤ r := by
    have h := Finset.card_le_card hT
    change T.card ≤ pairCount A at h
    simpa only [hA.2.1] using h
  have hb := powerCritical_cover_bound hA (Nat.sub_le r T.card) I B hcover ?_
  · have he : r - (r - T.card) = T.card := by omega
    simpa only [he] using hb
  · intro i hi
    obtain ⟨C, hc, hC⟩ := hreduced i hi
    refine ⟨C, hc, ?_⟩
    have h := Finset.card_le_card hC
    rw [Finset.card_sdiff_of_subset hT] at h
    change pairCount C ≤ pairCount A - T.card at h
    simpa only [hA.2.1] using h

end Bounds126
