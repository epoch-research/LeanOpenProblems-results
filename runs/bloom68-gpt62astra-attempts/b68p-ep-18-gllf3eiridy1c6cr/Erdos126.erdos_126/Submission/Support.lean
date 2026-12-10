import Submission.Gap

/-!
# Bounds from prime support

Writing a positive integer as a product over its allowed primes bounds both
common denominators and the size of its largest prime-power component.
-/

namespace Erdos126Aux

private theorem eq_prod_components {S : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hsupp : d.primeFactors ⊆ S) : d = ∏ p ∈ S, p ^ d.factorization p :=
  (Nat.prod_factorization_pow_eq_self hd.ne').symm.trans
    (d.factorization.prod_of_support_subset hsupp (· ^ ·) fun p _ => pow_zero p)

/-- Bounded positive integers supported on `S` have a common multiple at most `D ^ S.card`. -/
theorem common_den_bound (T S : Finset ℕ) (D : ℕ) (hD : 0 < D)
    (hpos : ∀ d ∈ T, 0 < d) (hbound : ∀ d ∈ T, d ≤ D)
    (hsupp : ∀ d ∈ T, d.primeFactors ⊆ S) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ D ^ S.card ∧ ∀ d ∈ T, d ∣ Q := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨1, Nat.zero_lt_one, Nat.succ_le_of_lt (pow_pos hD _), by simp⟩
  choose a ha hmax using fun p : ℕ => T.exists_max_image (fun d => d.factorization p) hT
  refine ⟨∏ p ∈ S, p ^ (a p).factorization p, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun p _ => Nat.ordProj_pos (a p) p
  · exact S.prod_le_pow_card _ D fun p _ =>
      (Nat.ordProj_le p (hpos _ (ha p)).ne').trans (hbound _ (ha p))
  · intro d hd
    rw [eq_prod_components (hpos d hd) (hsupp d hd)]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (hmax p d hd)

/-- At least one component is as large as the geometric mean, expressed without roots. -/
theorem large_component (S : Finset ℕ) (d : ℕ) (hd : 0 < d) (hS : S.Nonempty)
    (hsupp : d.primeFactors ⊆ S) : ∃ p ∈ S, d ≤ (p ^ d.factorization p) ^ S.card := by
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun q => q ^ d.factorization q) hS
  exact ⟨p, hp, (eq_prod_components hd hsupp).le.trans (S.prod_le_pow_card _ _ hmax)⟩

end Erdos126Aux
