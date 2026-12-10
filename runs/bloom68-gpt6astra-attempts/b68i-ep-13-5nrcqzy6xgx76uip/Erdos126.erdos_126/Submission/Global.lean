import Submission.PrimeGram
import Submission.GramBounds
import Submission.Covering
import Submission.Height

open scoped BigOperators

namespace Erdos126Proof

/-- A partial sum in the prime-factorization logarithm formula is bounded by
its full sum. -/
theorem sum_factorization_log_le_log (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have heq : (∑ p ∈ S ∪ n.factorization.support,
      (n.factorization p : ℝ) * Real.log p) =
      ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * Real.log p := by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro p hp hnot
    simp [Finsupp.notMem_support_iff.mp hnot]
  rw [← heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p hp hnot
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

theorem cancellation_nonneg (p a b : ℕ) : 0 ≤ cancellation p a b :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

theorem cancellation_le_total {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (a b : ℕ) :
    cancellation p a b ≤ totalCancellation S a b :=
  Finset.single_le_sum (fun q _ => cancellation_nonneg q a b) hp

/-- Positivity at the real place makes the sum of the prime kernels strictly
negative away from the diagonal. -/
theorem sum_primeGram_neg {A S : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hprime : ∀ p ∈ S, p.Prime)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hsupp : Supported S (a + b)) :
    (∑ p ∈ S, primeGram A p a b) < 0 := by
  have hdpos : 0 < Nat.dist a b := Nat.dist_pos_of_ne hab
  have hds : Nat.dist a b < a + b := by
    have := hpos a ha
    have := hpos b hb
    unfold Nat.dist
    omega
  have hlog : Real.log (Nat.dist a b : ℝ) < Real.log (a + b : ℕ) :=
    Real.log_lt_log (by exact_mod_cast hdpos) (by exact_mod_cast hds)
  calc
    (∑ p ∈ S, primeGram A p a b) ≤
        ∑ p ∈ S, (((Nat.dist a b).factorization p : ℝ) * Real.log p -
          ((a + b).factorization p : ℝ) * Real.log p) :=
      Finset.sum_le_sum fun p hp =>
        primeGram_le_factorization_sub (hprime p hp) ha hb (hpos a ha) (hpos b hb) hab
    _ = (∑ p ∈ S, ((Nat.dist a b).factorization p : ℝ) * Real.log p) -
        Real.log (a + b : ℕ) := by
      rw [Finset.sum_sub_distrib, log_nat_eq_sum_of_supported hsupp]
    _ ≤ Real.log (Nat.dist a b : ℕ) - Real.log (a + b : ℕ) :=
      sub_le_sub_right (sum_factorization_log_le_log S (Nat.dist a b)) _
    _ < 0 := sub_neg.mpr hlog

/-- A uniform polynomial bound for a positive-integer set with prescribed
prime support for its restricted pairwise sums. -/
theorem positive_card_le_quartic {A S : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Supported S (a + b))
    (hs : 1 ≤ S.card) : A.card ≤ 129 * S.card ^ 4 := by
  have hbound := abstract_covering_bound A S.card heightDist (totalCancellation S) hs
    (fun a _ => heightDist_self a)
    (fun a ha b hb => heightDist_nonneg (hpos a ha) (hpos b hb))
    (fun a _ b _ => heightDist_comm a b)
    (fun a ha b hb hab => heightDist_pos (hpos a ha) (hpos b hb) hab)
    (fun a ha b hb c hc => heightDist_triangle (hpos a ha) (hpos b hb) (hpos c hc))
    (fun a _ => totalCancellation_self S a)
    (fun a ha b hb hab => totalCancellation_compare (hpos a ha) (hpos b hb) hab
      (hsupp a ha b hb hab)) ?_ ?_
  · exact_mod_cast hbound
  · intro B hBA α β hα hβ hpair
    have hposB : ∀ a ∈ B, 0 < a := fun a ha => hpos a (hBA ha)
    apply gram_card_bound B S (primeGram B) cancellation α β hα hβ
    · exact fun p hp => primeGram_psdOn B (hprime p hp)
    · exact fun p hp a ha b hb => primeGram_cancellation (hprime p hp) hposB ha hb
    · intro a ha b hb hab
      exact (sum_primeGram_neg hposB hprime ha hb hab
        (hsupp a (hBA ha) b (hBA hb) hab)).le
    · intro p hp
      exact ⟨primeSign p, fun a _ => primeSign_eq_one_or_neg_one p a,
        fun a ha b hb => primeGram_switching (hprime p hp) hposB ha hb⟩
    · intro p hp a ha
      apply primeGram_diag_le (hprime p hp) hposB ha
      intro b hb
      by_cases hab : a = b
      · subst b
        simpa using hβ
      · exact (cancellation_le_total hp a b).trans (hpair a ha b hb hab).2
    · exact fun a ha b hb hab => (hpair a ha b hb hab).1
  · intro B hBA x hx hxB δ hδ hclose hfar
    apply far_cluster_card_le A B S (primeGram A) cancellation x δ hBA hx hxB hδ
    · exact fun p hp a ha b hb => primeGram_cancellation (hprime p hp) hpos ha hb
    · exact fun a ha b hb hab => sum_primeGram_neg hpos hprime ha hb hab (hsupp a ha b hb hab)
    · intro p hp u hu v hv w hw huv huw hvw hδ' huv' huw'
      exact primeGram_fork (hprime p hp) hpos hδ' hu hv hw huv' huw'
    · exact fun y hy z hz _ => hclose y hy z hz
    · exact hfar

/-- The version allowing an empty prime support. -/
theorem positive_card_le_one_add_quartic {A S : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Supported S (a + b)) :
    A.card ≤ 1 + 129 * S.card ^ 4 := by
  by_cases hS : S.card = 0
  · have he : S = ∅ := Finset.card_eq_zero.mp hS
    have hA : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hab
      have hneg := sum_primeGram_neg hpos hprime ha hb hab (hsupp a ha b hb hab)
      simp [he] at hneg
    simpa [hS] using hA
  · have hs : 1 ≤ S.card := by omega
    exact (positive_card_le_quartic hpos hprime hsupp hs).trans (Nat.le_add_left _ _)

/-- The off-diagonal product of sums of distinct natural numbers is nonzero. -/
theorem offDiag_product_ne_zero (A : Finset ℕ) :
    (∏ ab ∈ A.offDiag, (ab.1 + ab.2)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

/-- The polynomial bound in the exact arithmetic form used in the conjecture.
Deleting zero costs at most one element. -/
theorem card_le_primeFactors_quartic (A : Finset ℕ) :
    A.card ≤ 2 + 129 * (∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card ^ 4 := by
  let P := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)
  let S := P.primeFactors
  have hP : P ≠ 0 := offDiag_product_ne_zero A
  have hpos : ∀ a ∈ A.erase 0, 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.ne_of_mem_erase ha)
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsupp : ∀ a ∈ A.erase 0, ∀ b ∈ A.erase 0, a ≠ b → Supported S (a + b) := by
    intro a ha b hb hab
    refine ⟨by have := hpos a ha; omega, ?_⟩
    intro p hp hpd
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp, ?_, hP⟩
    apply hpd.trans
    exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2) (a := (a, b))
      (Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩)
  have hbound := positive_card_le_one_add_quartic hpos hprime hsupp
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hz : 0 ∈ A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [Finset.erase_eq_of_notMem hz]
  change A.card ≤ 2 + 129 * S.card ^ 4
  omega

end Erdos126Proof
