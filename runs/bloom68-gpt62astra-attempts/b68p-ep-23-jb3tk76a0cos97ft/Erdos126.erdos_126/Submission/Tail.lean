import Submission.Budget
import Submission.Weights

/-! # Bounding a star by the prime budgets on its opposite edges -/

namespace E126

private theorem log_eq_factor_sum (n : ℕ) (S : Finset ℕ) (hs : n.primeFactors ⊆ S) :
    Real.log n = ∑ q ∈ S, (n.factorization q : ℝ) * Real.log q := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ hs _ (by simp)

/-- The sum has all its prime factors in `S`, while omitting factors of the gap
can only decrease its log-factorization sum. -/
theorem sum_excess_pos (S : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a + b).primeFactors ⊆ S) : 0 < ∑ q ∈ S, excess q a b := by
  have hgap : (∑ q ∈ S, ((gap a b).factorization q : ℝ) * Real.log q) ≤ Real.log (gap a b) := by
    rw [log_eq_factor_sum (gap a b) (S ∪ (gap a b).primeFactors) Finset.subset_union_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun q _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  have hg : 0 < gap a b := by unfold gap; omega
  have hlt : gap a b < a + b := by unfold gap; omega
  simp only [excess, sub_mul, Finset.sum_sub_distrib, sub_pos]
  rw [← log_eq_factor_sum (a + b) S hs]
  exact hgap.trans_lt (Real.log_lt_log (Nat.cast_pos.mpr hg) (Nat.cast_lt.mpr hlt))

/-- If every edge from `x` to `B` has weight at least `u` at the same prime,
the budgets at the other primes limit the number of vertices in `B`. -/
theorem star_card_bound (B S : Finset ℕ) (p x : ℕ) {D u : ℝ} (hp : p ∈ S)
    (hprime : ∀ q ∈ S, Nat.Prime q) (hx : 0 < x) (hpos : ∀ b ∈ B, 0 < b)
    (hD : ∀ b ∈ B, ∀ c ∈ B, ht b c ≤ D) (hDlog : Real.log 2 ≤ D) (hu : 0 < u)
    (hscale : D = 4 * S.card * u) (hs : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b+c).primeFactors ⊆ S)
    (hw : ∀ b ∈ B, u ≤ wt p x b) : B.card ≤ 8 * S.card ^ 2 + 1 := by
  classical
  by_cases hsmall : B.card ≤ 1
  · omega
  let m : ℝ := B.card
  let r : ℝ := S.card
  have hm : 0 < m := Nat.cast_pos.mpr (by omega : 0 < B.card)
  have hD0 : 0 ≤ D := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hDlog
  let total (q : ℕ) := ∑ bc ∈ B.offDiag, excess q bc.1 bc.2
  have htotal : 0 ≤ ∑ q ∈ S, total q := by
    dsimp only [total]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro bc hbc
    obtain ⟨hb, hc, hne⟩ := Finset.mem_offDiag.mp hbc
    exact (sum_excess_pos S (hpos _ hb) (hpos _ hc) hne (hs _ hb _ hc hne)).le
  have hdef : total p ≤ -(m * (m - 1) * u) := calc
    total p ≤ B.offDiag.card • (-u) := by
      apply Finset.sum_le_card_nsmul
      intro bc hbc
      obtain ⟨hb, hc, hne⟩ := Finset.mem_offDiag.mp hbc
      exact localDeficit (hprime _ hp) hx (hpos _ hb) (hpos _ hc) hne hu (hw _ hb) (hw _ hc)
    _ = _ := by rw [nsmul_eq_mul, Finset.offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul,
                  Nat.cast_sub (by omega : 1 ≤ B.card), Nat.cast_one, mul_neg]
  have hrest : (∑ q ∈ S.erase p, total q) ≤ r * (m * (2 * D)) := calc
    _ ≤ (S.erase p).card • (m * (2 * D)) := by
      apply Finset.sum_le_card_nsmul
      intro q hq
      exact (localBudget B q (hprime q (Finset.mem_of_mem_erase hq)) D hpos hD hD0).trans
        (mul_le_mul_of_nonneg_left (by linarith only [hDlog]) hm.le)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) (by positivity)
  rw [← Finset.add_sum_erase S total hp] at htotal
  change D = 4 * r * u at hscale
  have hmul : (m - 1) * (m * u) ≤ (8 * r ^ 2) * (m * u) := calc
    _ = m * (m - 1) * u := by ring
    _ ≤ r * (m * (2 * D)) := by linarith only [htotal, hdef, hrest]
    _ = _ := by rw [hscale]; ring
  have hreal := sub_le_iff_le_add.mp (le_of_mul_le_mul_right hmul (mul_pos hm hu))
  dsimp only [m, r] at hreal
  exact_mod_cast hreal

end E126
