import Submission.Energy

/-! From large additive energy to a small-doubling subset. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators Pointwise

/-- Send each pair with difference in `S` to an edge of the restricted sum graph. -/
private lemma diffs_graph_le (A S : Finset GaussianInt) :
    (∑ x ∈ S, (diffs A x : ℝ)) ≤ (↑((A ×ˢ (-A)).filter fun p ↦ p.1 + p.2 ∈ S).card : ℝ) := by
  unfold diffs
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun p ↦ (p.1, -p.2)) ?_ ?_)
  · intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mk_mem_product hx (neg_mem_neg hy), by simpa only [sub_eq_add_neg] using hd⟩
  · intro p _ q _ h
    exact Prod.ext (Prod.mk.inj h).1 (neg_injective (Prod.mk.inj h).2)

theorem energy_graph {a j : ℕ} (ha : 1 ≤ a) (A : Finset GaussianInt) (hs : A.card = 2^j)
    (he : E (3*(j:ℤ)-a) ≤ energy A) :
    ∃ B ⊆ A, E ((j:ℤ)-1000*a) ≤ (B.card:ℝ) ∧
      ((B+B).card:ℝ) ≤ E (5000*(a:ℤ)) * B.card := by
  let t := E ((j:ℤ)-a-1)
  let S := (A-A).filter fun x ↦ t ≤ (diffs A x : ℝ)
  have hA : (A.card : ℝ) = E j := by rw [hs, E_natCast]
  have hsum : (∑ x ∈ A-A, (diffs A x : ℝ)) = E j ^ 2 := by
    rw [← Nat.cast_sum, diffs_sum, Nat.cast_pow, hA]
  have hS : (S.card : ℝ) ≤ E ((a:ℤ)+1) * E j := by
    refine le_of_mul_le_mul_right ?_ (show 0 < t from E_pos _)
    calc
      _ = ∑ _ ∈ S, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (diffs A x : ℝ) := sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ A-A, (diffs A x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
      _ = _ := by rw [hsum]; simp only [t, E_pow, E_mul, E_eq]; omega
  -- Bound each difference count by the threshold off S and by #A on S.
  have hbound : energy A ≤ E j ^ 2 * t + (∑ x ∈ S, (diffs A x : ℝ)) * E j := by
    unfold S energy
    rw [← hsum, sum_mul, sum_mul, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [sq]
    split
    · have hx : (diffs A x : ℝ) ≤ E j := (Nat.cast_le.mpr (diffs_le A x)).trans_eq hA
      exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (by unfold t; positivity))
    · rename_i hx
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) (Nat.cast_nonneg _)
  have hmass : E j ^ 2 / E ((a:ℤ)+1) ≤ ∑ x ∈ S, (diffs A x : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (E_pos j)
    refine le_of_add_le_add_left (a := E j ^ 2 * t) (le_trans ?_ (he.trans hbound))
    rw [show 3*(j:ℤ)-a = 3*(j:ℤ)-a-1+1 by omega]
    apply E_sum_le <;> simp only [t, E_pow, E_div, E_mul, E_le] <;> omega
  have hk : 2 ≤ E ((a:ℤ)+1) := by rw [← E_one, E_le]; omega
  have hx : (A.card : ℝ) ≤ E ((a:ℤ)+1) * E j := by rw [hA, E_mul, E_le]; omega
  have hy : (↑(-A).card : ℝ) ≤ E ((a:ℤ)+1) * E j := by rw [card_neg]; exact hx
  obtain ⟨B, hBA, hB, hBB⟩ := rich_graph_add (E_pos j) hk hx hy hS
    (hmass.trans (diffs_graph_le A S))
  have hsize : E ((j:ℤ)-1000*a) ≤ (B.card : ℝ) := by
    refine le_trans ?_ hB
    rw [E_pow, E_div, E_le]; omega
  refine ⟨B, hBA, hsize, hBB.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsize (E_nonneg _))
  simp only [E_pow, E_mul, E_le]; omega

end Moat
