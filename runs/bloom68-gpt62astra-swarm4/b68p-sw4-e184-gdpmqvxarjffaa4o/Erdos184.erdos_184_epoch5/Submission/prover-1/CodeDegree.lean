import Submission.HighminBase

/-! # Minimum degree of the high-codegree graph -/

open Finset SimpleGraph

namespace Erdos184.Highmin

open scoped Classical in
/-- A large minimum degree forces many distinct endpoints of high codegree at every vertex. -/
theorem codeG_degree {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hK : 64 ≤ k) (hN : Fintype.card V ≤ 2 * k ^ 1000) (hd : ∀ v, k ^ 999 ≤ G.degree v)
    (x : V) : 6 * k ^ 997 ≤ (codeG G (k ^ 100)).degree x := by
  let c (y : V) := ((G.neighborFinset x) ∩ (G.neighborFinset y)).card
  let J := codeG G (k ^ 100)
  let N := Fintype.card V
  -- Count walks x-z-y by their middle vertex rather than their endpoint.
  have walks : ∑ y, c y = ∑ z ∈ G.neighborFinset x, G.degree z := by
    calc
      ∑ y, c y = ∑ y : V, ∑ z ∈ G.neighborFinset x, (if G.Adj z y then 1 else 0 : ℕ) := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← card_filter]
        exact congrArg Finset.card (by ext z; simp [G.adj_comm])
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ ↦ (G.degree_eq_sum_if_adj (R := ℕ) z).symm
  have lower : k ^ 1998 ≤ ∑ y, c y := calc
    k ^ 1998 = k ^ 999 * k ^ 999 := by
      simpa only [Nat.reduceAdd] using pow_add k 999 999
    _ ≤ G.degree x * k ^ 999 := Nat.mul_le_mul_right _ (hd x)
    _ = ∑ _z ∈ G.neighborFinset x, k ^ 999 := by simp
    _ ≤ ∑ z ∈ G.neighborFinset x, G.degree z := sum_le_sum fun z _ ↦ hd z
    _ = _ := walks.symm
  -- Only the diagonal and the J-neighbors can contribute more than k^100 apiece.
  have cap (y : V) : c y ≤ N := card_le_univ _
  have pointwise (y : V) : c y ≤ (if x = y then N else 0) + k ^ 100 +
      (if y ∈ J.neighborFinset x then N else 0) := by
    by_cases hxy : x = y
    · rw [if_pos hxy]
      exact (cap y).trans (by omega)
    · rw [if_neg hxy, zero_add]
      by_cases hy : y ∈ J.neighborFinset x
      · rw [if_pos hy]
        exact (cap y).trans (Nat.le_add_left ..)
      · rw [if_neg hy, add_zero]
        exact Nat.le_of_not_le fun h ↦ hy ((J.mem_neighborFinset x y).2 ⟨hxy, h⟩)
  have upper : ∑ y, c y ≤ N * (1 + k ^ 100 + J.degree x) := calc
    ∑ y, c y ≤ ∑ y : V, ((if x = y then N else 0) + k ^ 100 +
        (if y ∈ J.neighborFinset x then N else 0)) := sum_le_sum fun y _ ↦ pointwise y
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_ite_mem_eq,
        sum_const, card_univ, nsmul_eq_mul, card_neighborFinset_eq_degree, N, mul_add, mul_one]
      ac_rfl
  have hk : 0 < k := by omega
  have hquot : k ^ 998 ≤ 2 * (1 + k ^ 100 + J.degree x) := by
    refine Nat.le_of_mul_le_mul_left (c := k ^ 1000) ?_ (pow_pos hk _)
    calc
      k ^ 1000 * k ^ 998 = k ^ 1998 := by
        simpa only [Nat.reduceAdd] using (pow_add k 1000 998).symm
      _ ≤ N * (1 + k ^ 100 + J.degree x) := lower.trans upper
      _ ≤ (2 * k ^ 1000) * (1 + k ^ 100 + J.degree x) := Nat.mul_le_mul_right _ hN
      _ = _ := by ac_rfl
  have hscale : 64 * k ^ 997 ≤ k ^ 998 := calc
    64 * k ^ 997 ≤ k * k ^ 997 := Nat.mul_le_mul_right _ hK
    _ = k ^ 998 := by
      simpa only [Nat.reduceAdd] using (pow_succ' k 997).symm
  have h100 : k ^ 100 ≤ k ^ 997 := pow_le_pow_right' hk (by decide : 100 ≤ 997)
  have h1 : 1 ≤ k ^ 997 := one_le_pow₀ hk
  change 6 * k ^ 997 ≤ J.degree x
  omega

end Erdos184.Highmin
