import Mathlib

/-! # Selecting two columns of a dense finite bipartite graph

All codegrees count actual rows of the input graph.  The exceptional pair set in the
second moment need not be a matching, nor need it be a subset of the column product.
-/
namespace E773.TwoCols
open Finset

section Graph
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The exact set of common row neighbors of columns `n` and `q`. -/
def commonRows (M : Finset α) (T : Finset (α × β)) (n q : β) : Finset α :=
  M.filter fun m => (m,n) ∈ T ∧ (m,q) ∈ T

@[simp] theorem mem_commonRows {M : Finset α} {T : Finset (α × β)} {m : α} {n q : β} :
    m ∈ commonRows M T n q ↔ m ∈ M ∧ (m,n) ∈ T ∧ (m,q) ∈ T := mem_filter

/-- Cauchy's inequality for row degrees, with its second moment rewritten as a sum
of codegrees over ordered column pairs (including the diagonal). -/
theorem codegree_moment (M : Finset α) (S : Finset β) (T : Finset (α × β))
    (hT : T ⊆ M ×ˢ S) : T.card^2 ≤ M.card *
      ∑ p ∈ S ×ˢ S, (commonRows M T p.1 p.2).card := by
  classical
  let edge (m : α) (n : β) : ℕ := if (m,n) ∈ T then 1 else 0
  have ht : T.card = ∑ m ∈ M, ∑ n ∈ S, edge m n := calc
    _ = ((M ×ˢ S).filter (fun p => p ∈ T)).card := by
      congr 1; ext p; simp only [mem_filter]; exact ⟨fun h => ⟨hT h,h⟩, And.right⟩
    _ = _ := by rw [card_filter, sum_product]
  have hs : (∑ p ∈ S ×ˢ S, (commonRows M T p.1 p.2).card) =
      ∑ m ∈ M, (∑ n ∈ S, edge m n)^2 := by
    simp only [commonRows, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_product, sq, sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun q _ => ?_
    by_cases hn : (m,n) ∈ T <;> by_cases hq : (m,q) ∈ T <;> simp [edge, hn, hq]
  rw [ht, hs]
  exact sq_sum_le_card_mul_sum_sq

/-- An arbitrary exceptional set `B` can absorb at most `#M * #B` stars. -/
theorem select_of_budget (M : Finset α) (S : Finset β) (T : Finset (α × β))
    (B : Finset (β × β)) (H : ℕ) (hT : T ⊆ M ×ˢ S)
    (hbudget : M.card * (M.card * B.card + S.card^2 * H) < T.card^2) :
    ∃ n ∈ S, ∃ q ∈ S, (n,q) ∉ B ∧ H < (commonRows M T n q).card := by
  classical
  by_contra! h
  have hi : ∀ p ∈ S ×ˢ S, (commonRows M T p.1 p.2).card ≤
      (if p ∈ B then M.card else 0) + H := by
    intro ⟨n,q⟩ hp
    obtain ⟨hn,hq⟩ := mem_product.mp hp
    by_cases hb : (n,q) ∈ B
    · simpa only [if_pos hb] using
        (card_le_card (show commonRows M T n q ⊆ M from fun _ hx => (mem_commonRows.mp hx).1)).trans (Nat.le_add_right M.card H)
    · simpa only [if_neg hb, zero_add] using h n hn q hq hb
  have hsub : ((S ×ˢ S).filter (fun p => p ∈ B)) ⊆ B := fun _ hp => (mem_filter.mp hp).2
  have hs : (∑ p ∈ S ×ˢ S, (commonRows M T p.1 p.2).card) ≤ M.card * B.card + S.card^2 * H := calc
    _ ≤ ∑ p ∈ S ×ˢ S, ((if p ∈ B then M.card else 0) + H) := sum_le_sum hi
    _ = M.card * ((S ×ˢ S).filter (fun p => p ∈ B)).card + S.card^2 * H := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_product, sq]; rw [mul_comm M.card]
    _ ≤ _ := by gcongr
  exact hbudget.not_ge ((codegree_moment M S T hT).trans (Nat.mul_le_mul_left _ hs))

/-- Absolute-density form of the graph selection.  The number of exceptional pairs
is controlled on the same absolute `Y²` scale as the edge count. -/
theorem select_of_sparse (M : Finset α) (S : Finset β) (T : Finset (α × β))
    (B : Finset (β × β)) {Y K : ℕ} (hY : 0 < Y) (hK : 0 < K)
    (hM : M.card ≤ 2*Y) (hS : S.card ≤ 2*Y) (hT : T ⊆ M ×ˢ S)
    (hdense : Y^2 ≤ K*T.card) (hsparse : 32*K^2*B.card ≤ Y^2) :
    ∃ n ∈ S, ∃ q ∈ S, (n,q) ∉ B ∧ Y ≤ 32*K^2*(commonRows M T n q).card := by
  let H := Y / (32*K^2)
  have hcut : 32*K^2*H ≤ Y := Nat.mul_div_le ..
  have hsmall : 32*K^2*(M.card * (M.card * B.card + S.card^2 * H)) ≤ 12*Y^4 := calc
    _ ≤ 32*K^2*((2*Y) * ((2*Y)*B.card + (2*Y)^2 * H)) := by gcongr
    _ = 4*Y^2*(32*K^2*B.card) + 8*Y^3*(32*K^2*H) := by ring
    _ ≤ 4*Y^2*Y^2 + 8*Y^3*Y := by gcongr
    _ = 12*Y^4 := by ring
  have hlarge : 32*Y^4 ≤ 32*K^2*T.card^2 := calc
    _ = 32*(Y^2)^2 := by ring
    _ ≤ 32*(K*T.card)^2 := by gcongr
    _ = _ := by ring
  have hbudget : M.card * (M.card * B.card + S.card^2 * H) < T.card^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 32*K^2)
    have hy : 0 < Y^4 := pow_pos hY 4
    omega
  obtain ⟨n,hn,q,hq,hb,hrows⟩ := select_of_budget M S T B H hT hbudget
  refine ⟨n,hn,q,hq,hb, ?_⟩
  exact le_of_lt <| by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (by positivity)).mp hrows

end Graph
end E773.TwoCols
