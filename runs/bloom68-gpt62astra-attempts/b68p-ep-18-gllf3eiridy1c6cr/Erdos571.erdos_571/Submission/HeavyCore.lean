import Submission.Frame

namespace E571.HeavyTools
open Finset
open scoped Classical

/-- A bipartite graph with more than `N` times its order in edges has a
nonempty subgraph of minimum degree `N` on both shores. Minimize the order
while preserving this strict inequality. The two shores can have different types. -/
theorem bip_core {α β : Type} (U : Finset α) (W : Finset β) (R : α → β → Prop) (N : ℕ)
    (hd : N * (U.card + W.card) < ∑ y ∈ W, (U.filter (fun x => R x y)).card) :
    ∃ (A : Finset α) (B : Finset β), A ⊆ U ∧ B ⊆ W ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ x ∈ A, N ≤ (B.filter (R x)).card) ∧
      (∀ y ∈ B, N ≤ (A.filter (fun x => R x y)).card) := by
  let e (A : Finset α) (B : Finset β) := ∑ y ∈ B, (A.filter (fun x => R x y)).card
  have swap (A : Finset α) (B : Finset β) : e A B = ∑ x ∈ A, (B.filter (R x)).card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm
  let P (n : ℕ) := ∃ (A : Finset α) (B : Finset β), A ⊆ U ∧ B ⊆ W ∧
    A.card + B.card = n ∧ N * n < e A B
  have hex : ∃ n, P n := ⟨_, U, W, Subset.rfl, Subset.rfl, rfl, hd⟩
  obtain ⟨A, B, hA, hB, hn, hden⟩ := Nat.find_spec hex
  refine ⟨A, B, hA, hB, ?_, ?_, ?_, ?_⟩
  · by_contra! ha
    simp [e, ha] at hden
  · by_contra! hb
    simp [e, hb] at hden
  · intro x hx; by_contra! hsmall
    have he : e (A.erase x) B + (B.filter (R x)).card = e A B := by
      rw [swap, swap A]; exact sum_erase_add _ _ hx
    have hc := card_erase_add_one hx
    have hsize : Nat.find hex = ((A.erase x).card + B.card) + 1 := by omega
    rw [hsize, Nat.mul_succ, ← he] at hden
    have hmin := Nat.find_min' hex (show P ((A.erase x).card + B.card) from
      ⟨_, _, (erase_subset ..).trans hA, hB, rfl, by omega⟩)
    omega
  · intro y hy; by_contra! hsmall
    have he : e A (B.erase y) + (A.filter (fun x => R x y)).card = e A B := sum_erase_add _ _ hy
    have hc := card_erase_add_one hy
    have hsize : Nat.find hex = (A.card + (B.erase y).card) + 1 := by omega
    rw [hsize, Nat.mul_succ, ← he] at hden
    have hmin := Nat.find_min' hex (show P (A.card + (B.erase y).card) from
      ⟨_, _, hA, (erase_subset ..).trans hB, rfl, by omega⟩)
    omega

end E571.HeavyTools
