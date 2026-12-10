import Submission.FrameChart

/-! # Counting two-step walks and selecting three pencils -/

open Finset SimpleGraph

namespace E713.Scale

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum over adjacent pairs in `S × T`, in either order. -/
private theorem neighbor_sum_swap (S T : Finset V) (f : V → V → ℕ) :
    (∑ x ∈ S, ∑ y ∈ G.neighborFinset x ∩ T, f x y) =
      ∑ y ∈ T, ∑ x ∈ G.neighborFinset y ∩ S, f x y := by
  have above (x : V) : T.bipartiteAbove G.Adj x = G.neighborFinset x ∩ T := by
    ext y
    simp [and_comm]
  have below (y : V) : S.bipartiteBelow G.Adj y = G.neighborFinset y ∩ S := by
    ext x
    simp [and_comm, G.adj_comm]
  simpa only [above, below] using
    sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow G.Adj (s := S) (t := T) f

private theorem neighbor_count_swap (S T : Finset V) :
    (∑ x ∈ S, (G.neighborFinset x ∩ T).card) = ∑ y ∈ T, (G.neighborFinset y ∩ S).card := by
  simpa using neighbor_sum_swap G S T (fun _ _ => 1)

/-- Ordered two-step walks counted by their middle vertex or their endpoints. -/
private theorem degree_sq_sum :
    (∑ v, G.degree v ^ 2) = ∑ v, ∑ w, (G.neighborFinset v ∩ G.neighborFinset w).card := calc
  (∑ v, G.degree v ^ 2) = ∑ v, ∑ _ ∈ G.neighborFinset v, G.degree v := by simp [pow_two]
  _ = ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w := by
    simpa only [inter_univ] using neighbor_sum_swap G univ univ (fun v _ => G.degree v)
  _ = ∑ v, ∑ w, (G.neighborFinset v ∩ G.neighborFinset w).card := by
    refine sum_congr rfl fun v _ => ?_
    simpa [inter_comm] using
      neighbor_count_swap G (G.neighborFinset v) univ

/-- An off-diagonal endpoint is either a hole or has a unique middle vertex.
On the diagonal we allow `degree v` additional walks (also valid for an isolated `v`). -/
private theorem holes_add_codegrees_le (hsq : E713.SqFree G) (v : V) :
    holes G v + (∑ w, (G.neighborFinset v ∩ G.neighborFinset w).card) ≤
      Fintype.card V + G.degree v := by
  have cell (w : V) :
      (if ¬ ∃ z, G.Adj v z ∧ G.Adj w z then 1 else 0) +
        (G.neighborFinset v ∩ G.neighborFinset w).card ≤
      1 + (if v = w then G.degree v else 0) := by
    by_cases he : v = w
    · subst w
      rw [if_pos (rfl : v = v), inter_self, card_neighborFinset_eq_degree, Nat.add_le_add_iff_right]
      split <;> decide
    by_cases hh : ¬ ∃ z, G.Adj v z ∧ G.Adj w z
    · have hempty : G.neighborFinset v ∩ G.neighborFinset w = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hh ⟨z, by simpa using hz⟩
      simp [hh, he, hempty]
    · rw [if_neg hh, zero_add, if_neg he, add_zero]
      apply card_le_one_iff.mpr
      intro x y hx hy
      obtain ⟨hxv, hxw⟩ : G.Adj v x ∧ G.Adj w x := by simpa using hx
      obtain ⟨hyv, hyw⟩ : G.Adj v y ∧ G.Adj w y := by simpa using hy
      exact (hsq hxv hxw.symm hyw hyv.symm).resolve_left he
  calc
    _ = ∑ w, ((if ¬ ∃ z, G.Adj v z ∧ G.Adj w z then 1 else 0) +
        (G.neighborFinset v ∩ G.neighborFinset w).card) := by
      simp only [sum_add_distrib, sum_boole, Nat.cast_id, holes]
    _ ≤ ∑ w : V, (1 + if v = w then G.degree v else 0) := sum_le_sum fun w _ => cell w
    _ = _ := by simp [sum_add_distrib]

/-- In a square-free graph every distinct pair has at most one common neighbor.
The degree sum on the right accounts for two-step walks returning to their starting vertex. -/
theorem holes_energy_le (hsq : E713.SqFree G) :
    (∑ v, (holes G v + G.degree v ^ 2)) ≤ (Fintype.card V) ^ 2 + ∑ v, G.degree v := calc
  _ = ∑ v, (holes G v + ∑ w, (G.neighborFinset v ∩ G.neighborFinset w).card) := by
    rw [sum_add_distrib, sum_add_distrib, degree_sq_sum G]
  _ ≤ ∑ v, (Fintype.card V + G.degree v) := sum_le_sum fun v _ => holes_add_codegrees_le G hsq v
  _ = _ := by simp [sum_add_distrib, pow_two]

/-- If deleting the degrees outside `S` twice still leaves more than `2 * |V|`,
then some vertex of `S` has at least three neighbors in `S`. -/
theorem good_frame (S : Finset V)
    (h : 2 * (∑ v ∈ Sᶜ, G.degree v) + 2 * Fintype.card V < ∑ v, G.degree v) :
    ∃ l ∈ S, 3 ≤ (G.neighborFinset l ∩ S).card := by
  by_contra! hsmall
  have hin : (∑ v ∈ S, (G.neighborFinset v ∩ S).card) ≤ S.card * 2 := calc
    _ ≤ ∑ _v ∈ S, (2 : ℕ) := sum_le_sum fun v hv => Nat.lt_succ_iff.mp (hsmall v hv)
    _ = _ := by simp
  have hcross : (∑ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card) ≤ ∑ v ∈ Sᶜ, G.degree v := by
    rw [neighbor_count_swap G S Sᶜ]
    exact sum_le_sum fun v _ => card_le_card inter_subset_left
  have hsplit : (∑ v ∈ S, G.degree v) =
      (∑ v ∈ S, (G.neighborFinset v ∩ S).card) + (∑ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff, card_neighborFinset_eq_degree]
  have htotal := S.sum_add_sum_compl (fun v => G.degree v)
  have hcard := S.card_le_univ
  omega

/-- Extract three distinct neighbors in the order of the `frameChart` hypotheses. -/
theorem three_neighbors {S : Finset V} {l : V} (h : 3 ≤ (G.neighborFinset l ∩ S).card) :
    ∃ X ∈ S, ∃ Y ∈ S, ∃ D ∈ S,
      X ≠ Y ∧ X ≠ D ∧ Y ≠ D ∧ G.Adj l X ∧ G.Adj l Y ∧ G.Adj l D := by
  obtain ⟨X, hX, Y, hY, D, hD, hXY, hXD, hYD⟩ := two_lt_card.mp h
  simp only [mem_inter, mem_neighborFinset] at hX hY hD
  exact ⟨X, hX.2, Y, hY.2, D, hD.2, hXY, hXD, hYD, hX.1, hY.1, hD.1⟩

end E713.Scale
