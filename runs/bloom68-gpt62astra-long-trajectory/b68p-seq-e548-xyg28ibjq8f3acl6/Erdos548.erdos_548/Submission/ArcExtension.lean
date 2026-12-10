import Submission.TreeFamilies

/-!
# Adding a root above a family

With parent `x` and forbidden neighbor `y`, grant a child `w` on the parent
side and delete `y` on the child side. These faces have the same ground.
Summing over the forbidden neighbors lets the release budget recover the
cost of their deletion.
-/

open Finset

namespace Erdos548.Lists

private theorem card_erase_budget {V : Type} [DecidableEq V] {N : Finset V} {y : V}
    (hy : y ∈ N) : ((N.erase y).card : ℚ) + 1 = N.card := by
  exact_mod_cast card_erase_add_one hy

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem neighbors_erase_subset (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.neighborFinset x).erase y ⊆ ground x y := by
  refine erase_subset_erase y ?_
  intro w hw
  exact mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp hw).ne.symm, mem_univ w⟩

/-- A child success on the triple-erased ground gives a parent success after granting `w`. -/
private theorem grant_le_child (D : PrefixLaw V) (G : SimpleGraph V) (A : V → Fam V)
    (x y w : V) (hxw : G.Adj x w) :
    D.d ((ground x y).erase w) (grant (above G A x) w) ≤ D.d ((ground w x).erase y) (A w) := by
  have hg : (ground x y).erase w = (ground w x).erase y := by
    unfold ground
    rw [erase_right_comm (a := y) (b := w), erase_right_comm (a := x) (b := w)]
  rw [← hg]
  apply D.anti
  intro S hS hA
  have hw : w ∉ S := fun h => notMem_erase w _ (hS h)
  exact ⟨w, mem_insert_self w S, hxw, by simpa only [erase_insert hw] using hA⟩

/-- The receive budget for a single arc, with each granted term charged to a deletion. -/
private theorem receive_above (D : PrefixLaw V) (b : Budgets D) (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : V → Fam V) (hA : ∀ x, Up (A x)) (x y : V)
    (hy : y ∈ G.neighborFinset x) :
    ((G.neighborFinset x).card : ℚ) * D.d (ground x y) (above G A x) ≤
      1 + ∑ w ∈ (G.neighborFinset x).erase y, D.d ((ground w x).erase y) (A w) := by
  have h := b.receive (ground x y) (above G A x) ((G.neighborFinset x).erase y)
    (up_above G A hA x) (neighbors_erase_subset G x y)
  rw [card_erase_budget hy] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum fun w hw => ?_))
  exact grant_le_child D G A x y w ((G.mem_neighborFinset x w).mp (mem_of_mem_erase hw))

/-- Sum over forbidden neighbors of `x`, reversing the two indices before using release. -/
private theorem outgoing_le_incoming (D : PrefixLaw V) (b : Budgets D) (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : V → Fam V) (hA : ∀ x, Up (A x)) (x : V) :
    (∑ y ∈ G.neighborFinset x, D.d (ground x y) (above G A x)) ≤
      1 + ∑ w ∈ G.neighborFinset x, D.d (ground w x) (A w) := by
  set N := G.neighborFinset x
  by_cases he : N = ∅
  · simp [he]
  have hd : 0 < (N.card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hdel (w : V) (hw : w ∈ N) :
      (∑ y ∈ N.erase w, D.d ((ground w x).erase y) (A w)) ≤
        (N.card : ℚ) * D.d (ground w x) (A w) := by
    rw [← card_erase_budget hw, show ground w x = ground x w from erase_right_comm]
    exact b.release _ _ _ (hA w) (neighbors_erase_subset G x w)
  refine le_of_mul_le_mul_left (a := (N.card : ℚ)) ?_ hd
  rw [mul_sum, mul_add, mul_one, mul_sum]
  calc
    (∑ y ∈ N, (N.card : ℚ) * D.d (ground x y) (above G A x)) ≤
        ∑ y ∈ N, (1 + ∑ w ∈ N.erase y, D.d ((ground w x).erase y) (A w)) :=
      sum_le_sum fun y hy => receive_above D b G A hA x y hy
    _ = (N.card : ℚ) + ∑ w ∈ N, ∑ y ∈ N.erase w, D.d ((ground w x).erase y) (A w) := by
      rw [sum_add_distrib]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact sum_comm' (by simp [mem_erase, and_assoc, and_left_comm, ne_comm])
    _ ≤ _ := add_le_add le_rfl (sum_le_sum hdel)

/-- Adding a parent above each root costs at most one unit of total failure per vertex. -/
theorem total_above (D : PrefixLaw V) (b : Budgets D) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : V → Fam V) (hA : ∀ x, Up (A x)) :
    total D G (above G A) ≤ (Fintype.card V : ℚ) + total D G A := by
  calc
    total D G (above G A) ≤ ∑ x, (1 + ∑ w ∈ G.neighborFinset x, D.d (ground w x) (A w)) :=
      sum_le_sum fun x _ => outgoing_le_incoming D b G A hA x
    _ = _ := by
      rw [sum_add_distrib, total]
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
      congr 1
      exact sum_comm' (by simp [G.adj_comm])

end Erdos548.Lists
