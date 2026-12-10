import Submission.Rigidity713.ChartDefs

/-! # Counting distinct endpoints of two-edge walks

For a fixed first vertex, the sets of *other* endpoints reached through its
neighbors are disjoint by linearity. We count the first vertex itself among
the omissions. This convention avoids any truncated subtraction in the count.
-/

open Finset SimpleGraph
open scoped Classical

namespace Rigidity713.Dense

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Vertices other than `a` that have a common neighbor with `a`. -/
noncomputable def reached (a : V) : Finset V :=
  (G.neighborFinset a).biUnion fun l => (G.neighborFinset l).erase a

/-- Unreached vertices, including the diagonal entry. -/
noncomputable def omitted (a : V) : Finset V := (reached G a)ᶜ

theorem notMem_omitted {a u : V} (h : u ∉ omitted G a) :
    u ≠ a ∧ ∃ l, G.Adj a l ∧ G.Adj u l := by
  have hu : u ∈ reached G a := by simpa [omitted] using h
  obtain ⟨l, hl, hul⟩ := mem_biUnion.mp hu
  exact ⟨(mem_erase.mp hul).1, l, (G.mem_neighborFinset _ _).mp hl,
    ((G.mem_neighborFinset _ _).mp (mem_erase.mp hul).2).symm⟩

/-- Local two-walk count: erasing the starting point from each fiber costs
exactly one, and no two of the remaining fibers overlap. -/
theorem omitted_add_neighbor_degrees (hl : Linear G) (a : V) :
    (omitted G a).card + ∑ l ∈ G.neighborFinset a, G.degree l =
      Fintype.card V + G.degree a := by
  have hd : (G.neighborFinset a : Set V).PairwiseDisjoint
      (fun l => (G.neighborFinset l).erase a) := by
    intro l hl' k hk hlk
    refine Finset.disjoint_left.mpr fun u hul huk => hlk ?_
    rcases mem_erase.mp hul with ⟨hua, hul'⟩
    exact hl hua ((G.mem_neighborFinset _ _).mp hul').symm
      ((G.mem_neighborFinset _ _).mp hl')
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp huk).2).symm
      ((G.mem_neighborFinset _ _).mp hk)
  have hf : ∑ l ∈ G.neighborFinset a, G.degree l =
      (reached G a).card + G.degree a := by
    calc
      _ = ∑ l ∈ G.neighborFinset a, (((G.neighborFinset l).erase a).card + 1) := by
        apply sum_congr rfl
        intro l hl'
        have ha : a ∈ G.neighborFinset l :=
          (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hl').symm
        simpa only [G.card_neighborFinset_eq_degree] using (card_erase_add_one ha).symm
      _ = _ := by simp [reached, card_biUnion hd, sum_add_distrib]
  rw [hf, ← add_assoc]
  exact congrArg (· + G.degree a) (card_compl_add_card (reached G a))

/-- Summing over both ends of incidences with a weight on the second end. -/
theorem sum_neighbor_weights (w : V → ℕ) :
    ∑ a, ∑ l ∈ G.neighborFinset a, w l = ∑ l, G.degree l * w l := by
  calc
    _ = ∑ l, ∑ a ∈ univ.filter (fun a => G.Adj a l), w l := by
      simp only [G.neighborFinset_eq_filter, sum_filter]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro l _
      have h : univ.filter (fun a => G.Adj a l) = G.neighborFinset l := by
        ext a; simp [G.adj_comm]
      simp [h]

/-- The ordered distinct pairs covered by the pencils, plus their omissions,
count every entry of the square exactly once (diagonal correction `∑ d`). -/
theorem second_moment_count (hl : Linear G) :
    (∑ a, (omitted G a).card) + (∑ a, G.degree a ^ 2) =
      Fintype.card V ^ 2 + ∑ a, G.degree a := by
  have h := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun a _ => omitted_add_neighbor_degrees G hl a)
  simpa only [sum_add_distrib, sum_neighbor_weights, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id, pow_two] using h

end Rigidity713.Dense
