import Submission.ThetaFamilyInteredges
import Submission.ThetaFamilyDispersion

/-!
# Finite edge counting by outer vertices and branch classes
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ThetaFamily

/-- Count edges between `A` and `B` by their endpoint in `B`. -/
theorem interedges_card_eq_sum_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (G.interedges A B).card = ∑ b ∈ B, (A.filter fun a => G.Adj a b).card := by
  classical
  simp only [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_comm

/-- Count edges by their first endpoint. -/
theorem interedges_card_eq_sum_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (G.interedges A B).card = ∑ a ∈ A, (B.filter fun b => G.Adj a b).card := by
  classical
  simp only [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]

/-- The two orientations of an undirected edge set have the same size. -/
theorem interedges_card_comm {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  letI : Std.Symm G.Adj := G.symm
  exact Rel.card_interedges_comm A B

/-- Partition the outer side by an arbitrary predicate. -/
theorem interedges_card_split_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : V → Prop)
    [DecidablePred q] :
    (G.interedges A (B.filter q)).card +
      (G.interedges A (B.filter fun b => ¬q b)).card = (G.interedges A B).card := by
  rw [interedges_card_eq_sum_right, interedges_card_eq_sum_right, interedges_card_eq_sum_right]
  exact Finset.sum_filter_add_sum_filter_not B q _

/-- If every outer vertex has fewer than `D` neighbors in `A`, the edge
count is at most `D` times the size of the outer side. -/
theorem interedges_le_of_right_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (D : ℕ)
    (hdeg : ∀ b ∈ B, (A.filter fun a => G.Adj a b).card ≤ D) :
    (G.interedges A B).card ≤ D*B.card := by
  rw [interedges_card_eq_sum_right]
  calc
    _ ≤ ∑ _b ∈ B, D := Finset.sum_le_sum hdeg
    _ = D*B.card := by simp [Nat.mul_comm]

/-- If each outer vertex sends at least a `1/p` fraction of its incident
edges to one chosen label class, then all edges are bounded by `p` times
the sum of the corresponding disjoint class-to-class edge counts. -/
theorem interedges_le_mul_sum_chosen_classes {V L : Type*}
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (label choose : V → L) (p : ℕ)
    (hconc : ∀ b ∈ B, (A.filter fun a => G.Adj a b).card ≤
      p * ((A.filter fun a => G.Adj a b).filter fun a => label a = choose b).card) :
    (G.interedges A B).card ≤ p *
      ∑ j ∈ B.image choose,
        (G.interedges (A.filter fun a => label a = j)
          (B.filter fun b => choose b = j)).card := by
  classical
  let I := B.image choose
  let f (b : V) := ((A.filter fun a => G.Adj a b).filter fun a => label a = choose b).card
  have hdecomp : (∑ j ∈ I,
      (G.interedges (A.filter fun a => label a = j)
        (B.filter fun b => choose b = j)).card) = ∑ b ∈ B, f b := by
    calc
      _ = ∑ j ∈ I, ∑ b ∈ B.filter (fun b => choose b = j), f b := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [interedges_card_eq_sum_right]
        apply Finset.sum_congr rfl
        intro b hb
        have hbj := (Finset.mem_filter.mp hb).2
        dsimp [f]
        apply congrArg Finset.card
        ext a
        simp only [Finset.mem_filter, hbj, and_comm, and_left_comm, and_assoc]
      _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun b hb => Finset.mem_image.mpr ⟨b, hb, rfl⟩) f
  rw [hdecomp, interedges_card_eq_sum_right, Finset.mul_sum]
  exact Finset.sum_le_sum hconc

/-- The summed sizes of the selected left and right classes are at most
`|A|+|B|`; repeated right labels are counted once. -/
theorem sum_chosen_class_sizes_le {V L : Type*} [DecidableEq V] [DecidableEq L]
    (A B : Finset V) (label choose : V → L) :
    (∑ j ∈ B.image choose, ((A.filter fun a => label a = j).card +
      (B.filter fun b => choose b = j).card)) ≤ A.card+B.card := by
  classical
  rw [Finset.sum_add_distrib, Finset.sum_card_fiberwise_eq_card_filter,
    Finset.sum_card_fiberwise_eq_card_filter]
  have hA : (A.filter fun a => label a ∈ B.image choose).card ≤ A.card := Finset.card_filter_le _ _
  have hB : (B.filter fun b => choose b ∈ B.image choose) = B := by
    ext b
    simp only [Finset.mem_filter]
    constructor
    · exact And.left
    · intro hb
      exact ⟨hb, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  rw [hB]
  omega

end E571ThetaFamily
