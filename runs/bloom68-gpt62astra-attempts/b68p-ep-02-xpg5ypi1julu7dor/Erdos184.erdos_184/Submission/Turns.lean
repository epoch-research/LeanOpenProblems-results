import Submission.Core
import Submission.TurnsOrient
import Submission.TurnsWords

/-! # The ordered-turn partition

Sparse parity correction followed by a sorted slot matching and a cycle decomposition
of the repaired successor permutation. No bipartiteness is assumed here. Each word
lists edge *sources*; closure is implicit. Vertices, unlike edges, may repeat.
-/
namespace EG.Turns
open Finset

/-- Output contract for the first (not necessarily bipartite) half of the theorem. -/
structure Partition (V : Finset ℕ) (E : Edges) where
  singles : Edges
  trails : List (List ℕ)
  singles_le : singles.card ≤ V.card
  nonempty : ∀ l ∈ trails, l ≠ []
  vertices : ∀ l ∈ trails, ∀ x ∈ l, x ∈ V
  edge_nodup : (trails.flatMap closedEdges).Nodup
  disjoint : Disjoint singles (trails.flatMap closedEdges).toFinset
  cover : singles ∪ (trails.flatMap closedEdges).toFinset = E
  descent_le : (trails.map descents).sum ≤ V.card

private theorem partition_from_even {V : Finset ℕ} {E A : Edges} (ho : On E V)
    (ha : A ⊆ E) (he : EvenRows V A) (hs : (E \ A).card ≤ V.card) :
    ∃ p : Partition V E, p.singles = E \ A := by
  have hoA : On A V := fun x y h => ho x y (ha h)
  obtain ⟨d,hd⟩ := orient_rows hoA (evenRows he)
  obtain ⟨L,hw,hn,eq,hc⟩ := d.words hoA
  exact ⟨{
    singles := E \ A, trails := L, singles_le := hs
    nonempty := fun l hl => (hw l hl).1
    vertices := fun l hl => (hw l hl).2
    edge_nodup := hn
    disjoint := by rw [eq]; exact sdiff_disjoint
    cover := by rw [eq]; exact sdiff_union_of_subset ha
    descent_le := hc.trans_le ((sum_le_sum hd).trans_eq (by simp)) }, rfl⟩

/-- Every finite simple graph has such a partition. Use `obtain ⟨p⟩ := partition ho`. -/
theorem partition {V : Finset ℕ} {E : Edges} (ho : On E V) : Nonempty (Partition V E) := by
  obtain ⟨A,ha,he,hs⟩ := parity_correction V E
  exact (partition_from_even ho ha he hs).nonempty

/-- With even degrees no singles are needed. -/
theorem partition_even {V : Finset ℕ} {E : Edges} (ho : On E V) (he : EvenRows V E) :
    ∃ p : Partition V E, p.singles = ∅ := by
  simpa using partition_from_even ho (Subset.rfl : E ⊆ E) he (by simp)

/-- Data-valued interface, if preferred to eliminating `partition ho` in a proof. -/
noncomputable def decompose {V : Finset ℕ} {E : Edges} (ho : On E V) : Partition V E :=
  Classical.choice (partition ho)

namespace Partition
variable {V : Finset ℕ} {E : Edges} (p : Partition V E)

/-- Convenient single-trail API for cycle erasure. -/
theorem trail_nodup {l : List ℕ} (hl : l ∈ p.trails) : (closedEdges l).Nodup :=
  (List.nodup_flatMap.mp p.edge_nodup).1 _ hl

theorem trail_subset {l : List ℕ} (hl : l ∈ p.trails) : (closedEdges l).toFinset ⊆ E := by
  intro e he; rw [← p.cover]
  exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨l,hl,List.mem_toFinset.mp he⟩))

theorem trail_on (ho : On E V) {l : List ℕ} (hl : l ∈ p.trails) : On (closedEdges l).toFinset V :=
  fun x y h => ho x y (p.trail_subset hl h)

/-- There are no empty trails, loops or undirected two-edge backtracks. -/
theorem trail_length (ho : On E V) {l : List ℕ} (hl : l ∈ p.trails) : 3 ≤ l.length := by
  have hn := p.trail_nodup hl
  have onl := p.trail_on ho hl
  have ne := p.nonempty l hl
  match l with
  | [] => contradiction
  | [x] => exact ((onl x x (by simp [closedEdges, links])).2.2 rfl).elim
  | [x,y] => simp [closedEdges, links, Sym2.eq_swap] at hn
  | _ :: _ :: _ :: _ => simp

end Partition
end EG.Turns
