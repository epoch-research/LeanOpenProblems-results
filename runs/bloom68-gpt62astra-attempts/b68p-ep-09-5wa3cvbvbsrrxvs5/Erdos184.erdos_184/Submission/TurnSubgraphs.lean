import Submission.TurnSplitting
import Submission.CyclePacking
import Submission.Classification
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! ## Forgetting the orientation without losing edges
Each directed simple cycle gives the image of the whole cycle graph. On an
edge partition this forgetful map is injective, although it is certainly not
injective on arbitrary traversals.
-/
namespace SortedTurn
open SimpleGraph E184Research Audit184 Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

namespace Cycle
variable (C : Cycle G)

private theorem around {n : ℕ} {a b : Fin (n+3)} : (cycleGraph (n+3)).Adj a b ↔
    a = b+1 ∨ b = a+1 := by rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']

def hom : cycleGraph (C.extra+3) →g G where
  toFun := C.vertex
  map_rel' := by
    intro a b hab
    rcases around.mp hab with rfl | rfl
    · exact (C.step _).symm
    · exact C.step _

/-- The subgraph with precisely the displayed vertices and cyclic edges; ambient
chords are not included. -/
def part : G.Subgraph := Subgraph.map C.hom ⊤

theorem walkPiece : WalkPiece C.part := by
  classical
  obtain ⟨u,p,hp,hall⟩ := (cycle_iff_whole_walk (cycleGraph (C.extra+3))).mp
    ⟨cycleGraph_connected (n := C.extra+2), fun v ↦ by
      convert cycleGraph_degree_three_le (n := C.extra) (v := v) using 1
      simp only [← card_neighborSet_eq_degree,
        ← Nat.card_eq_fintype_card]⟩
  exact ⟨_, p.map C.hom, hp.map C.vertex.injective, by rw [Walk.toSubgraph_map, hall]; rfl⟩

theorem mem_part {e : G.edgeSet} : e.val ∈ C.part.edgeSet ↔ e ∈ C.edges := by
  rw [part, Subgraph.edgeSet_map, Subgraph.edgeSet_top, edges, mem_image]
  constructor
  · rintro ⟨t, ht, eq⟩
    induction t using Sym2.ind with
    | h a b =>
      change s(C.vertex a, C.vertex b) = e.val at eq
      rcases around.mp (show (cycleGraph (C.extra+3)).Adj a b from ht) with rfl | rfl
      · exact ⟨_, mem_univ _, Subtype.ext (Sym2.eq_swap.trans eq)⟩
      · exact ⟨_, mem_univ _, Subtype.ext eq⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨s(j,j+1), around.mpr (Or.inr rfl), rfl⟩

end Cycle

namespace Partitions
variable {D : Finset (Cycle G)} {S : Finset G.edgeSet}

private theorem eq_of_shared (h : Partitions D S) {A B : Cycle G} (ha : A ∈ D) (hb : B ∈ D)
    {e : G.edgeSet} (hea : e ∈ A.edges) (heb : e ∈ B.edges) : A = B := by
  by_contra hn; exact disjoint_left.mp (h.disjoint ha hb hn) hea heb

theorem part_injOn (h : Partitions D S) : (D : Set (Cycle G)).InjOn Cycle.part := by
  intro A hA B hB eq
  obtain ⟨e,he⟩ := A.edges_nonempty
  exact h.eq_of_shared hA hB he (B.mem_part.mp (eq ▸ A.mem_part.mpr he))

/-- Equivalence between oriented pieces in this partition and their subgraphs. -/
def partEquiv (h : Partitions D S) : D ≃ D.image Cycle.part :=
  Equiv.ofBijective (fun A ↦ ⟨A.val.part, mem_image_of_mem _ A.property⟩) ⟨
    fun A B eq ↦ Subtype.ext (h.part_injOn A.property B.property (congrArg Subtype.val eq)), by
    intro H
    obtain ⟨C,hC,he⟩ := mem_image.mp H.property
    exact ⟨⟨C,hC⟩, Subtype.ext he⟩⟩

theorem decomposition [Fintype V] (h : Partitions D univ) : IsDecomposition G (D.image Cycle.part) := by
  classical
  apply (decomposition_iff_unique _).mpr
  intro e he
  let t : G.edgeSet := ⟨e,he⟩
  have ht : t ∈ D.biUnion Cycle.edges := h.cover ▸ mem_univ _
  obtain ⟨A,hA,hea⟩ := mem_biUnion.mp ht
  refine ⟨A.part, ⟨mem_image_of_mem _ hA, A.mem_part.mpr hea⟩, ?_⟩
  rintro H ⟨hH,heH⟩
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hH
  exact congrArg Cycle.part (h.eq_of_shared hB hA ((B.mem_part (e := t)).mp heH) hea)

end Partitions

/-- Literal `SimpleGraph.IsDecomposition`, with an oriented tour witnessing every
part. The sum is over parts, not over a possibly redundant list of witnesses. -/
theorem sorted_turn_subgraphs [Fintype V] [LinearOrder V] (G : SimpleGraph V) (he : EvenDegrees G) :
    ∃ (D : Finset G.Subgraph) (tour : D → Cycle G), IsDecomposition G D ∧
      (∀ H : D, (tour H).part = H.val) ∧ (∑ H : D, ((tour H).descents - 1)) ≤ Fintype.card V := by
  obtain ⟨P,hP,hbound⟩ := sorted_turn_partition G he
  let e := hP.partEquiv
  refine ⟨P.image Cycle.part, fun H ↦ (e.symm H).val, hP.decomposition, ?_, ?_⟩
  · intro H; exact congrArg Subtype.val (e.apply_symm_apply H)
  · rw [e.symm.sum_comp (fun C : P ↦ C.val.descents-1), sum_coe_sort P (fun C ↦ C.descents-1)]
    have := Set.ncard_le_card G.support
    rw [Nat.card_eq_fintype_card] at this
    omega

end
end SortedTurn
