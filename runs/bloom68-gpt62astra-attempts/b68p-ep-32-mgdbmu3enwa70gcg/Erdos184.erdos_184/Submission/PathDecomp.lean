import Submission.PathDecompPack
import Submission.RoughPath

/-!
# A path-only linear edge partition

Every finite simple graph admits an exact partition into at most `2 * |V|`
nonempty simple paths. The proof uses rotations and reserved path starts; it
does not assume the Lovász path/cycle theorem. `Weighted184.Rough.pathPartition`
gives precisely the input expected by rough stripping, with no closed blocks.
-/

open SimpleGraph

universe u
namespace Weighted184.PathDecomp
variable {V : Type u} [Fintype V]

/-- Nonempty simple paths, with pairwise disjoint edge sets and full coverage.
The indexing type `Fin k` also allows the empty graph's empty partition. -/
theorem exists_path_partition (G : SimpleGraph V) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i)),
      k ≤ 2 * Fintype.card V ∧ (∀ i, (p i).IsPath ∧ 0 < (p i).length) ∧
      (∀ i j, i ≠ j → Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet) ∧
      (∀ e ∈ G.edgeSet, ∃ i, e ∈ (p i).toSubgraph.edgeSet) := by
  classical
  obtain ⟨D, he, hcard⟩ := exists_inventory G
  let F := D.filter (fun a => a.edges ≠ 0)
  have hf : inventory F = G.edgeFinset.val := by
    rw [← he]
    dsimp only [inventory, F]
    rw [Multiset.bind_filter]
    apply Multiset.bind_congr
    intro a _
    by_cases h : a.edges = 0 <;> simp [h]
  let L := F.toList
  let f := fun a : Strand G => a.path.edges
  have hL : ((L.flatMap f) : Multiset (Sym2 V)) = G.edgeFinset.val := by
    rw [← Multiset.coe_bind, show (L : Multiset (Strand G)) = F from Multiset.coe_toList _]
    exact hf
  have hn : (L.flatMap f).Nodup := Multiset.coe_nodup.mp (hL ▸ G.edgeFinset.nodup)
  have hd (i j : Fin L.length) (hij : i ≠ j) : (f (L.get i)).Disjoint (f (L.get j)) := by
    have hp := List.pairwise_iff_get.mp (List.nodup_flatMap.mp hn).2
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact hp i j hl
    · exact (hp j i hl).symm
  refine ⟨L.length, fun i => (L.get i).start, fun i => (L.get i).stop, fun i => (L.get i).path,
    ?_, ?_, ?_, ?_⟩
  · rw [show L.length = F.card from Multiset.length_toList _]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hcard
  · intro i
    refine ⟨(L.get i).simple, ?_⟩
    have hi : L.get i ∈ F := Multiset.mem_toList.mp (L.get_mem i)
    have hnz : (L.get i).edges ≠ 0 := (Multiset.mem_filter.mp hi).2
    apply Nat.pos_of_ne_zero
    intro hz
    exact hnz (Multiset.card_eq_zero.mp (by simpa [Strand.edges] using hz))
  · intro i j hij
    apply Set.disjoint_left.mpr
    simpa only [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, f] using List.disjoint_left.mp (hd i j hij)
  · intro e hem
    have hm : e ∈ (L.flatMap f : List _) := by
      change e ∈ ((L.flatMap f) : Multiset (Sym2 V))
      rw [hL]
      exact mem_edgeFinset.mpr hem
    obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact ⟨i, by simpa only [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using hmem⟩

end Weighted184.PathDecomp

namespace Weighted184.Rough

/-- Unconditional path-partition input for the Conlon–Fox–Sudakov rough strip. -/
theorem pathPartition : PathPartition.{u} := by
  classical
  refine ⟨2, ?_⟩
  intro V _ G
  obtain ⟨k, a, b, p, hcount, hp, hd, hc⟩ := PathDecomp.exists_path_partition G
  exact ⟨∅, k, a, b, p, by simp [Packing], by simpa using hcount, fun i => (hp i).1,
    fun _ => by simp [used], hd, fun e he => Or.inr (hc e he)⟩

end Weighted184.Rough
