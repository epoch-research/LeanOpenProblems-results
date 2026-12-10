import Submission.Bulk
import Submission.Global
import Submission.Groups
import Submission.Stitch

/-!
# Linear cost of retiring a positive fraction of a dense vertex set

The global argument in `GlobalInduction` charges a cycle through vertices of
current degrees `d` by the sum of `d^(-1-1/20000)` over its vertices. Cycles
of charge at least one cost only linearly many pieces in total. Otherwise a
Pósa endpoint set and its small closed neighborhood lie on one light cycle.
In a neighborhood of order `s` above a fixed cutoff, at least `s/4` of the
endpoints must have degree at least `s^0.9999`, all within the neighborhood.
It suffices to exhaust the incident edges of `s/10` such vertices for linear
cost: these vertices are then permanently removed from the graph.

To do this, reserve a biclique-free subset of the edges while preserving
large degrees at the candidate vertices. `Bulk` packs most of the remaining
edges, leaving at most `s^1.9`. Among the candidates, `Groups` finds many
low-residual-degree terminals partitioned into few classes; distinct members
of a class have high reservoir codegree. `Stitch` covers the residual edges
at those terminals, joining batches of disjoint segments through fresh
common neighbors. The unused reservoir is inexpensive by `sparse_pack`: in
a biclique-free graph the dense local configuration is already impossible at
large orders, so the same global argument works without dense retirement.
-/

namespace EG
open Finset
universe u

private theorem card_on_le {V : Type*} [DecidableEq V] {W : Finset V} {E : ES V}
    (h : On W E) : E.card ≤ W.card * W.card := by
  let pairs := (W ×ˢ W).image (fun p => s(p.1, p.2))
  have hsub : E ⊆ pairs := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      exact mem_image.mpr ⟨(x,y), mem_product.mpr (h.endpoints_mem he), rfl⟩
  exact (card_le_card hsub).trans ((card_image_le).trans (card_product W W).le)

/-- A local packing retiring at least a tenth of the vertices. -/
theorem dense_retire : ∃ C : ℕ, DenseRetire.{u} C := by
  obtain ⟨N₁, reservoir⟩ := Reservoir.exists_sparse.{u}
  obtain ⟨C₂, N₂, bulkpack⟩ := bulk.{u}
  obtain ⟨N₃, group⟩ := grouped.{u}
  obtain ⟨C₄, N₄, joinpack⟩ := stitch.{u}
  obtain ⟨C₅, cleanup⟩ := sparse_pack.{u}
  let N := N₁ + N₂ + N₃ + N₄
  refine ⟨max N (C₂+C₄+C₅), ?_⟩
  intro V _ _ W E X onE hX hsize degX
  classical
  by_cases hN : N ≤ W.card
  · obtain ⟨R,hR,freeR,degR⟩ := reservoir W E X (by dsimp [N] at hN; omega) onE hX degX
    obtain ⟨B,hB,packB,remB⟩ := bulkpack W (E \ R) (onE.subset sdiff_subset) (by dsimp [N] at hN; omega)
    let F := (E \ R) \ B
    have subF : F ⊆ E \ R := sdiff_subset
    have onF : On W F := onE.subset (subF.trans sdiff_subset)
    have onR := onE.subset hR
    obtain ⟨T,hTX,tsize,k,hk,col,hcol,degF,codeg⟩ := group W X F R onF onR hX hsize
      (by dsimp [N] at hN; omega) remB degR
    obtain ⟨A,hA,packA,covers⟩ := joinpack W T F R k col onF onR
      (disjoint_left.mpr fun {_} he hr => (mem_sdiff.mp (subF he)).2 hr) (hTX.trans hX)
      (by dsimp [N] at hN; omega) remB hk hcol degF codeg
    have packL := cleanup W (R \ A) (onR.subset sdiff_subset) (freeR.mono sdiff_subset)
    have packAL := packA.union packL disjoint_sdiff
    have d : Disjoint B (A ∪ (R \ A)) := by
      apply disjoint_left.mpr
      intro e hb he
      have hnr := (mem_sdiff.mp (hB hb)).2
      rcases mem_union.mp he with ha | hr
      · rcases mem_union.mp (hA ha) with hf | hr
        · exact (mem_sdiff.mp hf).2 hb
        · exact hnr hr
      · exact hnr (mem_sdiff.mp hr).1
    have pk := packB.union packAL d
    refine ⟨B ∪ (A ∪ (R \ A)), ?_, pk.mono ?_, T, hTX, tsize, ?_⟩
    · exact union_subset (hB.trans sdiff_subset) (union_subset
        (hA.trans (union_subset (subF.trans sdiff_subset) hR)) (sdiff_subset.trans hR))
    · rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..)
    · intro x hx w he
      by_cases hb : s(x,w) ∈ B
      · exact mem_union_left _ hb
      apply mem_union_right
      by_cases ha : s(x,w) ∈ A
      · exact mem_union_left _ ha
      by_cases hr : s(x,w) ∈ R
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hr, ha⟩)
      · exact mem_union_left _ (covers x hx w (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he, hr⟩, hb⟩))
  · have hle : W.card ≤ max N (C₂+C₄+C₅) := (Nat.le_of_lt (Nat.lt_of_not_ge hN)).trans (le_max_left ..)
    exact ⟨E, Subset.rfl, (pack_singles onE).mono ((card_on_le onE).trans (Nat.mul_le_mul_right _ hle)),
      X, Subset.rfl, by omega, fun _ _ _ he => he⟩

/-- Uniform linear bound for packing the full edge set. -/
theorem linear_pack : ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (W : Finset V) (E : ES V), On W E → Pack E (K * W.card) := by
  obtain ⟨C,hr⟩ := dense_retire.{u}
  exact global_of_retire hr

end EG
