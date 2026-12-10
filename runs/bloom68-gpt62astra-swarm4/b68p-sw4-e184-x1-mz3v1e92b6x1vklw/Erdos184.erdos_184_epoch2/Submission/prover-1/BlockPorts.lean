import Submission.BlockSpec

/-!
# A small set of ports for all dense pairs of parts

Put the vertices in a grid with `L ^ 300` rows and `L ^ 9701` columns. Within
any ordered pair of parts, classify each interedge by the two rows containing
its endpoints. A dense pair has a heavy row pair, and we keep the vertices in
those two blocks. Taking the union of these choices gives one common port set.
-/

namespace Erdos184.Blocks

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- An edge pigeonhole in a `k`-by-`b` grid. Keeping one block at each end
costs at most `b + b` vertices. No disjointness of the vertex sets is needed. -/
private lemma exists_ports_for_pair [DecidableEq V] [DecidableRel G.Adj] {k b t : ℕ} (hk : 0 < k)
    (code : V ↪ Fin k × Fin b) (D D' : Finset V)
    (hd : k * k * t ≤ (G.interedges D D').card) :
    ∃ S : Finset V, S.card ≤ b + b ∧ t ≤ (G.interedges (D ∩ S) (D' ∩ S)).card := by
  let row (x : V) := (code x).1
  let block (A : Finset V) (i : Fin k) := A.filter fun x ↦ row x = i
  have hblock (A : Finset V) (i : Fin k) : (block A i).card ≤ b := calc
    _ ≤ (univ : Finset (Fin b)).card := by
      apply card_le_card_of_injOn (fun x : V ↦ (code x).2) (fun _ _ ↦ mem_univ _)
      intro x hx y hy hxy
      exact code.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy)
    _ = b := by simp
  let tag (e : V × V) := (row e.1, row e.2)
  have hne : (univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), mem_univ _⟩
  obtain ⟨ij, _, ht⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := G.interedges D D') (f := tag) (fun _ _ ↦ mem_univ _) hne
    (by simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using hd)
  let S := block D ij.1 ∪ block D' ij.2
  refine ⟨S, (card_union_le _ _).trans (add_le_add (hblock D ij.1) (hblock D' ij.2)),
    ht.trans (card_le_card ?_)⟩
  intro e he
  obtain ⟨he, hij⟩ := mem_filter.mp he
  obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.mp he
  exact G.mem_interedges_iff.mpr
    ⟨mem_inter.mpr ⟨hx, mem_union_left _ (mem_filter.mpr ⟨hx, congrArg Prod.fst hij⟩)⟩,
     mem_inter.mpr ⟨hy, mem_union_right _ (mem_filter.mpr ⟨hy, congrArg Prod.snd hij⟩)⟩, hxy⟩

/-- A common set of port vertices retaining `L ^ 12700` interedges for every
ordered pair of distinct parts with at least `L ^ 13300` interedges. The bound
holds for all `L ≥ 2` and does not require the parts to be disjoint. The
decidability instances can be provided by `classical`. -/
theorem exists_ports [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (L : ℕ) (hL : 2 ≤ L) (hn : Fintype.card V ≤ L ^ 10001)
    (parts : Finset (Finset V)) (hparts : parts.card ≤ L ^ 4) :
    ∃ W : Finset V, W.card ≤ L ^ 9720 ∧
      ∀ D ∈ parts, ∀ D' ∈ parts, D ≠ D' → L ^ 13300 ≤ (G.interedges D D').card →
        L ^ 12700 ≤ (G.interedges (D ∩ W) (D' ∩ W)).card := by
  have hpos : 0 < L := by omega
  let k := L ^ 300
  have hk : 0 < k := pow_pos hpos 300
  let b := L ^ 9701
  have hcap : Fintype.card V ≤ Fintype.card (Fin k × Fin b) := calc
    _ ≤ L ^ 10001 := hn
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, k, b, ← pow_add]
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le hcap
  let dense := (parts ×ˢ parts).filter fun p ↦
    p.1 ≠ p.2 ∧ L ^ 13300 ≤ (G.interedges p.1 p.2).card
  have select (p : dense) : ∃ S : Finset V, S.card ≤ b + b ∧
      L ^ 12700 ≤ (G.interedges (p.val.1 ∩ S) (p.val.2 ∩ S)).card := by
    apply exists_ports_for_pair G hk code p.val.1 p.val.2
    have hscale : k * k * L ^ 12700 = L ^ 13300 := by
      dsimp only [k]; rw [← pow_add, ← pow_add]
    exact hscale.le.trans (mem_filter.mp p.property).2.2
  choose S hsize hedge using select
  let W := dense.attach.biUnion S
  have hcount : dense.attach.card ≤ L ^ 8 := calc
    _ = dense.card := card_attach
    _ ≤ (parts ×ˢ parts).card := card_filter_le _ _
    _ = parts.card * parts.card := card_product _ _
    _ ≤ L ^ 4 * L ^ 4 := Nat.mul_le_mul hparts hparts
    _ = L ^ 8 := by rw [← pow_add]
  have hcost : b + b ≤ L ^ 9702 := calc
    _ = b * 2 := (Nat.mul_two b).symm
    _ ≤ b * L := Nat.mul_le_mul_left _ hL
    _ = L ^ 9702 := by dsimp only [b]; rw [← pow_succ]
  refine ⟨W, ?_, ?_⟩
  · calc
      W.card ≤ dense.attach.card * (b + b) := card_biUnion_le_card_mul _ _ _ fun p _ ↦ hsize p
      _ ≤ L ^ 8 * L ^ 9702 := Nat.mul_le_mul hcount hcost
      _ = L ^ 9710 := by rw [← pow_add]
      _ ≤ L ^ 9720 := by apply pow_le_pow_right₀ hpos; decide
  · intro D hD D' hD' hne hd
    let p : dense := ⟨(D, D'), mem_filter.mpr ⟨mem_product.mpr ⟨hD, hD'⟩, hne, hd⟩⟩
    have hp : S p ⊆ W := subset_biUnion_of_mem S (mem_attach dense p)
    exact (hedge p).trans (card_le_card (G.interedges_mono
      (inter_subset_inter_left hp) (inter_subset_inter_left hp)))

/-- `exists_ports` with the classical decidability instances fixed as in
`RobustData.ports`; no decidability instances are needed from the caller. -/
theorem exists_ports_classical [Fintype V] (L : ℕ) (hL : 2 ≤ L) (hn : Fintype.card V ≤ L ^ 10001)
    (parts : Finset (Finset V)) (hparts : parts.card ≤ L ^ 4) :
    ∃ W : Finset V, W.card ≤ L ^ 9720 ∧
      ∀ D ∈ parts, ∀ D' ∈ parts, D ≠ D' → L ^ 13300 ≤ (G.interedges D D').card →
        L ^ 12700 ≤ (G.interedges (D ∩ W) (D' ∩ W)).card :=
  exists_ports G L hL hn parts hparts

end Erdos184.Blocks
