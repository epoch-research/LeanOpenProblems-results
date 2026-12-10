import Submission.Trident.PlaceGluing

/-!
# The head of a blue block

First place the singleton or the two leaves and their center. Then extend by any injective
low-line representatives, avoiding the head as well as the previously occupied labels.
-/

namespace Trident.Place
open SimpleGraph Finset

variable {V : Type*} {r b p : ℕ} (T : Fan r b p) (G : SimpleGraph V)

/-- The blue points of one block, and its high line (if any). The points are in `W`;
the high line avoids `F`, and is distinct from every blue point by looplessness. -/
structure Head (red : Fin r ↪ V) (W F : Finset V) (q : Block T) where
  blue : Blue T q ↪ V
  center : Center T q ↪ V
  mem (j : Blue T q) : blue j ∈ W
  fresh (z : Center T q) : center z ∉ F
  owner_adj (z : Center T q) : G.Adj (red (T.owner z.1)) (center z)
  leaf_adj (z : Center T q) (j : Blue T q) : G.Adj (blue j) (center z)

open Classical in
/-- Two eligible neighbors of a fresh center suffice in the paired case. Only nonemptiness
of the eligible pool is needed in the singleton case. -/
theorem exists_head (red : Fin r ↪ V) (W F : Finset V) (hW : W.Nonempty)
    (ht : ∀ z : Fin p, ∃ l, G.Adj (red (T.owner z)) l ∧ l ∉ F ∧ 1 < (W.filter (G.Adj l)).card)
    (q : Block T) : Nonempty (Head T G red W F q) := by
  classical
  cases q with
  | inl z =>
    obtain ⟨l,hred,hfresh,htwo⟩ := ht z
    obtain ⟨e,he⟩ := allocate (fun _ : Blue T (.inl z) => W.filter (G.Adj l))
      (fun _ => (blue_card T _).trans htwo)
    refine ⟨⟨e,⟨fun _ => l, fun a b _ => center_unique T a b⟩,fun j => (mem_filter.mp (he j)).1,
      fun _ => hfresh,?_,fun _ j => (mem_filter.mp (he j)).2.symm⟩⟩
    intro c
    have hc : c.1 = z := Sum.inl.inj c.property
    change G.Adj (red (T.owner c.1)) l
    rw [hc]; exact hred
  | inr j =>
    obtain ⟨e,he⟩ := allocate (fun _ : Blue T (.inr j) => W)
      (fun _ => (blue_single_card T _).trans hW.card_pos)
    have absurdC (z : Center T (.inr j)) : False := by have hz := z.property; contradiction
    exact ⟨⟨e,⟨fun z => (absurdC z).elim, fun z => (absurdC z).elim⟩,he,
      fun z => (absurdC z).elim,fun z => (absurdC z).elim,fun z => (absurdC z).elim⟩⟩

variable [Fintype V]

/-- Assemble a whole block from its head and representatives for the low lines. -/
theorem finish_block {red : Fin r ↪ V} {U W F : Finset V} {q : Block T}
    (H : Head T G red W F q) (hU : W ⊆ U) (hF : ∀ u ∈ W, u ∉ F)
    (lo : Lows T q ↪ V) (hjoin : ∀ a, lo a ∈ cn G (red a.1) (H.blue a.2.1))
    (hold : ∀ a, lo a ∉ F) (hb : ∀ a j, lo a ≠ H.blue j) (hc : ∀ a z, lo a ≠ H.center z) :
    ∃ e : Piece T q ↪ V, Fits T G red U q e ∧ ∀ a, e a ∉ F := by
  let f : Piece T q → V := Sum.elim H.blue (Sum.elim H.center lo)
  have h : Function.Injective f := H.blue.injective.sumElim
    (H.center.injective.sumElim lo.injective (fun z a => (hc a z).symm)) (by
      rintro j (z|a)
      · exact (H.leaf_adj z j).ne
      · exact (hb a j).symm)
  refine ⟨⟨f,h⟩,⟨fun j => hU (H.mem j),H.owner_adj,H.leaf_adj,hjoin⟩,?_⟩
  rintro (j|z|a)
  · exact hF _ (H.mem j)
  · exact H.fresh z
  · exact hold a

end Trident.Place
