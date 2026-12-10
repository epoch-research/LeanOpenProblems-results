import Submission.NonFano.TwinQuotBase

/-!
# Edge accounting for the complete-block quotient

All covers below are covers of **unordered** edges. A partial block has a
present entry `(x,y)` and a missing entry `(a,b)`. Inspect `(a,y)`: either row
`x` differs from row `a` at `y`, or column `y` differs from column `b` at `a`.
In either case one within-class neighborhood disagreement pays for the entire
block (at most 81 entries). Covers need not be disjoint.
-/

namespace NonFano.TwinQuotient

open Finset SimpleGraph
open scoped symmDiff

variable {V : Type*} [DecidableEq V]

private lemma card_cover_le {ι α : Type*} [DecidableEq α] (I : Finset ι) (f : ι → Finset α)
    (k : ℕ) (hf : ∀ i ∈ I, (f i).card ≤ k) : (I.biUnion f).card ≤ I.card * k :=
  card_biUnion_le.trans (I.sum_le_card_nsmul _ _ hf)

/-- Forget the orientation of the entries of a rectangular block. -/
private def rectangle (A B : Finset V) : Finset (Sym2 V) :=
  (A ×ˢ B).image (fun q => s(q.1, q.2))

private lemma rectangle_mem {A B : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    s(x,y) ∈ rectangle A B :=
  mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx, hy⟩, rfl⟩

private lemma rectangle_comm (A B : Finset V) : rectangle A B = rectangle B A := by
  have incl (C E : Finset V) : rectangle C E ⊆ rectangle E C := by
    intro e he
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    rw [Sym2.eq_swap]
    exact rectangle_mem hy hx
  exact Subset.antisymm (incl A B) (incl B A)

private lemma card_rectangle (A B : Finset V) : (rectangle A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product A B)

variable {T : Finset V} {S : V → Finset V}

private def edgeBlock (e : Sym2 (Class T S)) : Finset (Sym2 V) :=
  Sym2.lift ⟨fun A B => rectangle A.val B.val, fun A B => rectangle_comm A.val B.val⟩ e

private def completeCover (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (S : V → Finset V) : Finset (Sym2 V) := (quotient G T S).edgeFinset.biUnion edgeBlock

private lemma card_completeCover (p : NinePartition T S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (completeCover G T S).card ≤ (quotient G T S).edgeFinset.card * 81 := by
  apply card_cover_le
  intro e _
  induction e using Sym2.inductionOn with
  | _ A B =>
    exact (card_rectangle A.val B.val).trans_eq (by rw [p.class_card A, p.class_card B])

private def withinCover (T : Finset V) (S : V → Finset V) : Finset (Sym2 V) :=
  T.biUnion fun x => (S x).image (fun y => s(x,y))

private lemma card_withinCover (p : NinePartition T S) : (withinCover T S).card ≤ T.card * 9 :=
  card_cover_le _ _ _ fun x hx => card_image_le.trans_eq (p.block_card x hx)

variable [Fintype V]

private def outsideCover (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset (Sym2 V) :=
  (univ \ T).biUnion (fun x => G.incidenceFinset x)

private lemma card_outsideCover (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (D : ℕ) (hD : ∀ x, G.degree x ≤ D) : (outsideCover G T).card ≤ (univ \ T).card * D :=
  card_cover_le _ _ _ fun x _ => (G.card_incidenceFinset_eq_degree x).le.trans (hD x)

/-- A disagreement witness only needs to pay for a block when its third vertex
also survives. In particular no size or coherence outside `T` is used. -/
private def diffCover (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (S : V → Finset V) : Finset (Sym2 V) :=
  T.biUnion fun w => (S w).biUnion fun z =>
    (((G.neighborFinset w) ∆ (G.neighborFinset z)) ∩ T).biUnion fun v => rectangle (S w) (S v)

private lemma charge (G : SimpleGraph V) [DecidableRel G.Adj] {w z v x y : V}
    (hw : w ∈ T) (hz : z ∈ S w) (hv : v ∈ T) (hyes : G.Adj w v) (hno : ¬ G.Adj z v)
    (hx : x ∈ S w) (hy : y ∈ S v) : s(x,y) ∈ diffCover G T S := by
  have hd : v ∈ (G.neighborFinset w) ∆ (G.neighborFinset z) :=
    mem_symmDiff.mpr (Or.inl ⟨(G.mem_neighborFinset _ _).mpr hyes,
      fun h => hno ((G.mem_neighborFinset _ _).mp h)⟩)
  exact mem_biUnion.mpr ⟨w, hw, mem_biUnion.mpr ⟨z, hz, mem_biUnion.mpr
    ⟨v, mem_inter.mpr ⟨hd, hv⟩, rectangle_mem hx hy⟩⟩⟩

private lemma incomplete_mem (p : NinePartition T S) (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : G.Adj x y)
    (hpartial : ¬ ∀ a ∈ S x, ∀ b ∈ S y, G.Adj a b) : s(x,y) ∈ diffCover G T S := by
  push Not at hpartial
  obtain ⟨a, ha, b, hb, hab⟩ := hpartial
  by_cases hay : G.Adj a y
  · rw [Sym2.eq_swap]
    exact charge G hy hb (p.block_subset x hx ha) hay.symm (fun h => hab h.symm)
      (p.mem_block y hy) ((p.agree x hx a ha).symm ▸ p.mem_block x hx)
  · exact charge G hx ha hy hxy hay (p.mem_block x hx) (p.mem_block y hy)

private lemma card_diffCover (p : NinePartition T S) (G : SimpleGraph V) [DecidableRel G.Adj]
    (d0 : ℕ) (hδ : ∀ w ∈ T, ∀ z ∈ S w, ((G.neighborFinset w) ∆ (G.neighborFinset z)).card ≤ d0) :
    (diffCover G T S).card ≤ T.card * (9 * (d0 * 81)) := by
  apply card_cover_le
  intro w hw
  rw [← p.block_card w hw]
  apply card_cover_le
  intro z hz
  let J := ((G.neighborFinset w) ∆ (G.neighborFinset z)) ∩ T
  have hJ : J.card ≤ d0 := (card_le_card inter_subset_left).trans (hδ w hw z hz)
  apply le_trans (card_cover_le J _ 81 ?_) (Nat.mul_le_mul_right 81 hJ)
  intro v hv
  exact (card_rectangle (S w) (S v)).trans_eq (by
    rw [p.block_card w hw, p.block_card v (mem_inter.mp hv).2])

private lemma edge_cover (p : NinePartition T S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset ⊆ (completeCover G T S ∪ outsideCover G T) ∪ (withinCover T S ∪ diffCover G T S) := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have hxy : G.Adj x y := mem_edgeFinset.mp he
    simp only [mem_union]
    by_cases hx : x ∈ T
    · by_cases hy : y ∈ T
      · by_cases hs : S x = S y
        · exact Or.inr (Or.inl (mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ (hs ▸ p.mem_block y hy)⟩))
        · by_cases hfull : ∀ a ∈ S x, ∀ b ∈ S y, G.Adj a b
          · let A : Class T S := ⟨S x, mem_image_of_mem S hx⟩
            let B : Class T S := ⟨S y, mem_image_of_mem S hy⟩
            have hAB : (quotient G T S).Adj A B := ⟨fun h => hs (congrArg Subtype.val h), hfull⟩
            exact Or.inl (Or.inl (mem_biUnion.mpr ⟨s(A,B), mem_edgeFinset.mpr hAB,
              rectangle_mem (p.mem_block x hx) (p.mem_block y hy)⟩))
          · exact Or.inr (Or.inr (incomplete_mem p G hx hy hxy hfull))
      · exact Or.inl (Or.inr (mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩,
          (G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_right_iff.mpr hxy)⟩))
    · exact Or.inl (Or.inr (mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩,
        (G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_left_iff.mpr hxy)⟩))

/-- Finite edge-loss bound. The complete-block term has coefficient exactly 81;
the three error terms pay for discarded vertices, within-class edges, and
incomplete interclass blocks, respectively. -/
theorem edge_bound (G : SimpleGraph V) [DecidableRel G.Adj] (p : NinePartition T S) (D d0 : ℕ)
    (hD : ∀ w, G.degree w ≤ D)
    (hδ : ∀ w ∈ T, ∀ z ∈ S w, ((G.neighborFinset w) ∆ (G.neighborFinset z)).card ≤ d0) :
    G.edgeFinset.card ≤ 81 * (quotient G T S).edgeFinset.card + (univ \ T).card * D +
      9 * T.card + 729 * T.card * d0 := by
  calc
    _ ≤ _ := card_le_card (edge_cover p G)
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (card_completeCover p G) (card_outsideCover G T D hD))
      (Nat.add_le_add (card_withinCover p) (card_diffCover p G d0 hδ))
    _ = _ := by ring

end NonFano.TwinQuotient
