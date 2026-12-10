import Submission.EG.SparseSeparator

/-! # The sparse graph step

* `peel_and_separate` gives the actual packing of long cycles, the
  short-circumference remainder, and a balanced separation of that remainder.
* `sparse_step` gives an induction-ready edge partition: the removed edges are
  covered, and the rest split disjointly onto two child supports. The supports
  overlap only on a bag of size at most `t+1`; bag edges are assigned just once.
-/

namespace EG.Sparse
open Finset

/-- The two phases, keeping both the long-cycle witnesses and the bag. -/
theorem peel_and_separate (V : Vs) (E : Ed) {t : ℕ} (ht : 1 ≤ t) :
    ∃ R D A B Z, Peeling E t R D ∧ Separation V R A B Z ∧ Z.card ≤ t+1 := by
  obtain ⟨R,D,hp⟩ := exists_peeling E t
  obtain ⟨A,B,Z,hs,hZ⟩ := exists_separation (V := V) ht hp.short
  exact ⟨R,D,A,B,Z,hp,hs,hZ⟩

private theorem mem_inside {E : Ed} {U : Vs} {x y : ℕ} :
    s(x,y) ∈ inside E U ↔ s(x,y) ∈ E ∧ x ∈ U ∧ y ∈ U := by
  classical
  simp only [inside,cross,mem_filter]
  constructor
  · rintro ⟨he,a,ha,b,hb,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨he,ha,hb⟩
    · exact ⟨he,hb,ha⟩
  · rintro ⟨he,hx,hy⟩
    exact ⟨he,x,hx,y,hy,rfl⟩

/-- Duplicate bag vertices but not bag edges: the left child receives all edges
inside `A ∪ Z`, in particular every bag-internal edge. -/
theorem Separation.split_edges {V A B Z : Vs} {E : Ed} (h : Separation V E A B Z) (hOn : On V E) :
    ∃ L H, L ∪ H = E ∧ Disjoint L H ∧ On (A ∪ Z) L ∧ On (B ∪ Z) H := by
  let L := inside E (A ∪ Z)
  have hL : L ⊆ E := filter_subset _ _
  refine ⟨L,E \ L,union_sdiff_of_subset hL,disjoint_sdiff,?_,?_⟩
  · intro x y he
    obtain ⟨he',hx,hy⟩ := mem_inside.mp he
    exact ⟨hx,hy,(hOn x y he').2.2⟩
  · intro x y he
    obtain ⟨heE,hn⟩ := mem_sdiff.mp he
    obtain ⟨hxV,hyV,hne⟩ := hOn _ _ heE
    rw [← h.partition] at hxV hyV
    have hn' : ¬ (x ∈ A ∪ Z ∧ y ∈ A ∪ Z) := fun hm => hn (mem_inside.mpr ⟨heE,hm⟩)
    have hxy : ¬ (x ∈ A ∧ y ∈ B) := fun hm => h.noEdge x hm.1 y hm.2 heE
    have hyx : ¬ (y ∈ A ∧ x ∈ B) := fun hm => h.noEdge y hm.1 x hm.2 (adj_swap heE)
    simp only [mem_union] at hn' hxV hyV ⊢
    tauto

/-- Exact sum of child orders, and the exclusive-side balance including the bag. -/
theorem Separation.child_sizes {V A B Z : Vs} {E : Ed} (h : Separation V E A B Z) :
    (A ∪ Z).card + (B ∪ Z).card = V.card + Z.card ∧
    4*max (A ∪ Z).card (B ∪ Z).card ≤ 3*V.card + 4*Z.card := by
  have hv : V.card = A.card + B.card + Z.card := by
    rw [← h.partition, card_union_of_disjoint (disjoint_union_left.mpr ⟨h.disjointAZ,h.disjointBZ⟩),
      card_union_of_disjoint h.disjointAB]
  rw [card_union_of_disjoint h.disjointAZ, card_union_of_disjoint h.disjointBZ]
  have ha := h.left_le
  have hb := h.right_le
  omega

/-- Interface for recursion on the two child supports. Edges not sent to a child
have already been paid for; `Peeling` in `peel_and_separate` certifies that those
pieces are all long simple cycles. -/
structure Split (V : Vs) (E : Ed) (t : ℕ) (U W : Vs) (L H : Ed) : Prop where
  supports : U ∪ W = V
  left_on : On U L
  right_on : On W H
  disjoint : Disjoint L H
  subset : L ∪ H ⊆ E
  short : Short (L ∪ H) t
  covered : Covers (E \ (L ∪ H)) (E.card / (t+1))
  sum_le : U.card + W.card ≤ V.card + (t+1)
  max_le : 4*max U.card W.card ≤ 3*V.card + 4*(t+1)

/-- If the bag allowance is at most 15% of the order, both child supports are at
most 90% of it. There is no rounding penalty in this integer formulation. -/
theorem Split.nine_tenths {V U W : Vs} {E L H : Ed} {t : ℕ} (h : Split V E t U W L H)
    (ht : 20*(t+1) ≤ 3*V.card) : 10*max U.card W.card ≤ 9*V.card := by
  have := h.max_le
  omega

/-- The `0.8 n` bound used for the smaller threshold in the sparse induction. -/
theorem Split.four_fifths {V U W : Vs} {E L H : Ed} {t : ℕ} (h : Split V E t U W L H)
    (ht : 20*(t+1) ≤ V.card) : 5*max U.card W.card ≤ 4*V.card := by
  have := h.max_le
  omega

/-- Greedily peel long cycles, then split the rest onto two supports. Both are
strictly smaller than `V` when the threshold allowance is small compared with `V.card`. -/
theorem sparse_step {V : Vs} {E : Ed} {t : ℕ} (hOn : On V E) (ht : 1 ≤ t) :
    ∃ U W L H, Split V E t U W L H := by
  obtain ⟨R,D,A,B,Z,hp,hs,hZ⟩ := peel_and_separate V E ht
  obtain ⟨L,H,hunion,hd,hL,hH⟩ := hs.split_edges (fun x y he => hOn x y (hp.subset he))
  obtain ⟨hsum,hmax⟩ := hs.child_sizes
  refine ⟨A ∪ Z,B ∪ Z,L,H,?_,hL,hH,hd,hunion ▸ hp.subset,hunion ▸ hp.short,hunion ▸ hp.covers,
    by omega,by omega⟩
  rw [← hs.partition]
  ext x
  simp only [mem_union]; tauto

end EG.Sparse
