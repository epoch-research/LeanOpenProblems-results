import Submission.PathIF
import Submission.Orient
import Submission.EvenForest

/-!
# Projecting ordered transitions from the transitive bipartite lift

The edge `s(x, y)` with `x < y` has just one lift: it joins the left copy of `x`
with the right copy of `y`. The right copy has the dual order, so increasing
transitions on that side project to decreasing comparisons on original vertices.
-/

namespace EG184

universe u
variable {V : Type u}

open SimpleGraph Equiv
open scoped Classical

private abbrev LiftV (V : Type u) := V ⊕ₗ Vᵒᵈ

private def proj : LiftV V → V
  | Sum.inlₗ x => x
  | Sum.inrₗ y => OrderDual.ofDual y

private def high : LiftV V → Bool
  | Sum.inlₗ _ => false
  | Sum.inrₗ _ => true

private def liftAdj [LinearOrder V] (G : SimpleGraph V) : LiftV V → LiftV V → Prop
  | Sum.inlₗ x, Sum.inrₗ y => G.Adj x (OrderDual.ofDual y) ∧ x < OrderDual.ofDual y
  | Sum.inrₗ y, Sum.inlₗ x => G.Adj x (OrderDual.ofDual y) ∧ x < OrderDual.ofDual y
  | _, _ => False

private def liftGraph [LinearOrder V] (G : SimpleGraph V) : SimpleGraph (LiftV V) where
  Adj := liftAdj G
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) h <;> exact h⟩

private theorem lift_adj_facts [LinearOrder V] {G : SimpleGraph V} {a b : LiftV V}
    (h : (liftGraph G).Adj a b) :
    G.Adj (proj a) (proj b) ∧ high b = !(high a) ∧
      (if high a then proj b < proj a else proj a < proj b) := by
  rcases a with a | a <;> rcases b with b | b
  · exact False.elim h
  · exact ⟨h.1, rfl, h.2⟩
  · exact ⟨h.1.symm, rfl, h.2⟩
  · exact False.elim h

private theorem proj_lt_of_same_side [LinearOrder V] {a b : LiftV V}
    (hs : high a = high b) (hlt : a < b) :
    if high a then proj b < proj a else proj a < proj b := by
  rcases a with a | a <;> rcases b with b | b
  · exact Sum.Lex.inl_lt_inl_iff.mp hlt
  · cases hs
  · cases hs
  · exact (Sum.Lex.inr_lt_inr_iff (α := V) (β := Vᵒᵈ) (a := a) (b := b)).mp hlt

private theorem eq_of_proj_side {a b : LiftV V} (hp : proj a = proj b)
    (hs : high a = high b) : a = b := by
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl hp
  · cases hs
  · cases hs
  · exact congrArg Sum.inr (show a = b from hp)

/-- Put a lift edge in its canonical order, left endpoint first. -/
private theorem lift_edge_rep [LinearOrder V] {G : SimpleGraph V} {z : Sym2 (LiftV V)}
    (hz : z ∈ (liftGraph G).edgeSet) :
    ∃ x y : V, G.Adj x y ∧ x < y ∧
      z = s(Sum.inlₗ x, Sum.inrₗ (OrderDual.toDual y)) := by
  induction z using Sym2.ind with | h a b =>
    rcases a with a | a <;> rcases b with b | b
    · exact False.elim hz
    · exact ⟨a, OrderDual.ofDual b, hz.1, hz.2, rfl⟩
    · exact ⟨b, OrderDual.ofDual a, hz.1, hz.2, Sym2.eq_swap⟩
    · exact False.elim hz

private theorem proj_injOn_edges [LinearOrder V] (G : SimpleGraph V) :
    Set.InjOn (Sym2.map proj) (liftGraph G).edgeSet := by
  intro a ha b hb h
  obtain ⟨x, y, _, hxy, rfl⟩ := lift_edge_rep ha
  obtain ⟨z, w, _, hzw, rfl⟩ := lift_edge_rep hb
  change s(x, y) = s(z, w) at h
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hxy.not_gt hzw).elim

private theorem image_lift_edges [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    (liftGraph G).edgeFinset.image (Sym2.map proj) = G.edgeFinset := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, y, hxy, _, rfl⟩ := lift_edge_rep (mem_edgeFinset.mp he)
    exact mem_edgeFinset.mpr hxy
  · induction z using Sym2.ind with | h x y =>
      intro hz
      have hxy : G.Adj x y := mem_edgeFinset.mp hz
      rcases lt_or_gt_of_ne hxy.ne with h | h
      · exact Finset.mem_image.mpr ⟨s(Sum.inlₗ x, Sum.inrₗ (OrderDual.toDual y)),
          mem_edgeFinset.mpr ⟨hxy, h⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨s(Sum.inlₗ y, Sum.inrₗ (OrderDual.toDual x)),
          mem_edgeFinset.mpr ⟨hxy.symm, h⟩, Sym2.eq_swap⟩

/-- The lifted edge partition projects to an edge partition of the original graph. -/
private theorem project_partition [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (H : SimpleGraph (LiftV V)) (hle : H ≤ liftGraph G)
    (hleft : ((liftGraph G).edgeFinset \ H.edgeFinset).card ≤ Fintype.card (LiftV V)) :
    ∃ F : Finset (Sym2 V), F.card ≤ 2 * Fintype.card V ∧
      Disjoint F (H.edgeFinset.image (Sym2.map proj)) ∧
      F ∪ H.edgeFinset.image (Sym2.map proj) = G.edgeFinset := by
  classical
  let P := Sym2.map (@proj V)
  have hsub := edgeFinset_mono hle
  have hinj : Set.InjOn P (liftGraph G).edgeFinset := by
    rw [coe_edgeFinset]
    exact proj_injOn_edges G
  refine ⟨((liftGraph G).edgeFinset \ H.edgeFinset).image P, ?_, ?_, ?_⟩
  · have hcard : Fintype.card (LiftV V) = 2 * Fintype.card V := by
      simp [LiftV, two_mul]
    exact Finset.card_image_le.trans (hleft.trans_eq hcard)
  · rw [Finset.image_sdiff_of_injOn hinj hsub]
    exact Finset.sdiff_disjoint
  · rw [Finset.image_sdiff_of_injOn hinj hsub,
        Finset.sdiff_union_of_subset (Finset.image_subset_image hsub)]
    exact image_lift_edges G

/-- Orient an even subgraph of the transitive lift, and cut its flow precisely
at descending two-edge transitions in the lift order. -/
theorem exists_runData [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    Nonempty (RunData G) := by
  classical
  obtain ⟨H, hle, heven, hleft⟩ := exists_even_subgraph_card_sdiff_le (liftGraph G)
  obtain ⟨F, hF, hdisj, hcover⟩ := project_partition G H hle hleft
  obtain ⟨src, dst, f, hedge, hflow, hinj⟩ := exists_ordered_transition H heven
  have adjX (e : H.edgeSet) : (liftGraph G).Adj (src e) (dst e) := by
    apply hle
    rw [← H.mem_edgeSet, hedge]
    exact e.property
  have flipDst (e : H.edgeSet) : high (dst e) = !(high (src e)) :=
    (lift_adj_facts (adjX e)).2.1
  have hpair (e : H.edgeSet) : s(proj (src e), proj (dst e)) = e.val.map proj :=
    congrArg (Sym2.map proj) (hedge e)
  have distinctX : Function.Injective (fun e => s(src e, dst e)) := by
    intro e e' h
    exact Subtype.ext ((hedge e).symm.trans (h.trans (hedge e')))
  -- A two-edge return would identify the two unordered edges, hence give a loop.
  have noBack (e : H.edgeSet) : src e ≠ dst (f e) := by
    intro h
    have he : e = f e := distinctX (Sym2.eq_iff.mpr (.inr ⟨h, (hflow e).symm⟩))
    exact (adjX e).ne ((congrArg src he).trans (hflow e))
  let cut := Finset.univ.filter (fun e => dst (f e) < src e)
  have hcut {e : H.edgeSet} : e ∈ cut ↔ dst (f e) < src e := by simp [cut]
  have himage : Finset.univ.image (fun e => s(proj (src e), proj (dst e))) =
      H.edgeFinset.image (Sym2.map proj) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.val, mem_edgeFinset.mpr e.property, (hpair e).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, mem_edgeFinset.mp hw⟩, hpair _⟩
  refine ⟨{
    E := H.edgeSet
    src := fun e => proj (src e)
    dst := fun e => proj (dst e)
    hi := fun e => high (src e)
    f := f
    cut := cut
    F := F
    adj := fun e => (lift_adj_facts (adjX e)).1
    distinct := ?_
    flow := fun e => congrArg proj (hflow e)
    flip := ?_
    orient := fun e => (lift_adj_facts (adjX e)).2.2
    good := ?_
    cutInj := ?_
    left := hF
    disj := by rw [himage]; exact hdisj
    cover := by rw [himage]; exact hcover }⟩
  · intro e e' h
    apply Subtype.ext
    apply proj_injOn_edges G (edgeSet_mono hle e.property) (edgeSet_mono hle e'.property)
    exact (hpair e).symm.trans (h.trans (hpair e'))
  · intro e
    rw [hflow, flipDst]
  · intro e he
    apply proj_lt_of_same_side
    · rw [flipDst (f e), hflow, flipDst, Bool.not_not]
    · exact lt_of_le_of_ne (le_of_not_gt (fun h => he (hcut.mpr h))) (noBack e)
  · intro e he e' he' hp hs
    apply hinj (hcut.mp he) (hcut.mp he')
    apply eq_of_proj_side hp
    rw [flipDst, flipDst, hs]

end EG184
