import Submission.E184.Bank
import Submission.E184.LiftRoute
import Submission.E184.LiftQuotient

/-! # Level-by-level lifting from quotient partitions

`Partition.lift` routes the union of the level partitions simultaneously. The
active row vertices are charged once; each active left vertex `b` at level `j`
is charged to one of the `b.level` choices `j < b.level`.
-/

namespace Erdos184.EG.Lift

noncomputable section
open scoped Classical

universe u
variable {V : Type u} [DecidableEq V]

/-- Ordered edge coordinates of the level `j` quotient. -/
def levelSlots (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) : Finset (Bank V × V) :=
  (allSlots B).filter fun s ↦ φ s.2 = j

/-- The active left vertices (not all banks). -/
def leftAt (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) : Finset (Bank V) :=
  B.filter fun b ↦ j ∈ b.rows.image φ

/-- The active right vertices of the quotient; isolated vertices are not needed. -/
def rightAt (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) : Finset V :=
  (B.biUnion Bank.rows).filter fun r ↦ φ r = j

variable {B : Finset (Bank V)} {φ : V → ℕ} {U : Finset V}

/-- The lift pays just the sum of the supplied level budgets, with no
restriction on how the budgets were obtained. -/
theorem lift_of_level_qcosts {k : ℕ → ℕ} (G : Geometry B φ) (hU : ∀ b ∈ B, b.rows ⊆ U)
    (hQ : ∀ j ∈ U.image φ, QCost (levelSlots B φ j) (k j)) :
    ∃ F : ESet V, B.biUnion Bank.spokes ⊆ F ∧ F ⊆ B.biUnion (fun b ↦ b.spokes ∪ b.reserve) ∧
      Cost F (∑ j ∈ U.image φ, k j) := by
  let J := U.image φ
  choose! A hg hd he hcard using hQ
  let D := J.biUnion A
  have level {j} (hj : j ∈ J) {q : Piece V} (hq : q ∈ A j) {s} (hs : s ∈ q.slots) :
      s ∈ allSlots B ∧ φ s.2 = j := by
    have hm := Finset.mem_biUnion.mpr ⟨q,hq,hs⟩
    rw [he j hj] at hm
    exact Finset.mem_filter.mp hm
  have P : Partition B φ D := by
    constructor
    · intro q hq
      obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hq
      exact hg j hj q h
    · intro q hq p hp hne
      obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
      by_cases hij : i = j
      · subst j; exact hd i hi hqi hpj hne
      · exact Finset.disjoint_left.mpr fun _ hs ht ↦ hij ((level hi hqi hs).2.symm.trans (level hj hpj ht).2)
    · ext s
      constructor
      · intro hs
        obtain ⟨q,hq,hsq⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨j,hj,hqj⟩ := Finset.mem_biUnion.mp hq
        exact (level hj hqj hsq).1
      · intro hs
        have hv := mem_allSlots.mp hs
        have hj : φ s.2 ∈ J := Finset.mem_image_of_mem _ (hU s.1 hv.1 hv.2)
        have hm : s ∈ levelSlots B φ (φ s.2) := Finset.mem_filter.mpr ⟨hs,rfl⟩
        rw [← he _ hj] at hm
        obtain ⟨q,hq,hsq⟩ := Finset.mem_biUnion.mp hm
        exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_biUnion.mpr ⟨_,hj,hq⟩,hsq⟩
    · intro q hq
      obtain ⟨j,hj,hqj⟩ := Finset.mem_biUnion.mp hq
      exact ⟨j, fun _ hs ↦ (level hj hqj hs).2⟩
  obtain ⟨F,hs,ht,hc⟩ := P.lift G
  exact ⟨F,hs,ht,hc.mono (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard))⟩

/-- Double-count the active left vertices. The same bank is charged at most
once for each strictly lower natural-number level, regardless of its row count. -/
lemma sum_leftAt_le (J : Finset ℕ) (G : Geometry B φ) :
    ∑ j ∈ J, (leftAt B φ j).card ≤ ∑ b ∈ B, b.level := by
  calc
    _ = ∑ b ∈ B, (J.filter fun j ↦ j ∈ b.rows.image φ).card := by
      simp only [leftAt, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun b hb ↦ by
      rw [← Finset.card_range b.level]
      apply Finset.card_le_card
      intro j hj
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (G.rowLt b hb r hr)

lemma sum_rightAt_le (hU : ∀ b ∈ B, b.rows ⊆ U) :
    ∑ j ∈ U.image φ, (rightAt B φ j).card ≤ U.card := by
  rw [Finset.card_eq_sum_card_image φ U]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hr,hj⟩ := Finset.mem_filter.mp hr
  obtain ⟨b,hb,hm⟩ := Finset.mem_biUnion.mp hr
  exact Finset.mem_filter.mpr ⟨hU b hb hm,hj⟩

/-- **Linear lifting theorem** in ordered bipartite witness coordinates. -/
theorem lift_of_bipartite_witnesses {C : ℕ} (G : Geometry B φ) (hU : ∀ b ∈ B, b.rows ⊆ U)
    (hQ : ∀ j ∈ U.image φ, QCost (levelSlots B φ j)
      (C * ((leftAt B φ j).card + (rightAt B φ j).card))) :
    ∃ F : ESet V, B.biUnion Bank.spokes ⊆ F ∧ F ⊆ B.biUnion (fun b ↦ b.spokes ∪ b.reserve) ∧
      Cost F (C * (U.card + ∑ b ∈ B, b.level)) := by
  obtain ⟨F,hs,ht,hc⟩ := lift_of_level_qcosts G hU hQ
  refine ⟨F,hs,ht,hc.mono ?_⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Nat.add_comm U.card]
  exact Nat.mul_le_mul_left C (Nat.add_le_add (sum_leftAt_le _ G) (sum_rightAt_le hU))

/-- The finite active subtype model of the quotient's ordered incidences. -/
def finiteSlots (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) :
    Finset (↥(leftAt B φ j) × ↥(rightAt B φ j)) :=
  Finset.univ.filter fun p ↦ p.2.val ∈ p.1.val.rows

/-- The actual finite bipartite graph `H_j`. Its vertex cardinality charges only
active banks and active rows, even when the ambient `V` is infinite. -/
def quotientGraph (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) :
    SimpleGraph (↥(leftAt B φ j) ⊕ ↥(rightAt B φ j)) :=
  SimpleGraph.fromEdgeSet (((finiteSlots B φ j).image bipEdge : Finset _) : Set _)

@[simp] lemma quotientGraph_edgeFinset (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) :
    (quotientGraph B φ j).edgeFinset = (finiteSlots B φ j).image bipEdge := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, quotientGraph, SimpleGraph.edgeSet_fromEdgeSet]
  constructor
  · exact fun h ↦ h.1
  · intro he
    refine ⟨he,?_⟩
    obtain ⟨⟨b,r⟩,_,rfl⟩ := Finset.mem_image.mp he
    simp [bipEdge, Sym2.mem_diagSet]

lemma quotientGraph_isBipartite (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) :
    (quotientGraph B φ j).IsBipartite := by
  apply SimpleGraph.IsBipartiteWith.isBipartite (s := Set.range Sum.inl) (t := Set.range Sum.inr)
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ ⟨_,rfl⟩ ⟨_,h⟩
    cases h
  · intro v w hvw
    have hm : s(v,w) ∈ (finiteSlots B φ j).image bipEdge := (SimpleGraph.fromEdgeSet_adj _ |>.mp hvw).1
    obtain ⟨⟨b,r⟩,_,he⟩ := Finset.mem_image.mp hm
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨⟨b,rfl⟩,⟨r,rfl⟩⟩
    · exact Or.inr ⟨⟨r,rfl⟩,⟨b,rfl⟩⟩

lemma finiteSlots_image (B : Finset (Bank V)) (φ : V → ℕ) (j : ℕ) :
    (finiteSlots B φ j).image (fun p ↦ (p.1.val, p.2.val)) = levelSlots B φ j := by
  ext s
  constructor
  · intro hs
    obtain ⟨⟨⟨b,hb⟩,⟨r,hr⟩⟩,hm,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr ⟨mem_allSlots.mpr ⟨(Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hm).2⟩,
      (Finset.mem_filter.mp hr).2⟩
  · intro hs
    obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hs
    obtain ⟨hb,hr⟩ := mem_allSlots.mp hm
    have hL : s.1 ∈ leftAt B φ j := Finset.mem_filter.mpr ⟨hb,Finset.mem_image.mpr ⟨s.2,hr,hj⟩⟩
    have hR : s.2 ∈ rightAt B φ j := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s.1,hb,hr⟩,hj⟩
    exact Finset.mem_image.mpr ⟨(⟨s.1,hL⟩,⟨s.2,hR⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩

/-- Parse the ordinary quotient cost, including the inclusion of its active
subtypes into `Bank V` and `V`. -/
theorem qcost_of_quotient_cost {j k : ℕ} (h : Cost (quotientGraph B φ j).edgeFinset k) :
    QCost (levelSlots B φ j) k := by
  let g : (↥(leftAt B φ j) ⊕ ↥(rightAt B φ j)) → Bank V ⊕ V := Sum.map Subtype.val Subtype.val
  have hm := cost_image h g (Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩)
  rw [quotientGraph_edgeFinset, Finset.image_image] at hm
  apply QCost.of_cost
  rw [← finiteSlots_image, Finset.image_image]
  exact hm

/-- **Bank lifting from ordinary `EG.Cost` partitions of the finite quotients.**
No alternating-list witness or independent routing/disjointness hypothesis is needed. -/
theorem lift_of_quotient_costs {C : ℕ} (G : Geometry B φ) (hU : ∀ b ∈ B, b.rows ⊆ U)
    (hQ : ∀ j ∈ U.image φ, Cost (quotientGraph B φ j).edgeFinset
      (C * ((leftAt B φ j).card + (rightAt B φ j).card))) :
    ∃ F : ESet V, B.biUnion Bank.spokes ⊆ F ∧ F ⊆ B.biUnion (fun b ↦ b.spokes ∪ b.reserve) ∧
      Cost F (C * (U.card + ∑ b ∈ B, b.level)) :=
  lift_of_bipartite_witnesses G hU fun j hj ↦ qcost_of_quotient_cost (hQ j hj)

/-- **Universal bipartite cost implies bank lifting.** The universal bound is
only invoked on `quotientGraph B φ j`, of order `leftAt.card + rightAt.card`. -/
theorem lift_of_universal_bipartite_cost {C : ℕ} (G : Geometry B φ) (hU : ∀ b ∈ B, b.rows ⊆ U)
    (hyp : ∀ {X : Type u} [Fintype X] [DecidableEq X] (H : SimpleGraph X),
      H.IsBipartite → Cost H.edgeFinset (C * Fintype.card X)) :
    ∃ F : ESet V, B.biUnion Bank.spokes ⊆ F ∧ F ⊆ B.biUnion (fun b ↦ b.spokes ∪ b.reserve) ∧
      Cost F (C * (U.card + ∑ b ∈ B, b.level)) := by
  apply lift_of_quotient_costs G hU
  intro j _
  simpa only [Fintype.card_sum, Fintype.card_coe] using
    hyp (quotientGraph B φ j) (quotientGraph_isBipartite B φ j)

end
end Erdos184.EG.Lift
