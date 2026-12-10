import Submission.LegTypes

/-!
# Pairing the real low edges

An inclusion-maximal edge-disjoint family of valid legs leaves at most one
unused neighbor at each low vertex. Edge disjointness also gives injections
from the legs at a center, or at an endpoint, into actual neighbor sets.
-/

open Finset SimpleGraph

namespace EG.Low

universe u
variable {V : Type u} {G : SimpleGraph V} {S L : Finset V}

/-- The actual undirected edges between the selected vertices and low vertices. -/
noncomputable def lowEdges (G : SimpleGraph V) (S L : Finset V) : Finset (Sym2 V) := by
  classical
  exact L.biUnion fun y ↦ (S.filter (G.Adj y)).image fun x ↦ s(x,y)

/-- Membership with the low end first in the existential witnesses. -/
theorem mem_lowEdges {e : Sym2 V} :
    e ∈ lowEdges G S L ↔ ∃ y ∈ L, ∃ x ∈ S, G.Adj y x ∧ s(x,y) = e := by
  classical
  simp only [lowEdges, mem_biUnion, mem_image, mem_filter, and_assoc]

namespace Leg

/-- Both undirected edges of a valid leg are low edges. -/
theorem Valid.edges_subset {j : Leg V} (h : j.Valid G S L) : j.edges ⊆ lowEdges G S L := by
  classical
  rintro e he
  rcases mem_insert.mp he with eq | eq
  · exact mem_lowEdges.mpr ⟨_, h.2.1, _, h.1, h.2.2.2.2.1.symm, eq.symm⟩
  · exact mem_lowEdges.mpr ⟨_, h.2.1, _, h.2.2.1, h.2.2.2.2.2,
      Sym2.eq_swap.trans (mem_singleton.mp eq).symm⟩

theorem edge_of_end {j : Leg V} {x : V} (hx : j.a = x ∨ j.c = x) : s(x,j.b) ∈ j.edges := by
  classical
  rcases hx with rfl | rfl
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_singleton.mpr Sym2.eq_swap)

theorem Valid.adj_of_end {j : Leg V} (h : j.Valid G S L) {x : V} (hx : j.a = x ∨ j.c = x) :
    G.Adj x j.b := by
  rcases hx with rfl | rfl
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.symm

end Leg

/-- A family of valid legs with no repeated real edge. -/
structure LegPacking (G : SimpleGraph V) (S L : Finset V) (P : Finset (Leg V)) : Prop where
  valid : ∀ j ∈ P, j.Valid G S L
  disj : Set.PairwiseDisjoint (P : Set (Leg V)) Leg.edges

namespace LegPacking

variable {P : Finset (Leg V)} (p : LegPacking G S L P)

include p

open scoped Classical in
theorem edges_subset : P.biUnion Leg.edges ⊆ lowEdges G S L := by
  classical
  exact biUnion_subset.mpr fun j hj ↦ (p.valid j hj).edges_subset

private theorem eq_of_shared {i j : Leg V} (hi : i ∈ P) (hj : j ∈ P) {e : Sym2 V}
    (hei : e ∈ i.edges) (hej : e ∈ j.edges) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (p.disj hi hj hn) hei hej

open scoped Classical in
/-- The low neighbors used by legs with selected endpoint `x` are distinct. -/
theorem end_card_le (x : V) :
    (P.filter fun j ↦ j.a = x ∨ j.c = x).card ≤ (L.filter (G.Adj x)).card := by
  classical
  apply card_le_card_of_injOn Leg.b
  · intro j hj
    obtain ⟨hjP, hx⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(p.valid _ hjP).2.1, (p.valid _ hjP).adj_of_end hx⟩
  · intro i hi j hj hij
    obtain ⟨hiP, hi'⟩ := mem_filter.mp hi
    obtain ⟨hjP, hj'⟩ := mem_filter.mp hj
    exact p.eq_of_shared hiP hjP (Leg.edge_of_end hi') (by rw [hij]; exact Leg.edge_of_end hj')

open scoped Classical in
/-- The first endpoints of legs with center `y` are distinct. -/
theorem center_card_le (y : V) : (P.filter fun j ↦ j.b = y).card ≤ (S.filter (G.Adj y)).card := by
  classical
  apply card_le_card_of_injOn Leg.a
  · intro j hj
    obtain ⟨hjP, rfl⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(p.valid _ hjP).1, (p.valid _ hjP).2.2.2.2.1.symm⟩
  · intro i hi j hj hij
    obtain ⟨hiP, hi'⟩ := mem_filter.mp hi
    obtain ⟨hjP, hj'⟩ := mem_filter.mp hj
    apply p.eq_of_shared hiP hjP (Leg.edge_of_end (j := i) (Or.inl rfl))
    rw [hij, hi', ← hj']
    exact Leg.edge_of_end (Or.inl rfl)

open scoped Classical in
/-- Total leg count from the low-side bound. -/
theorem card_le {d : ℕ} (hL : ∀ y ∈ L, (S.filter (G.Adj y)).card ≤ d) : P.card ≤ L.card * d := by
  classical
  rw [Nat.mul_comm]
  exact card_le_mul_card_image_of_maps_to (fun j hj ↦ (p.valid j hj).2.1) d
    (fun y hy ↦ (p.center_card_le y).trans (hL y hy))

open scoped Classical in
/-- A vertex is either a center or a selected endpoint, never both. -/
theorem foot_card_le (hSL : Disjoint S L) {d : ℕ}
    (hL : ∀ y ∈ L, (S.filter (G.Adj y)).card ≤ d)
    (hS : ∀ x ∈ S, (L.filter (G.Adj x)).card ≤ d) (x : V) :
    (P.filter fun j ↦ x ∈ j.foot).card ≤ d := by
  classical
  by_cases hx : x ∈ S
  · refine (card_le_card (t := P.filter fun j ↦ j.a = x ∨ j.c = x) ?_).trans
      ((p.end_card_le x).trans (hS x hx))
    intro j hj
    obtain ⟨hjP, hjx⟩ := mem_filter.mp hj
    simp only [Leg.foot, mem_insert, mem_singleton] at hjx
    rcases hjx with ha | hb | hc
    · exact mem_filter.mpr ⟨hjP, Or.inl ha.symm⟩
    · exact (Finset.disjoint_left.mp hSL (hb ▸ hx) (p.valid _ hjP).2.1).elim
    · exact mem_filter.mpr ⟨hjP, Or.inr hc.symm⟩
  · have H : (P.filter fun j ↦ x ∈ j.foot) ⊆ P.filter (fun j ↦ j.b = x) := by
      intro j hj
      obtain ⟨hjP, hjx⟩ := mem_filter.mp hj
      simp only [Leg.foot, mem_insert, mem_singleton] at hjx
      rcases hjx with ha | hb | hc
      · exact (hx (ha ▸ (p.valid j hjP).1)).elim
      · exact mem_filter.mpr ⟨hjP, hb.symm⟩
      · exact (hx (hc ▸ (p.valid j hjP).2.2.1)).elim
    refine (card_le_card H).trans ?_
    by_cases hy : x ∈ L
    · exact (p.center_card_le x).trans (hL x hy)
    · have hem : P.filter (fun j ↦ j.b = x) = ∅ := filter_eq_empty_iff.mpr
        fun j hj he ↦ hy (he ▸ (p.valid j hj).2.1)
      simp [hem]

end LegPacking

open scoped Classical in
/-- Pair the neighbors at every low vertex, losing at most one edge per vertex.
Maximality is taken only among families of valid, real-edge-disjoint legs. -/
theorem exists_legPacking (G : SimpleGraph V) (S L : Finset V) :
    ∃ P : Finset (Leg V), LegPacking G S L P ∧
      (lowEdges G S L \ P.biUnion Leg.edges).card ≤ L.card := by
  classical
  let A : Finset (Leg V) := L.biUnion fun y ↦ S.biUnion fun x ↦ S.image fun z ↦ ⟨x,y,z⟩
  let F := A.powerset.filter (LegPacking G S L)
  obtain ⟨P, hP, hmax⟩ := F.exists_maximal (show F.Nonempty from
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ⟨by simp, by simp⟩⟩⟩)
  obtain ⟨hPA, p⟩ := mem_filter.mp hP
  refine ⟨P, p, ?_⟩
  let E := P.biUnion Leg.edges
  let N (y : V) := S.filter (fun x ↦ G.Adj y x ∧ s(x,y) ∉ E)
  have hN (y : V) (hy : y ∈ L) : (N y).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hxS, hyx, hxe⟩ := mem_filter.mp hx
    obtain ⟨hzS, hyz, hze⟩ := mem_filter.mp hz
    by_contra hxz
    let j : Leg V := ⟨x,y,z⟩
    have hv : j.Valid G S L := ⟨hxS, hy, hzS, hxz, hyx.symm, hyz⟩
    have hd : Disjoint j.edges E := by
      apply Finset.disjoint_left.mpr
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact hxe
      · rw [mem_singleton.mp he, Sym2.eq_swap]; exact hze
    have hjA : j ∈ A := mem_biUnion.mpr ⟨y, hy, mem_biUnion.mpr ⟨x, hxS, mem_image.mpr ⟨z, hzS, rfl⟩⟩⟩
    have hi : insert j P ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hjA (mem_powerset.mp hPA)), ⟨?_, ?_⟩⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact hv
        · exact p.valid k hk
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨p.disj, fun k hk _ ↦ (disjoint_biUnion_right ..).mp hd k hk⟩
    have hjP : j ∈ P := hmax hi (subset_insert ..) (mem_insert_self ..)
    exact hxe (mem_biUnion.mpr ⟨j, hjP, Leg.edge_of_end (Or.inl rfl)⟩)
  have hsub : lowEdges G S L \ E ⊆ L.biUnion (fun y ↦ (N y).image fun x ↦ s(x,y)) := by
    intro e he
    obtain ⟨he, hu⟩ := mem_sdiff.mp he
    obtain ⟨y, hy, x, hx, ha, rfl⟩ := mem_lowEdges.mp he
    exact mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ha, hu⟩, rfl⟩⟩
  refine (card_le_card hsub).trans ?_
  simpa only [Nat.mul_one] using card_biUnion_le_card_mul L
    (fun y ↦ (N y).image fun x ↦ s(x,y)) 1 (fun y hy ↦ card_image_le.trans (hN y hy))

end EG.Low
