import Submission.CubeExtensions
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# An elementary finite upper bound for the 3-cube Ramsey number

We double-count pairs consisting of a vertex and a 4-set of same-colored
neighbors.  In a coloring without monochromatic `Q₃`, a 4-set has at most
three common neighbors in either color, since `K₄,₄` contains `Q₃`.
On 58 vertices every vertex has 57 neighbors split between the two colors,
so it supports at least `choose 28 4 + choose 29 4 = 44226` such pairs.
There are `2 * choose 58 4` color/4-set pairs, each supporting at most three
vertices, but `58 * 44226 > 6 * choose 58 4`.

This proves `R(Q₃) ≤ 58`, not the sharp bound 13 and not the uniform
conjecture.  It applies to ordinary (non-induced) injective graph copies.
-/

namespace Erdos181Partial

open SimpleGraph Finset

/-- The ordinary 3-cube is a subgraph of `K₄,₄`. -/
theorem cube_three_contained_complete_bipartite :
    (hypercube 3).IsContained (completeBipartiteGraph (Fin 4) (Fin 4)) := by
  have h : CubeAt (completeBipartiteGraph (Fin 4) (Fin 4)) (Sum.inl 0) := by
    apply cube_at_of_shell _ (Sum.inl 0) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
      (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inr 3)
    all_goals first | decide +kernel | simp [completeBipartiteGraph]
  exact ⟨h.choose⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem choose_minimum : ∀ d : Fin 58,
    44226 ≤ Nat.choose d.val 4 + Nat.choose (57 - d.val) 4 := by
  decide +kernel


private def foursets : Finset (Finset (Fin 58)) :=
  (Finset.univ : Finset (Fin 58)).powersetCard 4

private def colorFoursets : Finset (Bool × Finset (Fin 58)) :=
  (Finset.univ : Finset Bool).product foursets

private noncomputable def starRelation (G : SimpleGraph (Fin 58))
    (v : Fin 58) (p : Bool × Finset (Fin 58)) : Prop := by
  classical
  exact p.2 ⊆ (if p.1 then G else Gᶜ).neighborFinset v

open Classical in
private theorem star_count (G : SimpleGraph (Fin 58)) (v : Fin 58) :
    (colorFoursets.bipartiteAbove (starRelation G) v).card =
      Nat.choose (Gᶜ.degree v) 4 + Nat.choose (G.degree v) 4 := by
  classical
  let A0 : Finset (Bool × Finset (Fin 58)) :=
    ((Gᶜ.neighborFinset v).powersetCard 4).image (fun S => (false, S))
  let A1 : Finset (Bool × Finset (Fin 58)) :=
    ((G.neighborFinset v).powersetCard 4).image (fun S => (true, S))
  have heq : colorFoursets.bipartiteAbove (starRelation G) v = A0 ∪ A1 := by
    ext ⟨col, S⟩
    cases col <;> simp [colorFoursets, foursets, starRelation, A0, A1,
      Finset.subset_iff, SimpleGraph.mem_neighborFinset, and_comm]
  have hdis : Disjoint A0 A1 := by
    simp [A0, A1, Finset.disjoint_left]
  have hinj0 : Function.Injective (fun S : Finset (Fin 58) => (false, S)) := by
    intro a b h
    exact congrArg Prod.snd h
  have hinj1 : Function.Injective (fun S : Finset (Fin 58) => (true, S)) := by
    intro a b h
    exact congrArg Prod.snd h
  rw [heq, Finset.card_union_of_disjoint hdis]
  simp only [A0, A1, Finset.card_image_of_injective _ hinj0,
    Finset.card_image_of_injective _ hinj1, Finset.card_powersetCard,
    SimpleGraph.card_neighborFinset_eq_degree]


open Classical in
/-- In a cube-free graph, four vertices have at most three common neighbors. -/
theorem four_common_neighbors_le_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ¬ (hypercube 3).IsContained G)
    (S : Finset V) (hS : S.card = 4) :
    (Finset.univ.filter fun v => S ⊆ G.neighborFinset v).card ≤ 3 := by
  classical
  by_contra h
  have hcard : 4 ≤ (Finset.univ.filter fun v => S ⊆ G.neighborFinset v).card := by omega
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hK : (completeBipartiteGraph (Fin 4) (Fin 4)).IsContained G := by
    apply SimpleGraph.completeBipartiteGraph_isContained_iff.mpr
    refine ⟨S, T, by simpa using hS, by simpa using hTcard, ?_⟩
    intro a ha b hb
    have hmem : a ∈ G.neighborFinset b := (Finset.mem_filter.mp (hT hb)).2 ha
    exact ((G.mem_neighborFinset b a).mp hmem).symm
  exact hG (cube_three_contained_complete_bipartite.trans hK)

open Classical in
private theorem star_multiplicity (G : SimpleGraph (Fin 58))
    (hG : ¬ (hypercube 3).IsContained G) (hGc : ¬ (hypercube 3).IsContained Gᶜ)
    (p : Bool × Finset (Fin 58)) (hp : p ∈ colorFoursets) :
    ((Finset.univ : Finset (Fin 58)).bipartiteBelow (starRelation G) p).card ≤ 3 := by
  classical
  have hs : p.2.card = 4 := by
    have hp' : p.2 ∈ foursets := (Finset.mem_product.mp hp).2
    exact (Finset.mem_powersetCard.mp hp').2
  have hcol : ¬ (hypercube 3).IsContained (if p.1 then G else Gᶜ) := by
    cases hc : p.1 with
    | false => simpa [hc] using hGc
    | true => simpa [hc] using hG
  have hbound := four_common_neighbors_le_three (if p.1 then G else Gᶜ) hcol p.2 hs
  convert hbound using 1
  apply congrArg Finset.card
  ext v
  simp [starRelation, Finset.subset_iff, SimpleGraph.mem_neighborFinset]



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Every 2-coloring of the pairs of 58 vertices contains a 3-cube. -/
theorem cube_three_ramsey_property_fifty_eight : RamseyProperty (hypercube 3) 58 := by
  classical
  intro G
  by_contra hbad
  have havoids : ¬ (hypercube 3).IsContained G ∧ ¬ (hypercube 3).IsContained Gᶜ := by
    simpa only [not_or] using hbad
  have hlower : ∀ v ∈ (Finset.univ : Finset (Fin 58)),
      44226 ≤ (colorFoursets.bipartiteAbove (starRelation G) v).card := by
    intro v _
    have hd : G.degree v < 58 := by simpa using G.degree_lt_card_verts v
    have hcomp : Gᶜ.degree v = 57 - G.degree v := by
      simpa using G.degree_compl v
    rw [star_count, hcomp]
    have hm := choose_minimum ⟨G.degree v, hd⟩
    simpa [Nat.add_comm] using hm
  have hupper : ∀ p ∈ colorFoursets,
      ((Finset.univ : Finset (Fin 58)).bipartiteBelow (starRelation G) p).card ≤ 3 := by
    intro p hp
    exact star_multiplicity G havoids.1 havoids.2 p hp
  have hcount := Finset.card_nsmul_le_card_nsmul (R := ℕ)
    (s := (Finset.univ : Finset (Fin 58))) (t := colorFoursets)
    (m := 44226) (n := 3) (starRelation G) hlower hupper
  simp only [nsmul_eq_mul] at hcount
  have hchoose : Nat.choose 58 4 = 424270 := by decide +kernel
  norm_num [colorFoursets, foursets, Finset.card_product, Finset.card_powersetCard,
    hchoose] at hcount

/-- A universal finite upper bound, improving the general exponential estimate. -/
theorem cube_three_ramsey_le_fifty_eight : diagonalGraphRamsey (hypercube 3) ≤ 58 :=
  (diag_le_iff_property _ _).mpr cube_three_ramsey_property_fifty_eight

/-- Combining the independent construction and the universal counting bound. -/
theorem cube_three_ramsey_bounds :
    13 ≤ diagonalGraphRamsey (hypercube 3) ∧ diagonalGraphRamsey (hypercube 3) ≤ 58 :=
  ⟨cube_three_ramsey_ge_thirteen, cube_three_ramsey_le_fifty_eight⟩

#print axioms cube_three_contained_complete_bipartite
#print axioms four_common_neighbors_le_three
#print axioms cube_three_ramsey_property_fifty_eight
#print axioms cube_three_ramsey_le_fifty_eight
#print axioms cube_three_ramsey_bounds

end Erdos181Partial
