import Submission.ExceptionalDegreeBound
import Submission.GlobalReplacement713

/-!
Finite common-neighborhood identities for non-induced K_{3,t}-free graphs.
This file is independent of Submission.Spec.  It does not claim the general
Erdos 713 conjecture, nor any sharp asymptotic. -/

open SimpleGraph
open scoped BigOperators
open Erdos713Exceptional

namespace Erdos713RootMoment

open scoped Classical in
/-- Double-count the pairs of subsets that span a complete bipartite graph. -/
theorem common_moment_swap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r s : ℕ) :
    (∑ A ∈ ksets r, ((common G A).card).choose s) =
      ∑ B ∈ ksets s, ((common G B).card).choose r := by
  classical
  let R : Finset V → Finset V → Prop := fun A B => B ⊆ common G A
  have habove (A : Finset V) :
      Finset.bipartiteAbove R (ksets s) A = (common G A).powersetCard s := by
    ext B
    simp only [Finset.mem_bipartiteAbove, R, ksets, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    tauto
  have hbelow (B : Finset V) :
      Finset.bipartiteBelow R (ksets r) B = (common G B).powersetCard r := by
    ext A
    simp only [Finset.mem_bipartiteBelow, R, ksets, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hc, hsub⟩
      exact ⟨(subset_common_comm G B A).mp hsub, hc⟩
    · rintro ⟨hsub, hc⟩
      exact ⟨hc, (subset_common_comm G A B).mp hsub⟩
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := ksets r) (t := ksets s) R
  simpa only [habove, hbelow, Finset.card_powersetCard] using h

open scoped Classical in
/-- Every three-set in a `K₃,ₜ`-free graph has fewer than `t` common neighbors. -/
theorem common_three_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G)
    {T : Finset V} (hT : T.card = 3) : (common G T).card < t := by
  classical
  by_contra hnot
  have hlarge : t ≤ (common G T).card := Nat.le_of_not_gt hnot
  obtain ⟨R, hsub, hcard⟩ := Finset.exists_subset_card_eq hlarge
  apply hfree
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨T, R, ?_, ?_, ?_⟩
  · simpa using hT
  · simpa using hcard
  · intro a ha b hb
    exact (mem_common G).mp (hsub hb) a ha

/-- A binomial coefficient bound, with all truncation edge cases included. -/
theorem twice_choose_two_le_of_lt (d t : ℕ) (ht : 2 ≤ t) (hd : d < t) :
    2 * d.choose 2 ≤ (t - 2) * d := by
  have hchoose : 2 * d.choose 2 = d * (d - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose d 2
    simp [Nat.descFactorial_succ, Nat.mul_comm] at h
    exact h.symm
  rw [hchoose, Nat.mul_comm (t - 2) d]
  apply Nat.mul_le_mul_left
  omega

open scoped Classical in
/-- A two-level rooted codegree inequality for `K₃,ₜ`-free graphs:
`2 Σ_{|P|=2} binom(|N(P)|,3) ≤ (t−2) Σ_v binom(deg(v),3)`.
There is no asymptotic or equality assertion here. -/
theorem K3t_codegree_moment {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (ht : 2 ≤ t) (hfree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G) :
    2 * (∑ P ∈ ksets 2, ((common G P).card).choose 3) ≤
      (t - 2) * ∑ v : V, (G.degree v).choose 3 := by
  classical
  rw [common_moment_swap G 2 3, ← sum_common_eq_sum_choose_degree G 3,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T hT
  have hcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
  exact twice_choose_two_le_of_lt _ t ht (common_three_lt G t hfree hcard)

/-- Three-sets with exactly one common neighbor. -/
noncomputable def singleCodegreeTriples {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact (ksets 3).filter fun T => (common G T).card = 1

open scoped Classical in
/-- In a `K₃,₃`-free graph, the difference between the two sides of the
    codegree moment inequality is exactly the number of triples with one
    common neighbor. -/
theorem K33_exact_codegree_slack {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    2 * (∑ P ∈ ksets 2, ((common G P).card).choose 3) +
        (singleCodegreeTriples G).card =
      ∑ v : V, (G.degree v).choose 3 := by
  classical
  rw [common_moment_swap G 2 3, ← sum_common_eq_sum_choose_degree G 3,
    Finset.mul_sum]
  change (∑ T ∈ ksets 3, 2 * ((common G T).card).choose 2) +
    ((ksets 3).filter fun T => (common G T).card = 1).card = _
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
  let d := (common G T).card
  have hd : d ≤ 2 := by
    have h := common_three_lt G 3 hfree hcard
    dsimp [d]
    omega
  change 2 * d.choose 2 + (if d = 1 then 1 else 0) = d
  interval_cases d <;> norm_num

/-- A non-induced copy of `H-w` extends to `H` when a fresh vertex has
    all the required root adjacencies. -/
theorem complete_rooted_copy {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V)
    (w : U) (v : V) (f : (LeafPeeling.deleteVertex H w).Copy G)
    (hv : v ∉ Set.range f.toEmbedding)
    (hroot : ∀ a : {x : U // x ≠ w}, H.Adj w a → G.Adj v (f a)) : H ⊑ G := by
  classical
  let e : U ↪ V := (Equiv.optionSubtypeNe w).symm.toEmbedding |>.trans
    (f.toEmbedding.optionElim v hv)
  have he_w : e w = v := by
    change (f.toEmbedding.optionElim v hv) ((Equiv.optionSubtypeNe w).symm w) = v
    rw [Equiv.optionSubtypeNe_symm_self]
    rfl
  have he_a (x : {x : U // x ≠ w}) : e x = f x := by
    have hx : (x : U) ≠ w := x.property
    change (f.toEmbedding.optionElim v hv) ((Equiv.optionSubtypeNe w).symm x.val) = f x
    rw [Equiv.optionSubtypeNe_symm_of_ne hx]
    rfl
  let hom : H →g G := ⟨e, by
    intro a b hab
    by_cases ha : a = w
    · subst a
      let b' : {x : U // x ≠ w} := ⟨b, hab.ne'⟩
      change G.Adj (e w) (e (b' : U))
      rw [he_w, he_a b']
      exact hroot b' hab
    · by_cases hb : b = w
      · subst b
        let a' : {x : U // x ≠ w} := ⟨a, hab.ne⟩
        change G.Adj (e (a' : U)) (e w)
        rw [he_a a', he_w]
        exact (hroot a' hab.symm).symm
      · let a' : {x : U // x ≠ w} := ⟨a, ha⟩
        let b' : {x : U // x ≠ w} := ⟨b, hb⟩
        have hadj : (LeafPeeling.deleteVertex H w).Adj a' b' := hab
        change G.Adj (e (a' : U)) (e (b' : U))
        rw [he_a a', he_a b']
        exact f.toHom.map_adj hadj⟩
  exact ⟨⟨hom, e.injective⟩⟩

/-- Neighbors of the removed root, retained in the deleted vertex subtype. -/
noncomputable def rootNeighbors {U : Type*} [Fintype U] (H : SimpleGraph U)
    (w : U) : Finset {x : U // x ≠ w} := by
  classical
  exact Finset.univ.filter fun a => H.Adj w a

open scoped Classical in
/-- The root-neighbor subtype has the original degree. -/
theorem card_rootNeighbors {U : Type*} [Fintype U] (H : SimpleGraph U) (w : U) :
    (rootNeighbors H w).card = H.degree w := by
  classical
  let e : {x : U // x ≠ w} ↪ U := Function.Embedding.subtype (· ≠ w)
  have hmap : (rootNeighbors H w).map e = H.neighborFinset w := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp ha
      have h : H.Adj w b := (Finset.mem_filter.mp hb).2
      have : (b : U) = a := heq
      subst a
      exact H.mem_neighborFinset w b |>.2 h
    · intro ha
      have hadj : H.Adj w a := (H.mem_neighborFinset w a).1 ha
      let b : {x : U // x ≠ w} := ⟨a, hadj.ne'⟩
      refine Finset.mem_map.mpr ⟨b, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have h := congrArg Finset.card hmap
  simpa only [Finset.card_map, H.card_neighborFinset_eq_degree] using h

open scoped Classical in
/-- A root-completing neighbor set associated to a deleted-pattern copy has
    at most `|H|-1-degree(w)` common host neighbors. -/
theorem root_link_codegree {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) (w : U)
    (hfree : H.Free G) (f : (LeafPeeling.deleteVertex H w).Copy G) :
    (common G ((rootNeighbors H w).image f)).card + H.degree w + 1 ≤ Fintype.card U := by
  classical
  let T := (rootNeighbors H w).image f
  let I := (Finset.univ : Finset {x : U // x ≠ w}).image f
  have hsub : T ⊆ I := Finset.image_subset_image (Finset.subset_univ _)
  have hcommon : common G T ⊆ I := by
    intro x hx
    by_contra hxin
    have hxrange : x ∉ Set.range f.toEmbedding := by
      rintro ⟨a, ha⟩
      apply hxin
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
    have hroot (a : {z : U // z ≠ w}) (ha : H.Adj w a) : G.Adj x (f a) := by
      have ha' : a ∈ rootNeighbors H w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hfa : f a ∈ T := Finset.mem_image.mpr ⟨a, ha', rfl⟩
      exact ((mem_common G).mp hx (f a) hfa).symm
    exact hfree (complete_rooted_copy H G w x f hxrange hroot)
  have hdisj : Disjoint (common G T) T := by
    apply Finset.disjoint_left.mpr
    intro x hx hxT
    exact G.loopless.irrefl x ((mem_common G).mp hx x hxT)
  have hunion : common G T ∪ T ⊆ I := Finset.union_subset hcommon hsub
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have hinj : Function.Injective (⇑f) := by
    simpa only [SimpleGraph.Copy.coe_toHom] using f.injective
  have hT : T.card = H.degree w := by
    rw [show T = (rootNeighbors H w).image f from rfl,
      Finset.card_image_of_injective _ hinj, card_rootNeighbors]
  have hI : I.card = Fintype.card {x : U // x ≠ w} := by
    simp only [I, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hcard : Fintype.card {x : U // x ≠ w} + 1 = Fintype.card U := by
    rw [← Fintype.card_option]
    exact Fintype.card_congr (Equiv.optionSubtypeNe w)
  change (common G T).card + H.degree w + 1 ≤ Fintype.card U
  omega

open scoped Classical in
/-- Every one-vertex-replacement link avoids the host root, has the degree of
    some forbidden root, and has at most `|H|-1-|link|` common neighbors.
    This connects the global replacement constraint to the rooted-codegree
    bound; it does not assert that the link count is sharp. -/
theorem rootedLinks_shape {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) (v : V)
    (hfree : H.Free G) {T : Finset V}
    (hT : T ∈ Erdos713StabilityExtremality.rootedLinks H G v) :
    ∃ w : U, v ∉ T ∧ T.card = H.degree w ∧
      (common G T).card + T.card + 1 ≤ Fintype.card U := by
  classical
  obtain ⟨w, f, hfw, hoff, hT⟩ :=
    (Erdos713StabilityExtremality.mem_rootedLinks H G v T).mp hT
  subst T
  let e : {x : U // x ≠ w} ↪ V :=
    (Function.Embedding.subtype (· ≠ w)).trans f
  let hom : LeafPeeling.deleteVertex H w →g G := ⟨e, by
    intro a b hab
    change G.Adj (f a.val) (f b.val)
    exact hoff a.val b.val a.property b.property hab⟩
  let g : (LeafPeeling.deleteVertex H w).Copy G := ⟨hom, e.injective⟩
  have hset : (rootNeighbors H w).image g = (H.neighborFinset w).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hx⟩ := Finset.mem_image.mp hx
      have hadj : H.Adj w a.val := (Finset.mem_filter.mp ha).2
      refine Finset.mem_image.mpr ⟨a.val, (H.mem_neighborFinset w a.val).2 hadj, ?_⟩
      exact hx
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hadj : H.Adj w a := (H.mem_neighborFinset w a).1 ha
      let a' : {x : U // x ≠ w} := ⟨a, hadj.ne'⟩
      refine Finset.mem_image.mpr ⟨a', ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hcard : ((H.neighborFinset w).image f).card = H.degree w := by
    rw [Finset.card_image_of_injective _ f.injective, H.card_neighborFinset_eq_degree]
  have hv : v ∉ (H.neighborFinset w).image f := by
    intro hv
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hv
    have hadj : H.Adj w a := (H.mem_neighborFinset w a).1 ha
    have : a = w := f.injective (hfa.trans hfw.symm)
    exact hadj.ne' this
  have hbound := root_link_codegree H G w hfree g
  rw [hset, ← hcard] at hbound
  exact ⟨w, hv, hcard, hbound⟩

/-- If a host is `H`-free, each open neighborhood induces an `(H-w)`-free
    graph.  The deleted pattern vertex and host vertex need not be related,
    and the copy is not required to be induced. -/
theorem neighborhood_free_of_free {U V : Type*} (H : SimpleGraph U)
    (G : SimpleGraph V) (w : U) (v : V) (hfree : H.Free G) :
    (LeafPeeling.deleteVertex H w).Free (G.induce (G.neighborSet v)) := by
  classical
  intro hcopy
  obtain ⟨f⟩ := hcopy
  let S : Set V := G.neighborSet v
  let A : Set U := {x | x ≠ w}
  let fe : A ↪ V := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have hvfree : v ∉ Set.range fe := by
    rintro ⟨x, hx⟩
    have hadj : G.Adj v (fe x) := (f x).property
    exact G.loopless.irrefl v (hx ▸ hadj)
  let e : U ↪ V := (Equiv.optionSubtypeNe w).symm.toEmbedding |>.trans
    (fe.optionElim v hvfree)
  have he_w : e w = v := by
    change (fe.optionElim v hvfree) ((Equiv.optionSubtypeNe w).symm w) = v
    rw [Equiv.optionSubtypeNe_symm_self]
    rfl
  have he_a (x : A) : e x = fe x := by
    have hx : (x : U) ≠ w := x.property
    change (fe.optionElim v hvfree) ((Equiv.optionSubtypeNe w).symm x.val) = fe x
    rw [Equiv.optionSubtypeNe_symm_of_ne hx]
    rfl
  let hom : H →g G := ⟨e, by
    intro a b hab
    by_cases ha : a = w
    · subst a
      let b' : A := ⟨b, hab.ne'⟩
      change G.Adj (e w) (e (b' : U))
      rw [he_w, he_a b']
      exact (f b').property
    · by_cases hb : b = w
      · subst b
        let a' : A := ⟨a, hab.ne⟩
        change G.Adj (e (a' : U)) (e w)
        rw [he_a a', he_w]
        exact ((f a').property).symm
      · let a' : A := ⟨a, ha⟩
        let b' : A := ⟨b, hb⟩
        have hadj : (LeafPeeling.deleteVertex H w).Adj a' b' := hab
        change G.Adj (e (a' : U)) (e (b' : U))
        rw [he_a a', he_a b']
        exact (f.toHom.map_adj hadj)⟩
  exact hfree ⟨⟨hom, e.injective⟩⟩

open scoped Classical in
/-- The finite extremal-number consequence of the open-neighborhood lemma. -/
theorem neighborhood_edges_le {U V : Type*} [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) (w : U) (v : V)
    (hfree : H.Free G) :
    (G.induce (G.neighborSet v)).edgeFinset.card ≤
      extremalNumber (G.degree v) (LeafPeeling.deleteVertex H w) := by
  classical
  have h := card_edgeFinset_le_extremalNumber (neighborhood_free_of_free H G w v hfree)
  simpa only [G.card_neighborSet_eq_degree] using h

#print axioms K33_exact_codegree_slack
#print axioms complete_rooted_copy
#print axioms root_link_codegree
#print axioms rootedLinks_shape
#print axioms neighborhood_edges_le
#print axioms neighborhood_free_of_free
#print axioms common_moment_swap
#print axioms common_three_lt
#print axioms K3t_codegree_moment
end Erdos713RootMoment
