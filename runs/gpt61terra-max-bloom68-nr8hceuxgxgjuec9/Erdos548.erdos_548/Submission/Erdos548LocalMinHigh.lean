import Submission.Erdos548TwinSwap
import Submission.Erdos548CliquePendantPath

/-!
An independently checked local tree-embedding theorem.  This does not prove
unrestricted Erdős--Sós: a general positive-density core may have minimum
degree only about half the target's edge count.
-/

open SimpleGraph Erdos548TwinHall Erdos548TwinSwap Erdos548SimultaneousLeaves
open Erdos548GroupedLeaves Erdos548ClosedNeighborhood Erdos548ClosedAllTrees
open Erdos548RootedGreedy Erdos548CliquePendantPath
open scoped Classical

namespace Erdos548LocalMinHigh

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 0

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- A degree-one vertex of the tree obtained by deleting all original leaves
is the parent of one of those deleted leaves. -/
theorem core_leaf_is_parent (T : SimpleGraph V) [DecidableRel T.Adj]
    (L : Finset V) (hLall : ∀ v, v ∈ L ↔ T.degree v = 1)
    (parent : ↥L → {v : V // v ∉ L})
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (x : {v : V // v ∉ L})
    (hx : (T.induce {v : V | v ∉ L}).degree x = 1) :
    ∃ i : ↥L, parent i = x := by
  classical
  let R : SimpleGraph {v : V // v ∉ L} := T.induce {v : V | v ∉ L}
  have hx' : R.degree x = 1 := hx
  obtain ⟨r,hr,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx'
  have hex : ∃ y ∈ L, T.Adj x.val y := by
    by_contra hn
    push Not at hn
    have huniqT : ∀ y, T.Adj x.val y → y = r.val := by
      intro y hy
      have hyL : y ∉ L := by
        intro hh
        exact hn y hh hy
      have hyR : R.Adj x ⟨y,hyL⟩ := hy
      exact congrArg Subtype.val (huniq ⟨y,hyL⟩ hyR)
    have hrT : T.Adj x.val r.val := hr
    have hdegree : T.degree x.val = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨r.val,hrT,huniqT⟩
    exact x.property ((hLall x.val).mpr hdegree)
  obtain ⟨y,hy,hxy⟩ := hex
  let i : ↥L := ⟨y,hy⟩
  have he := (hleaf i).2 x.val hxy.symm
  exact ⟨i,Subtype.ext he.symm⟩

/-- Trees with at least three leaves and pairwise distinct leaf parents
embed under the local minimum/high-degree condition. -/
theorem distinct_leaf_parents_min_high
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (ht : 5 ≤ Fintype.card V)
    (L : Finset V) (hLall : ∀ v, v ∈ L ↔ T.degree v = 1)
    (parent : ↥L → {v : V // v ∉ L}) (hp : Function.Injective parent)
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (hL : 3 ≤ L.card) (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high) : T.IsContained G := by
  classical
  by_contra hfreeT
  let S₀ : Set V := {v | v ∉ L}
  let X := ↥S₀
  let R : SimpleGraph X := T.induce S₀
  have htree : R.IsTree := delete_pendant_set_is_tree T hT L parent hleaf
  have hcards : Fintype.card X + L.card = Fintype.card V := core_card_add_leaves L
  have hparentcard : Fintype.card ↥L ≤ Fintype.card X := Fintype.card_le_of_injective parent hp
  have hcore3 : 3 ≤ Fintype.card X := by
    rw [Fintype.card_coe] at hparentcard
    omega
  haveI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p₀,p₁,hp01,hdeg₀,hdeg₁⟩ := htree.exists_ne_and_degree_eq_one
  obtain ⟨i₀,hi₀⟩ := core_leaf_is_parent T L hLall parent hleaf p₀ hdeg₀
  obtain ⟨i₁,hi₁⟩ := core_leaf_is_parent T L hLall parent hleaf p₁ hdeg₁
  have hindex : i₁ ≠ i₀ := by
    intro he
    have hh := congrArg parent he
    rw [hi₁,hi₀] at hh
    exact hp01 hh.symm
  obtain ⟨r,hr,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg₁
  have hleafR : R.Adj (parent i₁) r ∧ ∀ z, R.Adj (parent i₁) z → z = r := by
    simpa [hi₁] using And.intro hr huniq
  have hrroot : r ≠ parent i₀ := by
    intro he
    have hadj : R.Adj p₁ p₀ := by simpa [hi₀,he] using hr
    exact adjacent_leaves_impossible R htree.connected hcore3 p₁ p₀ hadj hdeg₁ hdeg₀
  have hcorepos : 0 < Fintype.card X := by omega
  have hI : 3 ≤ Fintype.card ↥L := by simpa using hL
  have hmincore : ∀ w, Fintype.card X - 1 ≤ G.degree w := by
    intro w
    have hh := hmin w
    omega
  obtain ⟨f,hroot⟩ := rooted_tree_embedding (Fintype.card X) R G rfl htree
    hmincore (parent i₀) high
  have hno (g : R.Copy G) (_hgroot : g (parent i₀) = high) :
      ¬ ∃ e : ↥L → W, Function.Injective e ∧
        ∀ i, e i ∈ (unused g).filter (G.Adj (g (parent i))) := by
    rintro ⟨e,he,hm⟩
    exact hfreeT (extend_leaves_of_assignment T G L parent hleaf g e he hm)
  have hmin' : ∀ w, Fintype.card X + Fintype.card ↥L - 3 ≤ G.degree w := by
    intro w
    rw [Fintype.card_coe]
    have hh := hmin w
    omega
  have hhigh' : Fintype.card X + Fintype.card ↥L - 1 ≤ G.degree high := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨S,hScard,hhighS,_himage,_hcore,htwins⟩ :=
    rooted_hall_forces_twin_core R G parent hp i₀ i₁ hindex r hleafR hrroot
      hcorepos hI hmin' high hhigh' hno f hroot
  have hSsize : S.card + 2 = Fintype.card V := by
    rw [Fintype.card_coe] at hScard
    omega
  have hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_cases hxh : x = high
    · subst x
      have hyh : y ≠ high := Ne.symm hxy
      have heq := htwins y hy hyh
      have hh : high ∈ closedNeighbors G y := by rw [heq]; exact hhighS
      have hh' : high = y ∨ G.Adj y high := by simpa [closedNeighbors] using hh
      rcases hh' with he | hadj
      · exact (hxy he).elim
      · exact hadj.symm
    · have heq := htwins x hx hxh
      have hh : y ∈ closedNeighbors G x := by rw [heq]; exact hy
      have hh' : y = x ∨ G.Adj x y := by simpa [closedNeighbors] using hh
      rcases hh' with he | hadj
      · exact (hxy he.symm).elim
      · exact hadj
  have hfirst : S.card < (G.neighborFinset high).card := by
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨a,haN,haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hfirst
  have hwa : G.Adj high a := (G.mem_neighborFinset high a).mp haN
  have hex : ∃ b, G.Adj a b ∧ b ∉ S := by
    by_contra hn
    push Not at hn
    have hsub : G.neighborFinset a ⊆ {high} := by
      intro z hz
      have haz : G.Adj a z := (G.mem_neighborFinset a z).mp hz
      have hzS : z ∈ S := hn z haz
      by_cases hzhigh : z = high
      · simpa [hzhigh]
      · have heq := htwins z hzS hzhigh
        have hh : a ∈ closedNeighbors G z := by simp [closedNeighbors,haz.symm]
        rw [heq] at hh
        exact (haS hh).elim
    have hh := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree,Finset.card_singleton] at hh
    have hm := hmin a
    omega
  obtain ⟨b,hab,hbS⟩ := hex
  let l : V := i₁.val
  let p : V := (parent i₁).val
  let r₀ : V := r.val
  have hl : T.Adj l p ∧ ∀ y, T.Adj l y → y = p := hleaf i₁
  have hpr : T.Adj p r₀ := by
    change T.Adj (parent i₁).val r.val
    have hh := hleafR.1
    exact hh
  have huniqT : ∀ y, T.Adj p y → y = l ∨ y = r₀ := by
    intro y hy
    by_cases hyL : y ∈ L
    · let j : ↥L := ⟨y,hyL⟩
      have hpar : parent j = parent i₁ := by
        apply Subtype.ext
        have hh := (hleaf j).2 p hy.symm
        exact hh.symm
      have hj : j = i₁ := hp hpar
      left
      exact congrArg Subtype.val hj
    · have hyR : R.Adj (parent i₁) ⟨y,hyL⟩ := hy
      have hh := hleafR.2 ⟨y,hyL⟩ hyR
      right
      exact congrArg Subtype.val hh
  have hrl : r₀ ≠ l := by
    intro he
    have hrnot : r.val ∉ L := r.property
    change r.val = i₁.val at he
    apply hrnot
    rw [he]
    exact i₁.property
  exact hfreeT (clique_plus_pendant_path_contains T G l p r₀ hl ⟨hpr,huniqT⟩ hrl
    S hSsize hclique high a b hhighS haS hbS hwa hab)

/-- Every tree of order at least five embeds in a graph whose minimum
 degree is at least its order minus three and which has a vertex of degree
 at least its order minus one. -/
theorem all_trees_of_min_high
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (ht : 5 ≤ Fintype.card V)
    (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high) :
    T.IsContained G := by
  classical
  by_contra hfree
  have hch : ¬ ∃ a b p, a ≠ b ∧ T.Adj a p ∧ T.Adj b p ∧
      T.degree a = 1 ∧ T.degree b = 1 := by
    rintro ⟨a,b,p,hab,hap,hbp,ha,hb⟩
    exact hfree (cherry_of_min_high T G hT a b p hab hap hbp ha hb hmin high hhigh)
  let L : Finset V := Finset.univ.filter fun x => T.degree x = 1
  have hLall (v : V) : v ∈ L ↔ T.degree v = 1 := by simp [L]
  have hLdeg (x : ↥L) : T.degree x.val = 1 := (hLall x.val).mp x.property
  have hex (x : ↥L) : ∃ p, T.Adj x.val p ∧ ∀ y, T.Adj x.val y → y = p :=
    degree_eq_one_iff_existsUnique_adj.mp (hLdeg x)
  let parentBase : ↥L → V := fun x => Classical.choose (hex x)
  have hparent (x : ↥L) : T.Adj x.val (parentBase x) ∧
      ∀ y, T.Adj x.val y → y = parentBase x := Classical.choose_spec (hex x)
  have hout (x : ↥L) : parentBase x ∉ L := by
    intro hh
    have hd : T.degree (parentBase x) = 1 := (hLall _).mp hh
    exact adjacent_leaves_impossible T hT.connected (by omega) x.val (parentBase x)
      (hparent x).1 (hLdeg x) hd
  let parent : ↥L → {v : V // v ∉ L} := fun x => ⟨parentBase x,hout x⟩
  have hinj : Function.Injective parent := by
    intro x y he
    apply Subtype.ext
    by_contra hxy
    apply hch
    have he' : parentBase x = parentBase y := congrArg Subtype.val he
    refine ⟨x.val,y.val,parentBase x,hxy,(hparent x).1,?_,hLdeg x,hLdeg y⟩
    rw [he']
    exact (hparent y).1
  have hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val := by
    intro x
    exact hparent x
  have hmany : 3 ≤ L.card := by
    simpa [L] using (tree_free_min_high_forces_leaf_twins T G hT ht hmin high hhigh hfree).1
  exact hfree (distinct_leaf_parents_min_high T G hT ht L hLall parent hinj hleaf
    hmany hmin high hhigh)

#print axioms core_leaf_is_parent
#print axioms distinct_leaf_parents_min_high
#print axioms all_trees_of_min_high

end Erdos548LocalMinHigh
