import Submission.Erdos548GroupedLeaves
import Submission.Erdos548ClosedAllTrees
import Submission.Erdos548MinHighPath

/-!
Rooted Hall obstruction for tree embeddings at minimum degree `t-3`.
A failure to attach leaves forces low-degree true twins. This is a
restricted-host theorem, not an unrestricted Erdős--Sós proof.
-/

open SimpleGraph Erdos548SimultaneousLeaves Erdos548RootedGreedy
open Erdos548GroupedLeaves Erdos548ClosedNeighborhood Erdos548ClosedAllTrees
open Erdos548MinHighPath
open scoped Classical

namespace Erdos548TwinHall

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

variable {X W : Type*} [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W]

/-- Low-degree vertices having a given closed neighborhood. -/
def lowTwinClass (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ) (a : W) : Finset W :=
  Finset.univ.filter fun w => G.degree w = d ∧ closedNeighbors G w = closedNeighbors G a

/-- A closed neighborhood has one more vertex than the corresponding degree. -/
theorem closedNeighbors_card (G : SimpleGraph W) [DecidableRel G.Adj] (a : W) :
    (closedNeighbors G a).card = G.degree a + 1 := by
  simp [closedNeighbors, G.notMem_neighborFinset_self, G.card_neighborFinset_eq_degree,
    Nat.add_comm]

/-- A vertex already in an injective image has at most `|X|-1` used
neighbors, so its degree is bounded by that number plus its free slot. -/
theorem degree_le_used_and_unused (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : X → W) (hf : Function.Injective f) (x : X) :
    G.degree (f x) ≤ (Fintype.card X - 1) +
      ((unused f).filter (G.Adj (f x))).card := by
  classical
  let C : Finset W := Finset.univ.image f
  let slot : Finset W := (unused f).filter (G.Adj (f x))
  have hC : C.card = Fintype.card X := by
    simp [C, Finset.card_image_of_injective Finset.univ hf]
  have hmem : f x ∈ C := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hsub : G.neighborFinset (f x) ⊆ C.erase (f x) ∪ slot := by
    intro z hz
    have hadj : G.Adj (f x) z := (G.mem_neighborFinset _ _).mp hz
    by_cases hzC : z ∈ C
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hadj.ne.symm,hzC⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨?_,hadj⟩
      simpa [unused,C] using hzC
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le (C.erase (f x)) slot)
  rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hmem, hC] at hcard
  exact hcard

/-- Every closed neighborhood of an image vertex lies in the union of the
used image and its unused-neighbor slot. -/
theorem closedNeighbors_subset_image_union_slot
    (G : SimpleGraph W) [DecidableRel G.Adj] (f : X → W) (x : X) :
    closedNeighbors G (f x) ⊆
      (Finset.univ.image f ∪ ((unused f).filter (G.Adj (f x)))) := by
  classical
  intro z hz
  have hz' : z = f x ∨ G.Adj (f x) z := by
    simpa [closedNeighbors] using hz
  rcases hz' with rfl | hadj
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  · by_cases hzC : z ∈ Finset.univ.image f
    · exact Finset.mem_union_left _ hzC
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by
        simpa [unused] using hzC, hadj⟩)

/-- A failed system of distinct free neighbors, despite one high-degree
parent, forces a large class of minimum-degree true twins. -/
theorem hall_failure_forces_common_closed {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph W) [DecidableRel G.Adj] (f : X → W) (hf : Function.Injective f)
    (parent : I → X) (hp : Function.Injective parent) (special : I)
    (hX : 0 < Fintype.card X) (hI : 3 ≤ Fintype.card I)
    (hmin : ∀ w, Fintype.card X + Fintype.card I - 3 ≤ G.degree w)
    (hhigh : Fintype.card X + Fintype.card I - 1 ≤ G.degree (f (parent special)))
    (hno : ¬ ∃ e : I → W, Function.Injective e ∧
      ∀ i, e i ∈ (unused f).filter (G.Adj (f (parent i)))) :
    ∃ a : W, G.degree a = Fintype.card X + Fintype.card I - 3 ∧
      Finset.univ.image f ⊆ closedNeighbors G a ∧
      (∀ i, i ≠ special → closedNeighbors G (f (parent i)) = closedNeighbors G a) ∧
      Fintype.card I - 1 ≤
        (lowTwinClass G (Fintype.card X + Fintype.card I - 3) a).card := by
  classical
  let q := Fintype.card I
  let c := Fintype.card X
  let slots : I → Finset W := fun i => (unused f).filter (G.Adj (f (parent i)))
  have hslot (i : I) : q - 2 ≤ (slots i).card := by
    have hd := degree_le_used_and_unused G f hf (parent i)
    have hm := hmin (f (parent i))
    change c - 1 + (slots i).card ≥ G.degree (f (parent i)) at hd
    change c + q - 3 ≤ G.degree (f (parent i)) at hm
    change 0 < c at hX
    change 3 ≤ q at hI
    omega
  have hspecial : q ≤ (slots special).card := by
    have hd := degree_le_used_and_unused G f hf (parent special)
    change G.degree (f (parent special)) ≤ c - 1 + (slots special).card at hd
    change c + q - 1 ≤ G.degree (f (parent special)) at hhigh
    change 0 < c at hX
    omega
  have hhall : ¬ ∀ B : Finset I, B.card ≤ (B.biUnion slots).card := by
    intro hall
    obtain ⟨e,he,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
    apply hno
    exact ⟨e,he,hm⟩
  obtain ⟨B,hbad⟩ : ∃ B : Finset I, (B.biUnion slots).card < B.card := by
    simpa only [not_forall, not_le] using hhall
  have hspecialout : special ∉ B := by
    intro hmem
    have hsub : slots special ⊆ B.biUnion slots := Finset.subset_biUnion_of_mem slots hmem
    have hle := Finset.card_le_card hsub
    have hsize := Finset.card_le_univ B
    change B.card ≤ q at hsize
    omega
  have hBnon : B.Nonempty := by
    by_contra hn
    have hB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hB] at hbad
  obtain ⟨i₁,hi₁⟩ := hBnon
  have hsub : B ⊆ (Finset.univ : Finset I).erase special := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨by intro he; subst i; exact hspecialout hi,Finset.mem_univ _⟩
  have herase : ((Finset.univ : Finset I).erase special).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ special)]
    simp [q]
  have hBup : B.card ≤ q - 1 := by
    have hh := Finset.card_le_card hsub
    omega
  let Q : Finset W := B.biUnion slots
  have hQlow : q - 2 ≤ Q.card := by
    have hh := Finset.card_le_card (Finset.subset_biUnion_of_mem slots hi₁)
    exact (hslot i₁).trans hh
  have hBcard : B.card = q - 1 := by
    change Q.card < B.card at hbad
    change 3 ≤ q at hI
    omega
  have hQcard : Q.card = q - 2 := by
    change Q.card < B.card at hbad
    change 3 ≤ q at hI
    omega
  let C : Finset W := Finset.univ.image f
  let S : Finset W := C ∪ Q
  have hCcard : C.card = c := by
    simp [C,c,Finset.card_image_of_injective Finset.univ hf]
  have hSup : S.card ≤ c + q - 2 := by
    have hh := Finset.card_union_le C Q
    change (C ∪ Q).card ≤ C.card + Q.card at hh
    change S.card ≤ C.card + Q.card at hh
    rw [hCcard,hQcard] at hh
    change 3 ≤ q at hI
    omega
  have hclosed (i : I) (hi : i ∈ B) :
      closedNeighbors G (f (parent i)) = S := by
    have hsmall := closedNeighbors_subset_image_union_slot G f (parent i)
    have hslotQ : slots i ⊆ Q := Finset.subset_biUnion_of_mem slots hi
    have hsub' : closedNeighbors G (f (parent i)) ⊆ S := by
      intro z hz
      have hz' := hsmall hz
      rcases Finset.mem_union.mp hz' with hzC | hzslot
      · exact Finset.mem_union_left _ hzC
      · exact Finset.mem_union_right _ (hslotQ hzslot)
    apply Finset.eq_of_subset_of_card_le hsub'
    have hm := hmin (f (parent i))
    have hc := closedNeighbors_card G (f (parent i))
    change c + q - 3 ≤ G.degree (f (parent i)) at hm
    change 0 < c at hX
    change 3 ≤ q at hI
    omega
  have hdegree (i : I) (hi : i ∈ B) : G.degree (f (parent i)) = c + q - 3 := by
    have hm := hmin (f (parent i))
    have hc := closedNeighbors_card G (f (parent i))
    rw [hclosed i hi] at hc
    change c + q - 3 ≤ G.degree (f (parent i)) at hm
    change 0 < c at hX
    change 3 ≤ q at hI
    omega
  let a := f (parent i₁)
  let A : Finset W := B.image (fun i => f (parent i))
  have hAcard : A.card = q - 1 := by
    change (B.image (fun i => f (parent i))).card = q - 1
    have hinj : Function.Injective (fun i => f (parent i)) := fun i j h => hp (hf h)
    rw [Finset.card_image_of_injective B hinj,hBcard]
  have hA : A ⊆ lowTwinClass G (c+q-3) a := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    simp only [lowTwinClass,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨hdegree i hi,?_⟩
    exact (hclosed i hi).trans (hclosed i₁ hi₁).symm
  have hBeq : B = (Finset.univ : Finset I).erase special := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [herase,hBcard]
  have hcommon (i : I) (hi : i ≠ special) :
      closedNeighbors G (f (parent i)) = closedNeighbors G a := by
    have hiB : i ∈ B := by rw [hBeq]; simp [hi]
    exact (hclosed i hiB).trans (hclosed i₁ hi₁).symm
  have hCsub : Finset.univ.image f ⊆ closedNeighbors G a := by
    change C ⊆ closedNeighbors G (f (parent i₁))
    rw [hclosed i₁ hi₁]
    exact Finset.subset_union_left
  have hdeg_a : G.degree a = c+q-3 := hdegree i₁ hi₁
  refine ⟨a,hdeg_a,hCsub,hcommon,?_⟩
  have hh := Finset.card_le_card hA
  rw [hAcard] at hh
  exact hh

/-- The coarse class-size consequence of the exact Hall obstruction. -/
theorem hall_failure_forces_low_twins {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph W) [DecidableRel G.Adj] (f : X → W) (hf : Function.Injective f)
    (parent : I → X) (hp : Function.Injective parent) (special : I)
    (hX : 0 < Fintype.card X) (hI : 3 ≤ Fintype.card I)
    (hmin : ∀ w, Fintype.card X + Fintype.card I - 3 ≤ G.degree w)
    (hhigh : Fintype.card X + Fintype.card I - 1 ≤ G.degree (f (parent special)))
    (hno : ¬ ∃ e : I → W, Function.Injective e ∧
      ∀ i, e i ∈ (unused f).filter (G.Adj (f (parent i)))) :
    ∃ a : W, Fintype.card I - 1 ≤
      (lowTwinClass G (Fintype.card X + Fintype.card I - 3) a).card := by
  obtain ⟨a,_,_,_,ha⟩ := hall_failure_forces_common_closed G f hf parent hp special
    hX hI hmin hhigh hno
  exact ⟨a,ha⟩

/-- If a target with distinct leaf parents does not embed at the indicated
minimum/high degrees, the host has a large true-twin class. -/
theorem tree_free_forces_low_twin_class {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (L : Finset V)
    (parent : ↥L → {v : V // v ∉ L}) (hp : Function.Injective parent)
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (hL : 3 ≤ L.card) (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high)
    (hfree : ¬ T.IsContained G) :
    ∃ a : W, L.card - 1 ≤ (lowTwinClass G (Fintype.card V - 3) a).card := by
  classical
  let S : Set V := {v | v ∉ L}
  let T' : SimpleGraph ↥S := T.induce S
  have htree : T'.IsTree := delete_pendant_set_is_tree T hT L parent hleaf
  have hcards : Fintype.card ↥S + L.card = Fintype.card V := core_card_add_leaves L
  have hcore : 0 < Fintype.card ↥S := Fintype.card_pos_iff.mpr htree.connected.nonempty
  have hpos : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l,hl⟩ := hpos
  let special : ↥L := ⟨l,hl⟩
  have hmincore : ∀ w : W, Fintype.card ↥S - 1 ≤ G.degree w := by
    intro w
    have hh := hmin w
    omega
  obtain ⟨f,hroot⟩ := rooted_tree_embedding (Fintype.card ↥S) T' G rfl htree
    hmincore (parent special) high
  have hno : ¬ ∃ e : ↥L → W, Function.Injective e ∧
      ∀ i, e i ∈ (unused f).filter (G.Adj (f (parent i))) := by
    rintro ⟨e,he,hm⟩
    exact hfree (extend_leaves_of_assignment T G L parent hleaf f e he hm)
  have hI : 3 ≤ Fintype.card ↥L := by simpa using hL
  have hmin' : ∀ w, Fintype.card ↥S + Fintype.card ↥L - 3 ≤ G.degree w := by
    intro w
    have hh := hmin w
    rw [Fintype.card_coe]
    omega
  have hhigh' : Fintype.card ↥S + Fintype.card ↥L - 1 ≤ G.degree (f (parent special)) := by
    rw [hroot,Fintype.card_coe]
    omega
  obtain ⟨a,ha⟩ := hall_failure_forces_low_twins G f f.injective parent hp special
    hcore hI hmin' hhigh' hno
  refine ⟨a,?_⟩
  rw [Fintype.card_coe] at ha
  have hh : Fintype.card ↥S + L.card - 3 = Fintype.card V - 3 := by omega
  rw [hh] at ha
  exact ha

/-- The contrapositive is a target-specific embedding criterion: a large
low-degree true-twin class is the only obstruction left by rooted Hall. -/
theorem tree_with_distinct_leaves_of_no_large_twins {V : Type*}
    [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (L : Finset V)
    (parent : ↥L → {v : V // v ∉ L}) (hp : Function.Injective parent)
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (hL : 3 ≤ L.card) (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high)
    (hsmall : ∀ a, (lowTwinClass G (Fintype.card V - 3) a).card < L.card - 1) :
    T.IsContained G := by
  by_contra hfree
  obtain ⟨a,ha⟩ := tree_free_forces_low_twin_class T G hT L parent hp hleaf hL
    hmin high hhigh hfree
  have hh := hsmall a
  omega

/-- For `t>=5`, any tree-free graph at minimum degree `t-3` with a vertex of
degree at least `t-1` has a true-twin class of size at least one less than
the target's number of leaves.  In particular the tree has at least three
leaves. -/
theorem tree_free_min_high_forces_leaf_twins {V : Type*}
    [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (ht : 5 ≤ Fintype.card V)
    (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high)
    (hfree : ¬ T.IsContained G) :
    3 ≤ (Finset.univ.filter fun x => T.degree x = 1).card ∧
    ∃ a : W, (Finset.univ.filter fun x => T.degree x = 1).card - 1 ≤
      (lowTwinClass G (Fintype.card V - 3) a).card := by
  classical
  have hch : ¬ ∃ a b p, a ≠ b ∧ T.Adj a p ∧ T.Adj b p ∧
      T.degree a = 1 ∧ T.degree b = 1 := by
    rintro ⟨a,b,p,hab,hap,hbp,ha,hb⟩
    exact hfree (cherry_of_min_high T G hT a b p hab hap hbp ha hb hmin high hhigh)
  let L : Finset V := Finset.univ.filter fun x => T.degree x = 1
  have hLdeg (x : ↥L) : T.degree x.val = 1 :=
    (Finset.mem_filter.mp x.property).2
  have hex (x : ↥L) : ∃ p, T.Adj x.val p ∧ ∀ y, T.Adj x.val y → y = p := by
    exact degree_eq_one_iff_existsUnique_adj.mp (hLdeg x)
  let parentBase : ↥L → V := fun x => Classical.choose (hex x)
  have hparent (x : ↥L) : T.Adj x.val (parentBase x) ∧
      ∀ y, T.Adj x.val y → y = parentBase x := Classical.choose_spec (hex x)
  have hout (x : ↥L) : parentBase x ∉ L := by
    intro hh
    have hd : T.degree (parentBase x) = 1 := by simpa [L] using hh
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
    by_contra hn
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a,b,hab,ha,hb⟩ := hT.exists_ne_and_degree_eq_one
    have haL : a ∈ L := by simp [L,ha]
    have hbL : b ∈ L := by simp [L,hb]
    have hsub : ({a,b} : Finset V) ⊆ L := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact haL
      · exact hbL
    have hLlarge : 2 ≤ L.card := by
      have hh := Finset.card_le_card hsub
      rw [Finset.card_pair hab] at hh
      exact hh
    have hcardL : L.card = 2 := by omega
    have heq : L = {a,b} := Finset.eq_of_subset_of_card_le hsub (by
      rw [hcardL, Finset.card_pair hab]) |>.symm
    have hleaves : ∀ v, T.degree v = 1 → v = a ∨ v = b := by
      intro v hv
      have hvL : v ∈ L := by simp [L,hv]
      rw [heq] at hvL
      simpa using hvL
    have hdeg := tree_two_leaves_max_degree_two T hT a b hab ha hb hleaves
    have htpath := tree_max_degree_two_contained_pathGraph T hT hdeg
    obtain ⟨x,y,p,hp,hsize⟩ := long_path_of_min_high G (Fintype.card V) ht hmin high hhigh
    have hgpath := pathGraph_contained_of_long_path G (Fintype.card V) (by omega) x y p hp hsize
    exact hfree (htpath.trans hgpath)
  refine ⟨hmany,?_⟩
  exact tree_free_forces_low_twin_class T G hT L parent hinj hleaf hmany hmin high hhigh hfree

/-- Every tree of order `t>=5` embeds under minimum degree `t-3`, one vertex
of degree `t-1`, and absence of pairs of low-degree true twins. -/
theorem all_trees_of_min_high_no_low_twins {V : Type*}
    [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (ht : 5 ≤ Fintype.card V)
    (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high)
    (hsmall : ∀ a, (lowTwinClass G (Fintype.card V - 3) a).card ≤ 1) :
    T.IsContained G := by
  by_contra hfree
  obtain ⟨hleaves,a,ha⟩ := tree_free_min_high_forces_leaf_twins T G hT ht hmin high hhigh hfree
  have hh := hsmall a
  omega

/-- Pairwise formulation of the no-low-twins criterion. -/
theorem all_trees_of_min_high_no_equal_low_closed {V : Type*}
    [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (ht : 5 ≤ Fintype.card V)
    (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high)
    (hnontwin : ∀ a b, a ≠ b → G.degree a = Fintype.card V - 3 →
      G.degree b = Fintype.card V - 3 → closedNeighbors G a ≠ closedNeighbors G b) :
    T.IsContained G := by
  classical
  apply all_trees_of_min_high_no_low_twins T G hT ht hmin high hhigh
  intro a
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [lowTwinClass,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
  by_contra hxy
  exact (hnontwin x y hxy hx.1 hy.1) (hx.2.trans hy.2.symm)

#print axioms closedNeighbors_card
#print axioms degree_le_used_and_unused
#print axioms closedNeighbors_subset_image_union_slot
#print axioms hall_failure_forces_common_closed
#print axioms hall_failure_forces_low_twins
#print axioms tree_free_forces_low_twin_class
#print axioms tree_with_distinct_leaves_of_no_large_twins
#print axioms tree_free_min_high_forces_leaf_twins
#print axioms all_trees_of_min_high_no_low_twins
#print axioms all_trees_of_min_high_no_equal_low_closed

end Erdos548TwinHall
