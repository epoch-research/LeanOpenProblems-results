import Submission.Erdos548RootedGreedy
import Submission.Erdos548TwoHigh
import Mathlib.Combinatorics.Hall.Finite

/-!
Simultaneous extension of an embedded core by distinct pendant vertices.
This is an independent restricted-host result; it is not an unrestricted
proof of the Erdős--Sós conjecture.
-/

open SimpleGraph Erdos548RootedGreedy
open scoped Classical

namespace Erdos548SimultaneousLeaves

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- If every slot is nonempty and any two slot sets together contain at
least as many elements as there are indices, Hall's condition holds. -/
theorem pairwise_large_unions_have_sdr (slots : V → Finset W)
    (hpos : ∀ x, (slots x).Nonempty)
    (hpair : ∀ x y, x ≠ y → Fintype.card V ≤ (slots x ∪ slots y).card) :
    ∃ f : V → W, Function.Injective f ∧ ∀ x, f x ∈ slots x := by
  classical
  have hhall : ∀ S : Finset V, S.card ≤ (S.biUnion slots).card := by
    intro S
    by_cases htwo : 1 < S.card
    · obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp htwo
      have hsub : slots x ∪ slots y ⊆ S.biUnion slots := by
        exact Finset.union_subset (Finset.subset_biUnion_of_mem slots hx)
          (Finset.subset_biUnion_of_mem slots hy)
      exact (Finset.card_le_univ S).trans ((hpair x y hne).trans (Finset.card_le_card hsub))
    · have hone : S.card ≤ 1 := by omega
      by_cases hS : S.Nonempty
      · obtain ⟨x,hx⟩ := hS
        have hxpos := Finset.card_pos.mpr (hpos x)
        have hc := Finset.card_le_card (Finset.subset_biUnion_of_mem slots hx)
        omega
      · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        simp [hempty]
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hhall

/-- Host vertices not used by a given map. -/
def unused {X : Type*} [Fintype X] (f : X → W) : Finset W :=
  Finset.univ \ (Finset.univ.image f)

lemma unused_not_image {X : Type*} [Fintype X] (f : X → W) (x : X) :
    f x ∉ unused f := by
  classical
  simp only [unused, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

lemma unused_card {X : Type*} [Fintype X] (f : X → W) (hf : Function.Injective f) :
    (unused f).card + Fintype.card X = Fintype.card W := by
  classical
  have hh := Finset.card_sdiff_add_card_eq_card
    (show Finset.univ.image f ⊆ (Finset.univ : Finset W) from Finset.subset_univ _)
  simpa [unused, Finset.card_image_of_injective Finset.univ hf] using hh

/-- A simultaneous leaf extension from an existing injective core copy.
The leaf-parent incidences are specified in the original target; neither
acyclicity nor connectedness is needed at this stage. -/
theorem extend_independent_leaves
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (L : Finset V) (parent : ↥L → {v : V // v ∉ L})
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (f : (T.induce {v : V | v ∉ L}).Copy G)
    (hpos : ∀ x : ↥L,
      ((unused f).filter (G.Adj (f (parent x)))).Nonempty)
    (hpair : ∀ x y : ↥L, x ≠ y → L.card ≤
      (((unused f).filter (G.Adj (f (parent x)))) ∪
       ((unused f).filter (G.Adj (f (parent y))))).card) :
    T.IsContained G := by
  classical
  let slots : ↥L → Finset W := fun x => (unused f).filter (G.Adj (f (parent x)))
  have hpair' : ∀ x y : ↥L, x ≠ y → Fintype.card ↥L ≤ (slots x ∪ slots y).card := by
    intro x y hxy
    simpa [slots] using hpair x y hxy
  obtain ⟨e,heinj,hemem⟩ := pairwise_large_unions_have_sdr slots (by simpa [slots] using hpos) hpair'
  have hefree (x : ↥L) : e x ∈ unused f := (Finset.mem_filter.mp (hemem x)).1
  have headj (x : ↥L) : G.Adj (f (parent x)) (e x) := (Finset.mem_filter.mp (hemem x)).2
  let g : V → W := fun x => if hx : x ∈ L then e ⟨x,hx⟩ else f ⟨x,hx⟩
  have gleaf (x : ↥L) : g x.val = e x := by simp [g,x.property]
  have gcore (x : {v : V // v ∉ L}) : g x.val = f x := by simp [g,x.property]
  have hginj : Function.Injective g := by
    intro x y hxy
    by_cases hx : x ∈ L
    · by_cases hy : y ∈ L
      · have heq : e ⟨x,hx⟩ = e ⟨y,hy⟩ := by simpa [g,hx,hy] using hxy
        exact congrArg Subtype.val (heinj heq)
      · have heq : e ⟨x,hx⟩ = f ⟨y,hy⟩ := by simpa [g,hx,hy] using hxy
        exact (unused_not_image f ⟨y,hy⟩ (heq ▸ hefree ⟨x,hx⟩)).elim
    · by_cases hy : y ∈ L
      · have heq : f ⟨x,hx⟩ = e ⟨y,hy⟩ := by simpa [g,hx,hy] using hxy
        exact (unused_not_image f ⟨x,hx⟩ (heq.symm ▸ hefree ⟨y,hy⟩)).elim
      · have heq : f ⟨x,hx⟩ = f ⟨y,hy⟩ := by simpa [g,hx,hy] using hxy
        exact congrArg Subtype.val (f.injective heq)
  refine ⟨⟨⟨g,?_⟩,hginj⟩⟩
  intro x y hxy
  by_cases hx : x ∈ L
  · have hyparent : y = (parent ⟨x,hx⟩).val := (hleaf ⟨x,hx⟩).2 y hxy
    have hy : y ∉ L := by rw [hyparent]; exact (parent ⟨x,hx⟩).property
    have heq : (⟨y,hy⟩ : {v : V // v ∉ L}) = parent ⟨x,hx⟩ := Subtype.ext hyparent
    rw [gleaf ⟨x,hx⟩,gcore ⟨y,hy⟩,heq]
    exact (headj ⟨x,hx⟩).symm
  · by_cases hy : y ∈ L
    · have hxparent : x = (parent ⟨y,hy⟩).val := (hleaf ⟨y,hy⟩).2 x hxy.symm
      have heq : (⟨x,hx⟩ : {v : V // v ∉ L}) = parent ⟨y,hy⟩ := Subtype.ext hxparent
      rw [gcore ⟨x,hx⟩,gleaf ⟨y,hy⟩,heq]
      exact headj ⟨y,hy⟩
    · rw [gcore ⟨x,hx⟩,gcore ⟨y,hy⟩]
      exact f.toHom.map_rel hxy

/-- In a sparse complement, unused-neighbor slots have the singleton and
pairwise bounds needed by Hall.  Here `d` bounds complement degrees and `c`
bounds common complement-neighbors of distinct vertices. -/
theorem sparse_complement_slot_bounds {X I : Type*} [Fintype X] [Fintype I]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : X → W) (hf : Function.Injective f) (parent : I → X)
    (hp : Function.Injective parent) (d c : ℕ)
    (hdeg : ∀ w, Gᶜ.degree w ≤ d)
    (hcodeg : ∀ a b, a ≠ b →
      ((Gᶜ.neighborFinset a) ∩ (Gᶜ.neighborFinset b)).card ≤ c)
    (hfree : d < (unused f).card)
    (hpair : Fintype.card I + c ≤ (unused f).card) :
    (∀ i, ((unused f).filter (G.Adj (f (parent i)))).Nonempty) ∧
    (∀ i j, i ≠ j → Fintype.card I ≤
      (((unused f).filter (G.Adj (f (parent i)))) ∪
       ((unused f).filter (G.Adj (f (parent j))))).card) := by
  classical
  let C := unused f
  let slots : I → Finset W := fun i => C.filter (G.Adj (f (parent i)))
  have hout (i : I) : f (parent i) ∉ C := unused_not_image f (parent i)
  have hne (i : I) (z : W) (hz : z ∈ C) : f (parent i) ≠ z := by
    intro he
    exact hout i (he ▸ hz)
  have hslot (i : I) : (slots i).Nonempty := by
    let bad := Gᶜ.neighborFinset (f (parent i))
    have hbad : bad.card ≤ d := by
      simpa [bad] using hdeg (f (parent i))
    have hlt : bad.card < C.card := by change d < C.card at hfree; omega
    obtain ⟨z,hzC,hzbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hnot : ¬ Gᶜ.Adj (f (parent i)) z := by
      intro hh
      exact hzbad ((Gᶜ.mem_neighborFinset _ _).mpr hh)
    have hadj : G.Adj (f (parent i)) z := by
      by_contra hn
      exact hnot ((G.compl_adj _ _).mpr ⟨hne i z hzC,hn⟩)
    exact ⟨z,Finset.mem_filter.mpr ⟨hzC,hadj⟩⟩
  have hunion (i j : I) (hij : i ≠ j) :
      Fintype.card I ≤ (slots i ∪ slots j).card := by
    let a := f (parent i)
    let b := f (parent j)
    have hab : a ≠ b := hf.ne (hp.ne hij)
    let bad := C.filter fun z => Gᶜ.Adj a z ∧ Gᶜ.Adj b z
    have hbadsub : bad ⊆ Gᶜ.neighborFinset a ∩ Gᶜ.neighborFinset b := by
      intro z hz
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_inter.mpr ⟨(Gᶜ.mem_neighborFinset _ _).mpr ha,
        (Gᶜ.mem_neighborFinset _ _).mpr hb⟩
    have hbadcard : bad.card ≤ c := (Finset.card_le_card hbadsub).trans (hcodeg a b hab)
    have hgood : C \ bad ⊆ slots i ∪ slots j := by
      intro z hz
      obtain ⟨hzC,hzbad⟩ := Finset.mem_sdiff.mp hz
      by_cases hai : G.Adj a z
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hzC,hai⟩
      · have hbj : G.Adj b z := by
          by_contra hbj
          apply hzbad
          apply Finset.mem_filter.mpr
          exact ⟨hzC,(G.compl_adj _ _).mpr ⟨hne i z hzC,hai⟩,
            (G.compl_adj _ _).mpr ⟨hne j z hzC,hbj⟩⟩
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hzC,hbj⟩
    have hpartition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun z => Gᶜ.Adj a z ∧ Gᶜ.Adj b z) C)
    have hgoodcard := Finset.card_le_card hgood
    change Fintype.card I + c ≤ C.card at hpair
    change (C \ bad).card + bad.card = C.card at hpartition
    omega
  exact ⟨by simpa [slots,C] using hslot, by simpa [slots,C] using hunion⟩

/-- Deleting any collection of vertices whose unique neighbors remain
leaves a nonempty tree. -/
theorem delete_pendant_set_is_tree (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (L : Finset V)
    (parent : ↥L → {v : V // v ∉ L})
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val) :
    (T.induce {v : V | v ∉ L}).IsTree := by
  classical
  let S : Set V := {v | v ∉ L}
  have hsub : ∀ x ∉ S, (T.neighborSet x).Subsingleton := by
    intro x hx
    have hxL : x ∈ L := by simpa [S] using hx
    intro a ha b hb
    exact ((hleaf ⟨x,hxL⟩).2 a ha).trans ((hleaf ⟨x,hxL⟩).2 b hb).symm
  have hp : (T.induce S).Preconnected := hT.connected.preconnected.induce_of_degree_eq_one hsub
  obtain ⟨root⟩ := hT.connected.nonempty
  haveI : Nonempty ↥S := by
    by_cases hr : root ∈ L
    · exact ⟨⟨(parent ⟨root,hr⟩).val,(parent ⟨root,hr⟩).property⟩⟩
    · exact ⟨⟨root,hr⟩⟩
  exact ⟨⟨hp⟩,hT.isAcyclic.induce S⟩

/-- Partition of the target into deleted leaves and remaining vertices. -/
theorem core_card_add_leaves (L : Finset V) :
    Fintype.card {v : V // v ∉ L} + L.card = Fintype.card V := by
  classical
  have hh := Fintype.card_subtype_compl (fun v : V => v ∈ L)
  have heq : Fintype.card {v : V // v ∈ L} = L.card := Fintype.card_coe L
  rw [heq] at hh
  have hle := Finset.card_le_univ L
  omega

/-- Let `t` and `n` be the target and host orders.  If the complement has
maximum degree at most `d` and common-neighbor codegree at most `c`, then a
tree with `L` pendant vertices having pairwise distinct parents embeds as
soon as `t+c≤n` and `t+d<n+|L|`.  The rest of the tree is embedded greedily,
and Hall's theorem supplies the distinct images of the pendant vertices. -/
theorem tree_with_distinct_pendant_leaves_of_sparse_complement
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (L : Finset V)
    (parent : ↥L → {v : V // v ∉ L}) (hp : Function.Injective parent)
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (d c : ℕ) (hdeg : ∀ w, Gᶜ.degree w ≤ d)
    (hcodeg : ∀ a b, a ≠ b →
      ((Gᶜ.neighborFinset a) ∩ (Gᶜ.neighborFinset b)).card ≤ c)
    (hspare : Fintype.card V + c ≤ Fintype.card W)
    (hroom : Fintype.card V + d < Fintype.card W + L.card) :
    T.IsContained G := by
  classical
  let S : Set V := {v | v ∉ L}
  let T' := T.induce S
  have htree : T'.IsTree := delete_pendant_set_is_tree T hT L parent hleaf
  have hcards : Fintype.card ↥S + L.card = Fintype.card V := core_card_add_leaves L
  have hTpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hWpos : 0 < Fintype.card W := by omega
  haveI : Nonempty W := Fintype.card_pos_iff.mp hWpos
  obtain ⟨root⟩ := htree.connected.nonempty
  obtain ⟨image⟩ := (inferInstance : Nonempty W)
  have hmin : ∀ w : W, Fintype.card ↥S - 1 ≤ G.degree w := by
    intro w
    have hcom := G.degree_compl w
    have hlt := G.degree_lt_card_verts w
    have hb := hdeg w
    omega
  obtain ⟨f,_⟩ := rooted_tree_embedding (Fintype.card ↥S) T' G rfl htree hmin root image
  have hunused := unused_card (f : ↥S → W) f.injective
  have hfree : d < (unused f).card := by omega
  have hpair : Fintype.card ↥L + c ≤ (unused f).card := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨hsingle,htwo⟩ := sparse_complement_slot_bounds G f f.injective parent hp d c
    hdeg hcodeg hfree hpair
  apply extend_independent_leaves T G L parent hleaf f hsingle
  intro x y hxy
  simpa using htwo x y hxy

/-- An acyclic graph has codegree at most one.  A `C₄`-free hypothesis
would also suffice; the main theorem only assumes the numerical codegree. -/
theorem acyclic_codegree_at_most_one (F : SimpleGraph W) [DecidableRel F.Adj]
    (hF : F.IsAcyclic) : ∀ a b, a ≠ b →
      (F.neighborFinset a ∩ F.neighborFinset b).card ≤ 1 := by
  classical
  intro a b hab
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hax,hbx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hay,hby⟩ := Finset.mem_inter.mp hy
  exact Erdos548TwoHigh.acyclic_unique_common F hF a b x y hab
    ((F.mem_neighborFinset _ _).mp hax) ((F.mem_neighborFinset _ _).mp hbx)
    ((F.mem_neighborFinset _ _).mp hay) ((F.mem_neighborFinset _ _).mp hby)

/-- Near-spanning special case with at least three selected leaves having
distinct parents.  The complement need only have codegree at most one; it
may contain triangles or cycles of length at least five. -/
theorem nearspanning_of_three_distinct_pendant_leaves
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (L : Finset V) (hL : 3 ≤ L.card)
    (parent : ↥L → {v : V // v ∉ L}) (hp : Function.Injective parent)
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (horder : Fintype.card V + 1 = Fintype.card W)
    (hdeg : ∀ w, Gᶜ.degree w ≤ 3)
    (hcodeg : ∀ a b, a ≠ b →
      ((Gᶜ.neighborFinset a) ∩ (Gᶜ.neighborFinset b)).card ≤ 1) :
    T.IsContained G := by
  apply tree_with_distinct_pendant_leaves_of_sparse_complement T G hT L parent hp hleaf 3 1
    hdeg hcodeg <;> omega

#print axioms pairwise_large_unions_have_sdr
#print axioms unused_card
#print axioms extend_independent_leaves
#print axioms sparse_complement_slot_bounds
#print axioms delete_pendant_set_is_tree
#print axioms tree_with_distinct_pendant_leaves_of_sparse_complement
#print axioms acyclic_codegree_at_most_one
#print axioms nearspanning_of_three_distinct_pendant_leaves

end Erdos548SimultaneousLeaves
