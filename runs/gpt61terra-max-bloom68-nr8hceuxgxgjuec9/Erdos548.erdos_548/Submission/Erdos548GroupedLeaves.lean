import Submission.Erdos548SimultaneousLeaves
import Submission.Erdos548ClosedNeighborhood

/-!
A Hall-based simultaneous extension with repeated leaf parents.  This is a
restricted embedding theorem, not a proof of unrestricted Erdős--Sós.
-/

open SimpleGraph Erdos548SimultaneousLeaves Erdos548RootedGreedy
open scoped Classical

namespace Erdos548GroupedLeaves

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- If each slot has at least the size of its group, and the union of two
slots from different groups has at least as many elements as all indices,
then Hall's condition holds. -/
theorem grouped_slots_have_sdr {I P : Type*} [Fintype I] [DecidableEq I] [DecidableEq P]
    (groups : I → P) (slots : I → Finset W)
    (hfiber : ∀ i, ((Finset.univ : Finset I).filter fun j => groups j = groups i).card ≤
      (slots i).card)
    (hpair : ∀ i j, groups i ≠ groups j → Fintype.card I ≤ (slots i ∪ slots j).card) :
    ∃ f : I → W, Function.Injective f ∧ ∀ i, f i ∈ slots i := by
  classical
  have hhall : ∀ S : Finset I, S.card ≤ (S.biUnion slots).card := by
    intro S
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi⟩ := hs
      by_cases htwo : ∃ j ∈ S, groups i ≠ groups j
      · obtain ⟨j,hj,hij⟩ := htwo
        have hsub : slots i ∪ slots j ⊆ S.biUnion slots :=
          Finset.union_subset (Finset.subset_biUnion_of_mem slots hi)
            (Finset.subset_biUnion_of_mem slots hj)
        exact (Finset.card_le_univ S).trans ((hpair i j hij).trans (Finset.card_le_card hsub))
      · have hsub : S ⊆ (Finset.univ.filter fun j => groups j = groups i) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hh
          exact htwo ⟨j,hj,fun he => hh he.symm⟩
        have hone := Finset.card_le_card (Finset.subset_biUnion_of_mem slots hi)
        exact (Finset.card_le_card hsub).trans ((hfiber i).trans hone)
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [hempty]
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hhall

/-- An injective assignment of unused host neighbors extends a core copy by
leaves, even when several leaves have the same parent. -/
theorem extend_leaves_of_assignment
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (L : Finset V) (parent : ↥L → {v : V // v ∉ L})
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (f : (T.induce {v : V | v ∉ L}).Copy G)
    (e : ↥L → W) (heinj : Function.Injective e)
    (hemem : ∀ x, e x ∈ (unused f).filter (G.Adj (f (parent x)))) :
    T.IsContained G := by
  classical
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

/-- Slot-cardinality bounds in a sparse complement.  Each slot has at least
`r` elements; slots with distinct parent images have a sufficiently large
union.  Repeated parents are allowed. -/
theorem grouped_sparse_complement_slot_bounds {X I : Type*} [Fintype X] [Fintype I]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (f : X → W) (hf : Function.Injective f) (parent : I → X) (d c r : ℕ)
    (hdeg : ∀ w, Gᶜ.degree w ≤ d)
    (hcodeg : ∀ a b, a ≠ b →
      ((Gᶜ.neighborFinset a) ∩ (Gᶜ.neighborFinset b)).card ≤ c)
    (hfree : d + r ≤ (unused f).card)
    (hpair : Fintype.card I + c ≤ (unused f).card) :
    (∀ i, r ≤ ((unused f).filter (G.Adj (f (parent i)))).card) ∧
    (∀ i j, parent i ≠ parent j → Fintype.card I ≤
      (((unused f).filter (G.Adj (f (parent i)))) ∪
       ((unused f).filter (G.Adj (f (parent j))))).card) := by
  classical
  let C := unused f
  let slots : I → Finset W := fun i => C.filter (G.Adj (f (parent i)))
  have hout (i : I) : f (parent i) ∉ C := unused_not_image f (parent i)
  have hne (i : I) (z : W) (hz : z ∈ C) : f (parent i) ≠ z := by
    intro he
    exact hout i (he ▸ hz)
  have hslot (i : I) : r ≤ (slots i).card := by
    let bad := C.filter (Gᶜ.Adj (f (parent i)))
    have hbadsub : bad ⊆ Gᶜ.neighborFinset (f (parent i)) := by
      intro z hz
      exact (Gᶜ.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hz).2
    have hbadcard : bad.card ≤ d := (Finset.card_le_card hbadsub).trans (hdeg (f (parent i)))
    have hgood : C \ bad ⊆ slots i := by
      intro z hz
      obtain ⟨hzC,hzbad⟩ := Finset.mem_sdiff.mp hz
      have hadj : G.Adj (f (parent i)) z := by
        by_contra hn
        exact hzbad (Finset.mem_filter.mpr ⟨hzC,(G.compl_adj _ _).mpr ⟨hne i z hzC,hn⟩⟩)
      exact Finset.mem_filter.mpr ⟨hzC,hadj⟩
    have hpartition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (Gᶜ.Adj (f (parent i))) C)
    have hgoodcard := Finset.card_le_card hgood
    change d + r ≤ C.card at hfree
    change (C \ bad).card + bad.card = C.card at hpartition
    omega
  have hunion (i j : I) (hij : parent i ≠ parent j) :
      Fintype.card I ≤ (slots i ∪ slots j).card := by
    let a := f (parent i)
    let b := f (parent j)
    have hab : a ≠ b := hf.ne hij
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

/-- Simultaneous leaf embedding with repeated parents.  Let `r` bound the
number of selected leaves at any one parent, and let `d,c` bound the maximum
degree and pairwise codegree of the host complement.  For target order `t`
and host order `n`, the sufficient inequalities are `t+c≤n` and
`t+d+r≤n+|L|`. -/
theorem tree_with_grouped_leaves_of_sparse_complement
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (L : Finset V)
    (parent : ↥L → {v : V // v ∉ L})
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (d c r : ℕ) (hdeg : ∀ w, Gᶜ.degree w ≤ d)
    (hcodeg : ∀ a b, a ≠ b →
      ((Gᶜ.neighborFinset a) ∩ (Gᶜ.neighborFinset b)).card ≤ c)
    (hfiber : ∀ i : ↥L,
      ((Finset.univ : Finset ↥L).filter fun j => parent j = parent i).card ≤ r)
    (hspare : Fintype.card V + c ≤ Fintype.card W)
    (hroom : Fintype.card V + d + r ≤ Fintype.card W + L.card) :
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
  have hfree : d + r ≤ (unused f).card := by omega
  have hpair : Fintype.card ↥L + c ≤ (unused f).card := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨hsingle,htwo⟩ := grouped_sparse_complement_slot_bounds G f f.injective parent d c r
    hdeg hcodeg hfree hpair
  let slots : ↥L → Finset W := fun x => (unused f).filter (G.Adj (f (parent x)))
  have hgroup : ∀ i : ↥L,
      ((Finset.univ : Finset ↥L).filter fun j => parent j = parent i).card ≤
        (slots i).card := by
    intro i
    exact (hfiber i).trans (hsingle i)
  obtain ⟨e,heinj,hemem⟩ := grouped_slots_have_sdr parent slots hgroup htwo
  exact extend_leaves_of_assignment T G L parent hleaf f e heinj hemem

/-- Closed-neighborhood form of the grouped-leaf theorem.  If a target has
`|L|` selected leaves with at most `r` at any parent, minimum degree
`t−|L|−1+r` and all distinct closed-neighborhood unions of size at least
`t` suffice. -/
theorem tree_with_grouped_leaves_of_closed_unions
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hT : T.IsTree) (L : Finset V)
    (parent : ↥L → {v : V // v ∉ L})
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (r : ℕ) (hr : r ≤ L.card)
    (hfiber : ∀ i : ↥L,
      ((Finset.univ : Finset ↥L).filter fun j => parent j = parent i).card ≤ r)
    (horder : Fintype.card V ≤ Fintype.card W)
    (hmin : ∀ w, Fintype.card V - L.card - 1 + r ≤ G.degree w)
    (hunion : ∀ a b, a ≠ b → Fintype.card V ≤
      (Erdos548ClosedNeighborhood.closedNeighbors G a ∪
        Erdos548ClosedNeighborhood.closedNeighbors G b).card) : T.IsContained G := by
  classical
  let t := Fintype.card V
  let n := Fintype.card W
  let d := n-t+L.card-r
  let c := n-t
  have hcards := core_card_add_leaves L
  have htree := delete_pendant_set_is_tree T hT L parent hleaf
  have hcore : 0 < Fintype.card {v : V // v ∉ L} :=
    Fintype.card_pos_iff.mpr htree.connected.nonempty
  have hdeg : ∀ w, Gᶜ.degree w ≤ d := by
    intro w
    have hcom := G.degree_compl w
    have hlt := G.degree_lt_card_verts w
    have hm := hmin w
    change t ≤ n at horder
    change Fintype.card {v : V // v ∉ L} + L.card = t at hcards
    change t - L.card - 1 + r ≤ G.degree w at hm
    change Gᶜ.degree w = n - 1 - G.degree w at hcom
    change G.degree w < n at hlt
    dsimp [d]
    omega
  have hcodeg : ∀ a b, a ≠ b →
      (Gᶜ.neighborFinset a ∩ Gᶜ.neighborFinset b).card ≤ c := by
    intro a b hab
    have hh := Erdos548ClosedNeighborhood.closed_union_add_codegree G a b
    have hu := hunion a b hab
    change t ≤ (Erdos548ClosedNeighborhood.closedNeighbors G a ∪
      Erdos548ClosedNeighborhood.closedNeighbors G b).card at hu
    change (Erdos548ClosedNeighborhood.closedNeighbors G a ∪
      Erdos548ClosedNeighborhood.closedNeighbors G b).card +
      (Gᶜ.neighborFinset a ∩ Gᶜ.neighborFinset b).card = n at hh
    change t ≤ n at horder
    dsimp [c]
    omega
  apply tree_with_grouped_leaves_of_sparse_complement T G hT L parent hleaf d c r hdeg hcodeg hfiber
  · dsimp [c,t,n]
    omega
  · dsimp [d,t,n]
    omega

#print axioms grouped_slots_have_sdr
#print axioms extend_leaves_of_assignment
#print axioms grouped_sparse_complement_slot_bounds
#print axioms tree_with_grouped_leaves_of_sparse_complement
#print axioms tree_with_grouped_leaves_of_closed_unions

end Erdos548GroupedLeaves
