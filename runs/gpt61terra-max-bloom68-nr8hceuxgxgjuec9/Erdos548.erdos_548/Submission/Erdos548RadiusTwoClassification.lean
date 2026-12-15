import Submission.Erdos548StarSort
import Submission.Erdos548AcyclicCopyIso
import Submission.Erdos548TreeParent

/-! Every finite rooted tree of height at most two is isomorphic to an
explicit star of stars.  This is a graph-classification lemma. -/
open Finset SimpleGraph Erdos548TreeParent Erdos548StarMajorization
open Erdos548StarIncidence Erdos548StarTargetTree Erdos548AcyclicCopyIso
open scoped Classical BigOperators
namespace Erdos548RadiusTwoClassification
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- A finite tree with a vertex at distance at most two from every vertex has
an explicit star-of-stars labeling, with its exact vertex count. -/
theorem radius_two_tree_is_star_of_stars {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (root : V) (hradius : ∀ x : V, T.dist root x ≤ 2) :
    ∃ (p : ℕ) (r : ℕ → ℕ), Nonempty (T ≃g target p r) ∧
      Fintype.card V = 1+p+branchPrefix r p := by
  classical
  let P : Finset V := T.neighborFinset root
  let p : ℕ := P.card
  have hP : Fintype.card ↥P = p := by simp [p]
  let e : Fin p ≃ ↥P := (Fintype.equivFinOfCardEq hP).symm
  let f : Fin p → V := fun i => (e i).val
  have hfinj : Function.Injective f := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hstem : ∀ i, T.Adj root (f i) := by
    intro i
    exact (T.mem_neighborFinset _ _).mp (e i).property
  have hparentStem : ∀ i, parent T hT root (f i) = root := by
    intro i
    rcases edge_parent T hT root root (f i) (hstem i) with h | h
    · exact (h.1 rfl).elim
    · exact h.2
  let children : Fin p → Finset V := fun i => (T.neighborFinset (f i)).erase root
  let r : ℕ → ℕ := fun j => if hj : j < p then (children ⟨j,hj⟩).card else 0
  have hr (i : Fin p) : r i.val = (children i).card := by simp [r]
  let childEnum (i : Fin p) : Fin (r i.val) ≃ ↥(children i) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(children i) = r i.val by
      rw [Fintype.card_coe,hr])).symm
  let g : Leaf p r → V := fun z => (childEnum z.1 z.2).val
  have hgmem (z : Leaf p r) : g z ∈ children z.1 := (childEnum z.1 z.2).property
  have hgroot (z : Leaf p r) : g z ≠ root := (Finset.mem_erase.mp (hgmem z)).1
  have hgadj (z : Leaf p r) : T.Adj (f z.1) (g z) := by
    exact (T.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (hgmem z)).2
  have hparentChild (z : Leaf p r) : parent T hT root (g z) = f z.1 := by
    rcases edge_parent T hT root (f z.1) (g z) (hgadj z) with h | h
    · have he : g z = root := h.2.symm.trans (hparentStem z.1)
      exact (hgroot z he).elim
    · exact h.2
  have hginj : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hpEq := congrArg (parent T hT root) he
    rw [hparentChild,hparentChild] at hpEq
    have hi : i = i' := hfinj hpEq
    subst i'
    have hj : j = j' := (childEnum i).injective (Subtype.ext he)
    subst j'
    rfl
  have hfg : ∀ i z, f i ≠ g z := by
    intro i z he
    have hpEq := congrArg (parent T hT root) he
    rw [hparentStem,hparentChild] at hpEq
    exact (hstem z.1).ne hpEq
  have hsum : Function.Injective (Sum.elim f g) := hfinj.sumElim hginj hfg
  have hrootsum : ∀ z : Fin p ⊕ Leaf p r, root ≠ Sum.elim f g z := by
    intro z
    cases z with
    | inl i => exact (hstem i).ne
    | inr z => exact (hgroot z).symm
  let F : Vertices p r → V := hostMap p r root f g
  have hF : Function.Injective F := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        have hh : root = Sum.elim f g y := he
        exact (hrootsum y hh).elim
    | some x =>
      cases y with
      | none =>
        have hh : root = Sum.elim f g x := he.symm
        exact (hrootsum x hh).elim
      | some y =>
        have hh : Sum.elim f g x = Sum.elim f g y := he
        exact congrArg some (hsum hh)
  have hpres : ∀ x y, (target p r).Adj x y → T.Adj (F x) (F y) := by
    intro x y hxy
    change x ≠ y ∧ ((_ ∨ _) ∨ (_ ∨ _)) at hxy
    rcases hxy.2 with h | h
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact hstem i
      · exact hgadj z
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact (hstem i).symm
      · exact (hgadj z).symm
  have hsurj : Function.Surjective F := by
    intro x
    by_cases hx : x = root
    · refine ⟨Erdos548StarIncidence.center p r,?_⟩
      simpa [F,hostMap,Erdos548StarIncidence.center] using hx.symm
    · by_cases hpx : parent T hT root x = root
      · have hrootx : T.Adj root x := by
          simpa [hpx] using parent_adj T hT root x hx
        let xx : ↥P := ⟨x,(T.mem_neighborFinset _ _).mpr hrootx⟩
        let i : Fin p := e.symm xx
        have hfi : f i = x := congrArg Subtype.val (e.apply_symm_apply xx)
        refine ⟨stem p r i,?_⟩
        simpa [F,hostMap,stem] using hfi
      · have hd := parent_dist_lt T hT root x hx
        have hpr : T.dist root (parent T hT root x) ≠ 0 := by
          intro hz
          have he := (hT.connected.dist_eq_zero_iff).mp hz
          exact hpx he.symm
        have hparDist : T.dist root (parent T hT root x) = 1 := by
          have hh := hradius x
          omega
        have hrootpar : T.Adj root (parent T hT root x) := dist_eq_one_iff_adj.mp hparDist
        let aa : ↥P := ⟨parent T hT root x,(T.mem_neighborFinset _ _).mpr hrootpar⟩
        let i : Fin p := e.symm aa
        have hfi : f i = parent T hT root x := congrArg Subtype.val (e.apply_symm_apply aa)
        have hxchild : x ∈ children i := by
          apply Finset.mem_erase.mpr
          refine ⟨hx,?_⟩
          apply (T.mem_neighborFinset _ _).mpr
          rw [hfi]
          exact parent_adj T hT root x hx
        let xx : ↥(children i) := ⟨x,hxchild⟩
        let j : Fin (r i.val) := (childEnum i).symm xx
        have hgj : g ⟨i,j⟩ = x := congrArg Subtype.val ((childEnum i).apply_symm_apply xx)
        refine ⟨leaf p r ⟨i,j⟩,?_⟩
        simpa [F,hostMap,leaf] using hgj
  let copy : (target p r).Copy T := ⟨⟨F,fun {x y} hxy => hpres x y hxy⟩,hF⟩
  let iso : (target p r) ≃g T := copyIsoOfSurjective (target p r) T
    (Erdos548StarTargetTree.connected p r) hT.isAcyclic copy hsurj
  have hcard := Fintype.card_congr iso.toEquiv
  rw [Erdos548StarTargetTree.card_vertices] at hcard
  exact ⟨p,r,⟨iso.symm⟩,hcard.symm⟩

#print axioms radius_two_tree_is_star_of_stars
end Erdos548RadiusTwoClassification
