import Submission.Erdos548StarTriangleCore
import Mathlib.Data.Fin.Tuple.Sort

/-! Relabeling star-of-stars branches by an arbitrary permutation, followed
by an unrestricted-order triangle-free theorem. -/
open Finset SimpleGraph Erdos548StarMajorization Erdos548StarIncidence
open Erdos548StarTriangleCore
open scoped Classical BigOperators
namespace Erdos548StarSort
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- Extend the permuted finite branch tuple by zero beyond p. -/
def branchPerm (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p)) (j : ℕ) : ℕ :=
  if hj : j < p then r (σ ⟨j,hj⟩).val else 0

@[simp] theorem branchPerm_apply (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p))
    (i : Fin p) : branchPerm p r σ i.val = r (σ i).val := by
  simp [branchPerm]

/-- Relabel the leaf sigma type by the same branch permutation. -/
noncomputable def permLeaf (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p)) :
    Leaf p (branchPerm p r σ) ≃ Leaf p r :=
  Equiv.sigmaCongr σ (fun i => Equiv.cast (congrArg Fin (branchPerm_apply p r σ i)))

noncomputable def permVertices (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p)) :
    Vertices p (branchPerm p r σ) ≃ Vertices p r :=
  Equiv.optionCongr (Equiv.sumCongr σ (permLeaf p r σ))

@[simp] theorem permVertices_center (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p)) :
    permVertices p r σ (Erdos548StarIncidence.center p (branchPerm p r σ)) =
      Erdos548StarIncidence.center p r := rfl

@[simp] theorem permVertices_stem (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p))
    (i : Fin p) : permVertices p r σ (stem p (branchPerm p r σ) i) = stem p r (σ i) := rfl

@[simp] theorem permVertices_leaf (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p))
    (z : Leaf p (branchPerm p r σ)) :
    permVertices p r σ (leaf p (branchPerm p r σ) z) = leaf p r (permLeaf p r σ z) := rfl

@[simp] theorem permLeaf_fst (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p))
    (z : Leaf p (branchPerm p r σ)) : (permLeaf p r σ z).1 = σ z.1 := rfl

/-- A branch permutation changes only vertex labels, not the target graph. -/
noncomputable def branchPermIso (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p)) :
    target p (branchPerm p r σ) ≃g target p r where
  toEquiv := permVertices p r σ
  map_rel_iff' := by
    intro x y
    let s := branchPerm p r σ
    let E := permVertices p r σ
    let rel : Vertices p s → Vertices p s → Prop := fun x y =>
      (x = Erdos548StarIncidence.center p s ∧ ∃ i, y = stem p s i) ∨
      (∃ z : Leaf p s, x = stem p s z.1 ∧ y = leaf p s z)
    let rel' : Vertices p r → Vertices p r → Prop := fun x y =>
      (x = Erdos548StarIncidence.center p r ∧ ∃ i, y = stem p r i) ∨
      (∃ z : Leaf p r, x = stem p r z.1 ∧ y = leaf p r z)
    have hrel : ∀ x y, rel x y ↔ rel' (E x) (E y) := by
      intro a b
      constructor
      · rintro (⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩)
        · exact Or.inl ⟨by simp [E,s],σ i,by simp [E,s]⟩
        · exact Or.inr ⟨permLeaf p r σ z,by simp [E,s],by simp [E,s]⟩
      · rintro (⟨ha,i,hb⟩ | ⟨z,ha,hb⟩)
        · have ha' : a = Erdos548StarIncidence.center p s := E.injective (by simpa [E,s] using ha)
          have hb' : b = stem p s (σ.symm i) := E.injective (by simpa [E,s] using hb)
          exact Or.inl ⟨ha',σ.symm i,hb'⟩
        · let z' := (permLeaf p r σ).symm z
          have hz' : permLeaf p r σ z' = z := (permLeaf p r σ).apply_symm_apply z
          have hzfst : σ z'.1 = z.1 := by
            have hh := congrArg Sigma.fst hz'
            simpa using hh
          have ha' : a = stem p s z'.1 := E.injective (by simpa [E,s,hzfst] using ha)
          have hb' : b = leaf p s z' := E.injective (by simpa [E,s,hz'] using hb)
          exact Or.inr ⟨z',ha',hb'⟩
    change E x ≠ E y ∧ (rel' (E x) (E y) ∨ rel' (E y) (E x)) ↔
      x ≠ y ∧ (rel x y ∨ rel y x)
    rw [← hrel x y,← hrel y x]
    have hne : E x ≠ E y ↔ x ≠ y := E.injective.ne_iff
    rw [hne]

/-- Permuting the branch tuple preserves its total leaf count. -/
theorem branchPrefix_perm (p : ℕ) (r : ℕ → ℕ) (σ : Equiv.Perm (Fin p)) :
    branchPrefix (branchPerm p r σ) p = branchPrefix r p := by
  classical
  have hh := Equiv.sum_comp σ (fun i : Fin p => r i.val)
  simpa [branchPrefix,← Fin.sum_univ_eq_sum_range] using hh

/-- A branch permutation sorts the branch sizes in nonincreasing order. -/
theorem exists_sorted_branch_perm (p : ℕ) (r : ℕ → ℕ) :
    ∃ σ : Equiv.Perm (Fin p),
      ∀ i j, i ≤ j → j < p → branchPerm p r σ j ≤ branchPerm p r σ i := by
  let f : Fin p → OrderDual ℕ := fun i => r i.val
  let σ := Tuple.sort f
  refine ⟨σ,?_⟩
  intro i j hij hj
  have hi : i < p := by omega
  have hmono := Tuple.monotone_sort f (show (⟨i,hi⟩ : Fin p) ≤ ⟨j,hj⟩ from hij)
  change r (σ ⟨j,hj⟩).val ≤ r (σ ⟨i,hi⟩).val at hmono
  simpa [branchPerm,hi,hj] using hmono

/-- Strict Erdős--Sós density for any labeled star of stars, without assuming
its branch sizes are sorted. -/
theorem triangle_free_star_of_stars_strict_any_order {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (k p : ℕ) (r : ℕ → ℕ)
    (hk : 1 ≤ k) (hedges : k = p+branchPrefix r p)
    (htriangle : G.CliqueFree 3)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) :
    (target p r).IsContained G := by
  classical
  obtain ⟨σ,hsorted⟩ := exists_sorted_branch_perm p r
  have hedges' : k = p+branchPrefix (branchPerm p r σ) p := by
    rw [branchPrefix_perm]
    exact hedges
  have hcopy := triangle_free_star_of_stars_strict G k p (branchPerm p r σ)
    hk hedges' hsorted htriangle hdense
  exact (show (target p r).IsContained (target p (branchPerm p r σ)) from
    ⟨(branchPermIso p r σ).symm.toCopy⟩).trans hcopy

#print axioms branchPermIso
#print axioms branchPrefix_perm
#print axioms exists_sorted_branch_perm
#print axioms triangle_free_star_of_stars_strict_any_order
end Erdos548StarSort
