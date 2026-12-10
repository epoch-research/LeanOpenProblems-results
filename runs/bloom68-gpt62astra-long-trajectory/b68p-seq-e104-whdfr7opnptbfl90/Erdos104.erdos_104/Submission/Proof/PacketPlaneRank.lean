import Submission.Proof.PacketPlaneArray
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! # Actual spoke rank by algebraic-matroid submodularity
The joint output is in BOTH of the closures of an endpoint tuple and the
decoration. Pair-independence of the two endpoint fields gives additivity
for their finite lists even when those lists have repeats. Ranks below are
ranks of finite sets in the algebraic matroid, not cardinalities of loci. -/
namespace Audit104.PacketPlane
set_option maxHeartbeats 1800000
noncomputable section
open IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k : Subfield ℂ} {P Q Z : IntermediateField k ℂ}

abbrev rankMat (k : Subfield ℂ) := AlgebraicIndependent.matroid k ℂ
abbrev dim (k : Subfield ℂ) := (rankMat k).eRk
abbrev iso (z : ℂ) : Set ℂ := {z,conj z}
abbrev entries {n : ℕ} (v : Fin n → ℂ) := ⋃ i, iso (v i)

theorem closure_eq_acl (s : Set ℂ) : (rankMat k).closure s = (acl k s : Set ℂ) := by
  rw [AlgebraicIndependent.matroid_closure_eq]; ext z
  rw [SetLike.mem_coe,Subalgebra.mem_algebraicClosure,SetLike.mem_coe,mem_acl]
  exact (IntermediateField.isAlgebraic_adjoin_iff (F := k) (s := s) (x := z)).symm

private theorem union_basis_rank {α : Type*} (M : Matroid α) {X Y I J : Set α}
    (a : M.IsBasis I X) (b : M.IsBasis J Y) (joint : M.Indep (J∪I)) (dis : Disjoint J I) :
    M.eRk (X∪Y)=M.eRk X+M.eRk Y := by
  apply le_antisymm (M.eRk_union_le_eRk_add_eRk ..)
  calc
    _ = I.encard+J.encard := congrArg₂ (·+·) a.eRk_eq_encard b.eRk_eq_encard
    _ = (J∪I).encard := (add_comm ..).trans (encard_union_eq dis).symm
    _ = M.eRk (J∪I) := joint.eRk_eq_encard.symm
    _ ≤ _ := M.eRk_mono (union_subset (b.subset.trans subset_union_right) (a.subset.trans subset_union_left))

private theorem disjoint_union (free : PairFree P Q) {I J : Set ℂ} (ip : I⊆P) (jq : J⊆Q)
    (hi : AlgebraicIndependent k ((↑) : I → ℂ)) (hj : AlgebraicIndependent k ((↑) : J → ℂ)) :
    AlgebraicIndependent k ((↑) : (J∪I : Set ℂ) → ℂ) ∧ Disjoint J I := by
  let l (i : I) : P := ⟨i,ip i.2⟩; let r (j : J) : Q := ⟨j,jq j.2⟩
  have hl : AlgebraicIndependent k l := AlgebraicIndependent.of_comp P.val hi
  have hr : AlgebraicIndependent k r := AlgebraicIndependent.of_comp Q.val hj
  let both : J ⊕ I → ℂ := Sum.elim Subtype.val Subtype.val
  have comp := hl.sumElim_comp (PairFree.indep P Q free hr)
  have eq : Sum.elim (Q.val ∘ r) (algebraMap P ℂ ∘ l) = both := funext fun i ↦ by cases i <;> rfl
  have all : AlgebraicIndependent k both := eq ▸ comp
  have dis : Disjoint J I := Set.disjoint_left.mpr (fun a aj ai ↦ Sum.inl_ne_inr
    (all.injective (a₁ := .inl ⟨a,aj⟩) (a₂ := .inr ⟨a,ai⟩) rfl))
  exact ⟨all.to_subtype_range' (by simp only [both,Sum.elim_range,Subtype.range_val]),dis⟩

/-- Additivity for arbitrary measured subsets of the two independent fields;
only bases inside those subsets are concatenated. -/
theorem dim_add (free : PairFree P Q) {X Y : Set ℂ} (xp : X⊆P) (yq : Y⊆Q) : dim k (X∪Y) = dim k X + dim k Y := by
  let M := rankMat k
  obtain ⟨I,hI⟩ := M.exists_isBasis X (subset_univ _)
  obtain ⟨J,hJ⟩ := M.exists_isBasis Y (subset_univ _)
  have hi := (AlgebraicIndependent.matroid_indep_iff (R := k) (A := ℂ) (s := I)).mp hI.indep
  have hj := (AlgebraicIndependent.matroid_indep_iff (R := k) (A := ℂ) (s := J)).mp hJ.indep
  have both := disjoint_union free (hI.subset.trans xp) (hJ.subset.trans yq) hi hj
  exact union_basis_rank M hI hJ ((AlgebraicIndependent.matroid_indep_iff (R := k) (A := ℂ)).mpr both.1) both.2

/-- Abstract submodularity step `dim(outputs) ≤ 2 dim(decoration)`;
closure and rank are taken in the same ambient field. -/
theorem common_rank (free : PairFree P Q) {X Y C H : Set ℂ} (xp : X⊆P) (yq : Y⊆Q)
    (fx : X.Finite) (fy : Y.Finite) (left : H ⊆ acl k (X∪C)) (right : H ⊆ acl k (Y∪C)) :
    dim k H ≤ dim k C + dim k C := by
  let M := rankMat k
  let A := M.closure (X∪C); let B := M.closure (Y∪C)
  have Hle : H⊆A∩B := by change H ⊆ (rankMat k).closure _ ∩ (rankMat k).closure _; rw [closure_eq_acl,closure_eq_acl]; exact subset_inter left right
  have XYle : X∪Y⊆A∪B := union_subset_union (subset_union_left.trans (M.subset_closure _ (subset_univ _)))
    (subset_union_left.trans (M.subset_closure _ (subset_univ _)))
  have bound := (add_le_add (M.eRk_mono Hle) (M.eRk_mono XYle)).trans (M.eRk_inter_add_eRk_union_le A B)
  rw [show M.eRk A = M.eRk (X∪C) from M.eRk_closure_eq _,show M.eRk B = M.eRk (Y∪C) from M.eRk_closure_eq _] at bound
  have small : M.eRk (X∪Y) ≠ ⊤ := ((M.eRk_le_encard _).trans_lt (fx.union fy).encard_lt_top).ne
  apply (ENat.add_le_add_iff_right small).mp
  calc
    _ ≤ _ := bound
    _ ≤ (M.eRk X+M.eRk C)+(M.eRk Y+M.eRk C) := add_le_add (M.eRk_union_le_eRk_add_eRk ..) (M.eRk_union_le_eRk_add_eRk ..)
    _ = _ := by change _=(M.eRk C+M.eRk C)+dim k (X∪Y); rw [dim_add free xp yq]; ac_rfl

namespace Array
variable (D : Array P Q Z)

/-- Algebraic rank of the tuple of actual *chosen* sites over the decoration.
Subtracting its marginal rank is the usual finite relative transcendence
degree. Both isotropic coordinates of each site are retained. -/
theorem spoke_rank : dim k (iso D.c.pt ∪ entries D.h) - dim k (iso D.c.pt) ≤ dim k (iso D.c.pt) := by
  let X := entries (fun i ↦ (D.a i).pt); let Y := entries (fun i ↦ (D.b i).pt); let C := iso D.c.pt
  have actual {P' : IntermediateField k ℂ} (p : Fin 7 → Pin P') : entries (fun j ↦ (p j).pt) ⊆ P' := by
    intro z hz; obtain ⟨j,hj⟩ := mem_iUnion.mp hz; rcases hj with eq|eq
    · exact eq ▸ (p j).holds.1
    · exact (mem_singleton_iff.mp eq) ▸ (p j).holds.2
  have fits (p : Fin 7 → ℂ) (ne : ∀ i, p i≠D.c.pt) (u : ∀ i, ‖p i-D.h i‖=1) :
      C∪entries D.h ⊆ acl k (entries p∪C) := by
    let F := acl k (entries p∪C)
    have : IsAlgClosed F := (algebraicClosure.isAlgClosure (adjoin k _) ℂ).isAlgClosed
    have cm : C ⊆ F := subset_union_right.trans (subset_acl _)
    have cc : Holds F.toSubfield D.c.pt := ⟨cm (by simp [C,iso]),cm (by simp [C,iso])⟩
    refine union_subset cm (iUnion_subset fun i ↦ ?_)
    have pm : iso (p i) ⊆ F := (subset_iUnion (fun j ↦ iso (p j)) i).trans (subset_union_left.trans (subset_acl _))
    have sites := closed_chord F.toSubfield ⟨pm (by simp [iso]),pm (by simp [iso])⟩ cc (ne i) (u i) (D.proper.cu i)
    exact insert_subset sites.1 (singleton_subset_iff.mpr sites.2)
  apply tsub_le_iff_right.mpr
  exact common_rank D.xy (actual D.a) (actual D.b) (finite_iUnion fun _ ↦ toFinite _) (finite_iUnion fun _ ↦ toFinite _)
    (fits _ D.proper.ac D.proper.au) (fits _ D.proper.bc D.proper.bu)

end Array
end
end Audit104.PacketPlane
