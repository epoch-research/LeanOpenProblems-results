import Submission.Proof.PacketPlaneRank

/-! # Joint and two-position ranks over the measured ambient field
These equalities/inequalities use the *ranks* of the actual coordinate sets;
there is no hypothesis that different tuple positions use different clocks. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField RectangleIncidence Set
open scoped ComplexConjugate
variable {k : Subfield ℂ} {P Q Z : IntermediateField k ℂ}

private theorem both_iff {F : Subfield ℂ} {v : ℂ} : iso v ⊆ F ↔ Holds F v := by
  rw [iso,insert_subset_iff,singleton_subset_iff]; rfl

private theorem field_entries {n : ℕ} (a : Fin n → Pin P) : entries (fun j ↦ (a j).pt) ⊆ P :=
  iUnion_subset fun j ↦ both_iff.mpr (a j).holds

private theorem dim_le_clocks {V W : Set ℂ} (h : V ⊆ acl k W) : dim k V ≤ dim k W := by
  have e := (rankMat k).eRk_closure_eq W; rw [closure_eq_acl] at e
  exact ((rankMat k).eRk_mono h).trans_eq e

namespace Array
variable (D : Array P Q Z)
abbrev lefts := entries (fun j ↦ (D.a j).pt)
abbrev rights := entries (fun j ↦ (D.b j).pt)

/-- Every actual lift is algebraic over the left/right measurements. -/
theorem lift_rank : dim k ((D.lefts∪D.rights) ∪ (iso D.c.pt∪entries D.h)) = dim k D.lefts+dim k D.rights := by
  let U := D.lefts∪D.rights; let F := acl k U
  have : IsAlgClosed F := (algebraicClosure.isAlgClosure (adjoin k _) ℂ).isAlgClosed
  have pos (j) : Holds F.toSubfield (D.h j) := closed_chord F.toSubfield
    (both_iff.mp ((subset_iUnion _ j).trans (subset_union_left.trans (subset_acl U))))
    (both_iff.mp ((subset_iUnion _ j).trans (subset_union_right.trans (subset_acl U))))
    (D.proper.ab j) (D.proper.au j) (D.proper.bu j)
  have dec := closed_chord F.toSubfield (pos 0) (pos 1) (D.proper.sites.ne (by decide : (0:Fin 7) ≠ 1))
    ((norm_sub_rev ..).trans (D.proper.cu 0)) ((norm_sub_rev ..).trans (D.proper.cu 1))
  rw [← dim_add D.xy (field_entries D.a) (field_entries D.b)]
  exact (dim_le_clocks (union_subset (subset_acl U) (union_subset (both_iff.mpr dec) (iUnion_subset fun i ↦ both_iff.mpr (pos i))))).antisymm
    ((rankMat k).eRk_mono subset_union_left)

/-- First rank test of (3). Apply it to `D.swap` for right positions. -/
theorem two_position_rank {i j : Fin 7} (ne : i≠j) : dim k (iso D.c.pt) ≤ dim k (iso (D.a i).pt ∪ iso (D.a j).pt) := by
  let T := iso (D.a i).pt ∪ iso (D.a j).pt; let Y := D.rights; let F := acl k (Y∪T)
  have : IsAlgClosed F := (algebraicClosure.isAlgClosure (adjoin k _) ℂ).isAlgClosed
  have pos (l) (inT : iso (D.a l).pt ⊆ T) : Holds F.toSubfield (D.h l) := closed_chord F.toSubfield
    (both_iff.mp (inT.trans (subset_union_right.trans (subset_acl _))))
    (both_iff.mp ((subset_iUnion (fun j ↦ iso (D.b j).pt) l).trans (subset_union_left.trans (subset_acl (k := k) (Y∪T))))) (D.proper.ab l) (D.proper.au l) (D.proper.bu l)
  have dec := closed_chord F.toSubfield (pos i subset_union_left) (pos j subset_union_right) (D.proper.sites.ne ne)
    ((norm_sub_rev ..).trans (D.proper.cu i)) ((norm_sub_rev ..).trans (D.proper.cu j))
  have bound := dim_le_clocks (k := k) (V := Y∪iso D.c.pt) (W := Y∪T)
    (union_subset (subset_union_left.trans (subset_acl _)) (both_iff.mpr dec))
  have h := bound.trans ((rankMat k).eRk_union_le_eRk_add_eRk Y T)
  rw [dim_add D.yc (field_entries D.b) (both_iff.mpr D.c.holds)] at h
  have finite : Y.Finite := finite_iUnion fun _ ↦ toFinite _
  exact (ENat.add_le_add_iff_left (((rankMat k).eRk_le_encard Y).trans_lt finite.encard_lt_top).ne).mp h

end Array
end
end Audit104.PacketPlane
