import Submission.LowerDefs
import Submission.CompressProjection
import Submission.CompressInterpolation

namespace E571
namespace Compression

/-- All coefficients off the selected slice, and all coordinates of the placed vertices. -/
private abbrev Retained (P : Template) (t : Fin P.nh) :=
  (Fin P.nu × {t' : Fin P.nh // t' ≠ t} × Fin P.ns) ⊕
  ((P.R ⊕ (Fin P.samp × P.U)) × (Fin P.nz ⊕ Fin P.nu))

private theorem retained_card (P : Template) (h : P.nu ≤ P.ne) (t : Fin P.nh) :
    Fintype.card (Retained P t) = Fintype.card P.Indices + P.ne * P.nr := by
  classical
  have hz : P.nz + P.nu = P.ne := Nat.sub_add_cancel h
  have hrest : Fintype.card {t' : Fin P.nh // t' ≠ t} = P.nh - 1 := by
    simpa only [Fintype.card_fin, Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun t' : Fin P.nh => t' = t)
  simp only [Retained, Template.Indices, CIdx, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, hrest]
  change P.nu * ((P.nh - 1) * P.ns) + (P.nr + P.samp * P.nu) * (P.nz + P.nu) =
    P.nu * (P.nh * P.ns) + P.ne * P.nr
  rw [hz]
  simp only [Template.nh, Nat.add_sub_cancel, Template.ns]
  ring

end Compression
open Compression

/-- Compress a sample by omitting the coefficient slice recovered from its edges. -/
theorem compress (P : Template) (h : P.nu ≤ P.ne) : P.Compress := by
  classical
  intro K _ _ c f hadj
  let S := P.power P.samp
  have hE : Fintype.card S.E = P.ns := by
    change Fintype.card (Fin P.samp × P.E) = P.ne * P.samp
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hz : P.nz + P.nu = P.ne := Nat.sub_add_cancel h
  have hsize : Fintype.card S.E * Fintype.card S.E * (P.nz + P.nu + P.nz) < P.nh := by
    rw [hE, hz]
    change P.ns * P.ns * (P.ne + P.nz) < (P.ne + P.nz + 1) * (P.ns + 1)^2 + 1
    rw [Nat.mul_comm (P.ne + P.nz + 1) ((P.ns + 1)^2), pow_two]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      (Nat.le_succ _))
  obtain ⟨a,b,t,hr,ht⟩ := separating_edges S (c := c) f (fun e => hadj e.1 e.2) hsize
  let value : Retained P t → K := Sum.elim
    (fun k => c (k.1, k.2.1.val, k.2.2)) (fun k => f k.1 k.2)
  let num := Fintype.equivFinOfCardEq (retained_card P h t)
  let g : Fin (Fintype.card P.Indices + P.ne * P.nr) → K := fun j => value (num.symm j)
  let L := IntermediateField.adjoin ℚ (Set.range g)
  have hgen (k : Retained P t) : value k ∈ L := by
    apply IntermediateField.subset_adjoin ℚ (Set.range g)
    exact ⟨num k, by simp [g]⟩
  have hv (v d) : f v d ∈ L := hgen (.inr (v,d))
  have hc (i t' j) (hnt : t' ≠ t) : c (i,t',j) ∈ L := hgen (.inl (i,⟨t',hnt⟩,j))
  refine ⟨g, ?_, hv⟩
  rintro ⟨i,t',j⟩
  by_cases hh : t' = t
  · subst t'
    exact recover_slice L hE hr ht (fun e => hv (a e)) (fun e => hv (b e)) hc i j
  · exact hc _ _ _ hh

end E571
