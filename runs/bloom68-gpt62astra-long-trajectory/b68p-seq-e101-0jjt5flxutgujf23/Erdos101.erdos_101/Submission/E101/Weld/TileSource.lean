import Submission.E101.Weld.TilePhysical
import Submission.E101.Process.WireSource

/-! # Finite physical adapter to `Process.Valid`

Use canonical whole-name flags on a finite (halo-complete) bank. Validity
alone supplies the port separation, packing, and incidence of named slots.
There is no global simplicity or four-cap requirement at unmarked sites. -/
namespace E101.Weld
open Finset Process
open scoped Classical
noncomputable section
variable {x : Code} {δ : ℝ} (h : Valid δ x) (pos : 0 < δ) (P : Finset Cell) (B : Finset Flag)
  (live : ∀ p ∈ P, x.live p = true) (rep : ∀ i ∈ B, isRep x i)
  (inside : ∀ p ∈ P, ∀ j, repOf x (p,j) ∈ B)

def fromCode : Patch Flag Cell where
  sites := P
  bank := B
  vel := x.vel
  off := x.off
  pos := x.pos
  role := Prod.snd
  slot p j := repOf x (p,j)
  live := inside
  port p hp j := (h.role_of_same pos (h.nameLaw.same_repOf (i := (p,j)) (live p hp))).symm
  speed i _ := abs_le.mpr ((x.1 i.1).2.2 i.2).property
  onWire p hp j := by
    obtain ⟨_,_,v,o⟩ := h.same_data (h.nameLaw.same_repOf (i := (p,j)) (live p hp))
    rw [← v,← o,Code.off]; ring
  separated p hp q hq ne := h.separated (live p hp) (live q hq) ne

include rep in
/-- The physical port-gap constant is fixed by the law, not a minimum
speed difference calculated after looking at a crop. -/
theorem fromCode_gap (d : ℕ) (hd : 4 ≤ (d:ℝ)*δ) : (fromCode h pos P B live inside).PortGap d := by
  intro i hi ri j hj rj
  have lt : i.2 < j.2 := by change i.2 = 0 at ri; change j.2 = 1 at rj; rw [ri,rj]; decide
  have gap := h.cross_vel (rep _ hi).1 (rep _ hj).1 lt
  exact hd.trans (mul_le_mul_of_nonneg_left (show δ ≤ |x.vel i-x.vel j| by linarith [neg_le_abs (x.vel i-x.vel j)]) (Nat.cast_nonneg _))

/-- Local finiteness in origin offset strips gives the full translated list;
a representative far from the observing tile is not omitted. -/
theorem finite_offset_list (x : Code) (loc : ∀ M : ℝ, {i : Flag | isRep x i ∧ |x.off i| < M}.Finite)
    (t y w : ℝ) : {i : Flag | isRep x i ∧ |x.off i+x.vel i*t-y| ≤ w}.Finite := by
  apply (loc (w+|t|+|y|+1)).subset; intro i hi
  refine ⟨hi.1,?_⟩
  have speed : |x.vel i| ≤ 1 := abs_le.mpr ((x.1 i.1).2.2 i.2).property
  have prod : |x.vel i*t| ≤ |t| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right speed (abs_nonneg t)
  calc |x.off i| = |(x.off i+x.vel i*t-y) - x.vel i*t + y| := by ring_nf
       _ ≤ |x.off i+x.vel i*t-y| + |x.vel i*t| + |y| := (abs_add_le ..).trans (add_le_add_left (abs_sub ..) _)
       _ < _ := by linarith only [hi.2,prod]

end
end E101.Weld
