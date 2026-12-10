import Submission.E101.Process.CoreWindow
import Submission.E101.Linear.MotionCore

/-! # The four-column labelling and its translations

Index the columns by the distinct *old-lab parent representatives* incident
to the chosen rows. These stay the same abstract column indices in every lab.
The translated column witness is a moved flag, not necessarily the first
representative in the new lab. Its true bits give equality of both velocity
and the sheared intercept there.
-/
namespace E101.Process.Core
open Finset Motion
open scoped Classical
noncomputable section

variable {n : ℕ} {gap : ℝ} {x : Code} {S : Finset Cell} (hx : Valid gap x) (hS : S ⊆ liveRows n x)

/-- Four distinct whole names at each retained row. -/
def label (s : S) : Role ↪ names (table n x) S where
  toFun j := ⟨repOf x (s,j), mem_names.mpr ⟨s,s.property,
    mem_table.mpr ⟨(mem_liveRows.mp (hS s.property)).1,j,rfl⟩⟩⟩
  inj' a b e := by
    have hl := (mem_liveRows.mp (hS s.property)).2
    exact (hx.same_at_live s hl a b).mp <| (hx.nameLaw.same_iff_repOf_eq
      (i := ((s : Cell),a)) (j := ((s : Cell),b)) hl hl).mpr (congrArg Subtype.val e)

@[simp] theorem label_val (s : S) (j : Role) : (label hx hS s j : Flag) = repOf x (s,j) := rfl

theorem mem_range_label (p : S) (i : names (table n x) S) :
    i ∈ Set.range (label hx hS p) ↔ ((p : Cell),(i : Flag)) ∈ table n x := by
  constructor
  · rintro ⟨j,rfl⟩; exact mem_table.mpr ⟨(mem_liveRows.mp (hS p.property)).1,j,rfl⟩
  · intro h; obtain ⟨_,j,hj⟩ := mem_table.mp h; exact ⟨j,Subtype.ext hj⟩

/-- The Gram degree counts *sites*, with no factor of four or multiplicity
from the occurrence flags of a name. -/
theorem marks_card (i : names (table n x) S) :
    (Gram.marks (label hx hS) i).card = (hits (table n x) S i).card := by
  have he : (Gram.marks (label hx hS) i).image Subtype.val = hits (table n x) S i := by
    ext p; constructor
    · intro h; obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_hits.mpr ⟨q.property,(mem_range_label hx hS q i).mp ((Gram.mem_marks _).mp hq)⟩
    · intro h; obtain ⟨hp,he⟩ := mem_hits.mp h
      exact mem_image.mpr ⟨⟨p,hp⟩,(Gram.mem_marks _).mpr ((mem_range_label hx hS ⟨p,hp⟩ i).mpr he),rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

/-- One finite table in the translated *full parent*, for any lattice root. -/
def flagCore (g : Cell) : FlagCore (Code.shift g x) (label hx hS) where
  cell s := -g + (s : Cell)
  wire i := Code.moveFlag (-g) i
  live s := by simpa only [Code.shift_live,add_neg_cancel_left] using (mem_liveRows.mp (hS s.property)).2
  same s j := by
    simpa only [Code.shift_same, Code.moveFlag, add_neg_cancel_left, label_val, Prod.eta] using
      hx.nameLaw.same_repOf (i := ((s : Cell),j)) (mem_liveRows.mp (hS s.property)).2

/-- Equality of any two role labels is *exactly* the corresponding parent
name bit. Translation neither merges nor splits columns. -/
theorem core_same_iff (g : Cell) (s t : S) (j k : Role) :
    (Code.shift g x).same ((flagCore hx hS g).cell s,j) ((flagCore hx hS g).cell t,k) = true ↔
    label hx hS s j = label hx hS t k := by
  simp only [flagCore,Code.shift_same,Code.moveFlag,add_neg_cancel_left,Subtype.ext_iff,label_val]
  exact hx.nameLaw.same_iff_repOf_eq (mem_liveRows.mp (hS s.property)).2 (mem_liveRows.mp (hS t.property)).2

@[simp] theorem core_speed (g : Cell) (i : names (table n x) S) :
    (flagCore hx hS g).speed i = x.vel i := by simp [FlagCore.speed,flagCore,Code.moveFlag]

theorem core_offset (g : Cell) (i : names (table n x) S) :
    (flagCore hx hS g).offset i = x.off i + x.vel i * (g.1 : ℝ) - (g.2 : ℝ) := by
  simp [FlagCore.offset,flagCore,Code.moveFlag]

theorem core_position (g : Cell) (s : S) :
    (Code.shift g x).pos ((flagCore hx hS g).cell s) = x.pos s - ((g.1 : ℝ),(g.2 : ℝ)) := by
  simp [flagCore]

theorem core_time (g : Cell) (s : S) : |(flagCore hx hS g).time s - (-(g.1 : ℝ))| ≤ n := by
  rw [FlagCore.time,core_position,Prod.fst_sub,sub_neg_eq_add,sub_add_cancel]
  exact (pos_bounds x (mem_liveRows.mp (hS s.property)).1).1

theorem core_port (g : Cell) (s : S) (a b : Role) (ne : a ≠ b) :
    gap ≤ |(flagCore hx hS g).speed (label hx hS s a) - (flagCore hx hS g).speed (label hx hS s b)| := by
  have hl := (mem_liveRows.mp (hS s.property)).2
  have hv (j : Role) : x.vel (label hx hS s j) = x.vel (s,j) :=
    (hx.same_data (hx.nameLaw.same_repOf (i := ((s : Cell),j)) hl)).2.2.1.symm
  simp only [core_speed,hv]
  rcases lt_or_gt_of_ne ne with lt | gt
  · linarith only [hx.cross_vel (i := ((s : Cell),a)) (j := ((s : Cell),b)) hl hl lt,
      neg_le_abs (x.vel (s,a) - x.vel (s,b))]
  · linarith only [hx.cross_vel (i := ((s : Cell),b)) (j := ((s : Cell),a)) hl hl gt,
      le_abs_self (x.vel (s,a) - x.vel (s,b))]

/-- The parent provides sup-metric separation. This implies the squared
Euclidean inequality used in the physical Gram estimate. -/
theorem core_separated (g : Cell) (s t : S) (ne : s ≠ t) :
    (1 : ℝ)^2 ≤ ((flagCore hx hS g).time t - (flagCore hx hS g).time s)^2 +
      ((flagCore hx hS g).height t - (flagCore hx hS g).height s)^2 := by
  let C := flagCore hx hS g
  have nd : C.cell t ≠ C.cell s := fun eq => ne (Subtype.ext (add_left_cancel eq).symm)
  have hd := (hx.shift g).separated (C.live t) (C.live s) nd
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,le_max_iff] at hd
  change (1 : ℝ)^2 ≤ (C.time t-C.time s)^2 + (C.height t-C.height s)^2
  change 1 ≤ |C.time t-C.time s| ∨ 1 ≤ |C.height t-C.height s| at hd
  rcases hd with h | h
  · have lo := pow_le_pow_left₀ (zero_le_one' ℝ) h 2; rw [sq_abs] at lo
    linarith [sq_nonneg (C.height t-C.height s)]
  · have lo := pow_le_pow_left₀ (zero_le_one' ℝ) h 2; rw [sq_abs] at lo
    linarith [sq_nonneg (C.time t-C.time s)]

end
end E101.Process.Core
