import Submission.ShadowPencilDiscard
import Submission.ShadowPencilBoard

/-! # Pencils of a chart and the reverse switch count

Inject clean *quartets into successful switches*, rather than trying to count
all switch presentations of a failed quartet. In the target, the frame and
three switch indices determine the fourth index by the mate permutation.
Within that one frame every position recovers its actual chart point.
-/

namespace Shadow713.Pencil

open Finset Detour713
open scoped Classical
noncomputable section

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}

/-- A base line with three ordered anchors. Allowing repeated anchors only
enlarges the capacity bound; none has to be a typical point in advance. -/
abbrev Frame (I : P → L → Prop) := (l : L) × (Axis → ↥(neigh (dual I) l))

abbrev anc (f : Frame I) (d : Axis) : P := (f.2 d).val

theorem card_frame_le {D : ℕ} (hl : ∀ l, degree (dual I) l ≤ D) :
    Fintype.card (Frame I) ≤ Fintype.card L * D^3 := by
  simp only [Frame, Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe, card_axis]
  simpa only [sum_const, card_univ, Nat.nsmul_eq_mul, degree] using
    sum_le_sum (s := (univ : Finset L)) (fun l _ ↦ Nat.pow_le_pow_left (hl l) 3)

/-- The three side lines really join the point to the anchors, and each
pair of those side lines determines the point. Conditions are local to an entry. -/
structure Certified (f : Frame I) (v : P × (Axis → L)) : Prop where
  incident : ∀ d, I v.1 (v.2 d)
  anchored : ∀ d, I (anc f d) (v.2 d)
  join_one : ∀ d, codeg I v.1 (anc f d) = 1
  meet_one : ∀ d e, d ≠ e → codeg (dual I) (v.2 d) (v.2 e) = 1

abbrev Cell (f : Frame I) := {v : P × (Axis → L) // Certified f v}

theorem cell_pair {f : Frame I} {a b : Cell f} {d e : Axis} (hne : d ≠ e)
    (hd : a.val.2 d = b.val.2 d) (he : a.val.2 e = b.val.2 e) : a = b := by
  have hp : a.val.1 = b.val.1 := same_common (a.property.meet_one d e hne)
    ⟨a.property.incident d, a.property.incident e⟩
    ⟨hd ▸ b.property.incident d, he ▸ b.property.incident e⟩
  refine Subtype.ext (Prod.ext hp (funext fun t ↦ ?_))
  exact same_common (a.property.join_one t) ⟨a.property.incident t, a.property.anchored t⟩
    ⟨hp ▸ b.property.incident t, b.property.anchored t⟩

private def numbering {A : Type*} (s : Finset A) {D : ℕ} (hs : s.card ≤ D) : ↥s ↪ Fin D :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hs))

variable {D : ℕ} (hp : ∀ p, degree I p ≤ D)

def index (f : Frame I) (d : Axis) (c : Cell f) : Fin D :=
  numbering (neigh I (anc f d)) (hp _) ⟨c.val.2 d, mem_neigh.mpr (c.property.anchored d)⟩

theorem index_eq {f : Frame I} {a b : Cell f} {d : Axis} :
    index hp f d a = index hp f d b ↔ a.val.2 d = b.val.2 d :=
  (numbering _ (hp (anc f d))).injective.eq_iff.trans Subtype.ext_iff

def board (f : Frame I) : Board (Cell f) D where
  idx := index hp f
  pair hde _ _ h₁ h₂ := cell_pair hde ((index_eq hp).mp h₁) ((index_eq hp).mp h₂)

def frameOf (x : Presented I) : Frame I :=
  ⟨(witness x).base, fun d ↦ ⟨(witness x).anchor d, mem_neigh.mpr ((witness x).onBase d)⟩⟩

def entry (x : CleanQ I) (z : Corner) : Cell (frameOf x.val) :=
  ⟨(x.val.val z, atSide x.val z),
    ⟨(witness x.val).cornerOn z, fun d ↦ (witness x.val).anchorOn d _, x.property.1 z, x.property.2 z⟩⟩

/-- The two side numbers in this frame, for each of the three axes. -/
def label (x : CleanQ I) (d : Axis) (b : Bool) : Fin D :=
  numbering (neigh I ((witness x.val).anchor d)) (hp _)
    ⟨(witness x.val).side d b, mem_neigh.mpr ((witness x.val).anchorOn d b)⟩

theorem row_label (x : CleanQ I) (r c : Bool) :
    (board hp (frameOf x.val)).table.row (label hp x .row r) (label hp x .col c) = label hp x .symb (r.xor c) :=
  (board hp _).table_cell (entry x (r,c))

theorem mate_label (x : CleanQ I) : (board hp (frameOf x.val)).table.mate
    (label hp x .row false) (label hp x .row true) (label hp x .col false) = label hp x .col true := by
  apply ((board hp (frameOf x.val)).table.row _).injective
  rw [SwitchTable.row_mate, row_label, row_label]
  rfl

def trial (x : CleanQ I) : SwitchTable.Triple D :=
  (label hp x .row false, label hp x .row true, label hp x .col false)

theorem trial_hit (x : CleanQ I) : trial hp x ∈ hits (board hp (frameOf x.val)).table := by
  apply (mem_hits _).mpr
  refine ⟨?_, (board hp _).occupied_cell (entry x (false,false))⟩
  rw [mate_label, row_label, row_label]
  rfl

abbrev Packed := (f : Frame I) × ↥(hits (board hp f).table)

def pack (x : CleanQ I) : Packed hp := ⟨frameOf x.val, trial hp x, trial_hit hp x⟩

private def position (T : SwitchTable D) (t : SwitchTable.Triple D) (z : Corner) : Fin D × Fin D :=
  (if z.1 then t.2.1 else t.1, if z.2 then T.mate t.1 t.2.1 t.2.2 else t.2.2)

private def Reads (k : Packed hp) (q : Corner → P) : Prop :=
  ∀ z, ∃ c : Cell k.1, c.val.1 = q z ∧
    ((board hp k.1).idx .row c, (board hp k.1).idx .col c) = position (board hp k.1).table k.2.val z

private theorem pack_reads (x : CleanQ I) : Reads hp (pack hp x) x.val.val := by
  rintro ⟨r,c⟩
  refine ⟨entry x (r,c), rfl, ?_⟩
  change (label hp x .row r, label hp x .col c) = position (board hp (frameOf x.val)).table (trial hp x) (r,c)
  cases r <;> cases c <;> simp only [position, trial, Bool.false_eq_true, ↓reduceIte, mate_label]

/-- Recover the original ordered point quartet from the ordered switch, with
no hypothesis about any other presentation that quartet might have. -/
theorem pack_injective : Function.Injective (pack hp) := by
  intro x y he
  have hy := pack_reads hp y
  rw [← he] at hy
  apply Subtype.ext; apply Subtype.ext; funext z
  obtain ⟨a,ha,ia⟩ := pack_reads hp x z
  obtain ⟨b,hb,ib⟩ := hy z
  have eq := ia.trans ib.symm
  have hab := (board hp (pack hp x).1).pair (by decide : Axis.row ≠ .col)
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  exact ha.symm.trans ((congrArg (fun c ↦ c.val.1) hab).trans hb)

theorem clean_le_total_hits : Fintype.card (CleanQ I) ≤ ∑ f : Frame I, (hits (board hp f).table).card := by
  simpa only [Packed, Fintype.card_sigma, Fintype.card_coe] using
    Fintype.card_le_of_injective _ (pack_injective hp)

end
end Shadow713.Pencil
