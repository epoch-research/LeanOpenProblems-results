import Submission.R970.MarkedBoxes12
import Submission.R970.CellProfile4
import Submission.R970.ListGrid4

/-! A `CellProfile4.Profile` and the literal full list grid attached to the
same certified tag of the primary Rosser producer. The final free slot is the
row; the terminal belongs to the independent prime interval `B.terms T`. -/
namespace MarkedBox12
open Erdos970.CellProfile4 Erdos970.RadialFreeze4 Forced12 Real Finset
noncomputable section

/-- The lanes, membership and edges are those of the original prime mesh. -/
def markedLanes2 (B : Config) : Lanes B.η :=
  Lanes.ofEdges (idx B.η) (cell B.η) (left B.η) (mem_cell B.hη)
    (fun _ hp ↦ ⟨(idx_bounds B.hη hp).1, (idx_bounds B.hη hp).2.le⟩)

/-- A profile retaining the indices of the literal tag. There is only one
chosen height, shared by all short slots and the row. -/
structure CellDeck2 (B : Config) (T : Tag) where
  Y : ℝ
  lower : B.lo ≤ Y
  upper : Y ≤ B.hi
  width : T.axes.length = B.s + 1
  F : Profile B.s (markedLanes2 B) Y
  key_eq : ∀ j, F.key j = keyAt T.axes width j

namespace Config.Certified
variable {B : Config} {S : Finset (List ℕ)} {w W : ℝ}

theorem exists_cellDeck2 (c : B.Certified S w W) {T : Tag} (hT : T ∈ B.tags S) :
    Nonempty (CellDeck2 B T) := by
  let sh := c.shape T hT
  obtain ⟨Y,l,u,hY,slots,_⟩ := sh.geometry
  have span (i : Fin (B.s+1)) := slots i.val (sh.size.symm ▸ i.isLt)
  let F : Profile B.s (markedLanes2 B) Y :=
    Profile.ofHulls (markedLanes2 B) T.axes sh.size (sh.ordered.imp Nat.ne_of_lt) hY
      (fun i ↦ (span i).1) (fun i ↦ by
        obtain ⟨b,t⟩ := (slot_spans B.s i.val).1 i.isLt
        exact ⟨(mul_le_mul_of_nonneg_right b.le hY.le).trans (span i.castSucc).2.1,
          (span i.castSucc).2.2.trans (mul_le_mul_of_nonneg_right t.le hY.le)⟩)
      (by
        obtain ⟨b,t⟩ := (slot_spans B.s B.s).2.1 rfl
        exact ⟨(mul_le_mul_of_nonneg_right ((by norm_num : (47:ℝ)/100 ≤ 48/100).trans b.le) hY.le).trans
          (span (Fin.last _)).2.1, (span (Fin.last _)).2.2.trans
          (mul_le_mul_of_nonneg_right (t.le.trans (by norm_num)) hY.le)⟩)
  exact ⟨⟨Y,l,u,sh.size,F,fun _ ↦ rfl⟩⟩

/-- A single choice per tag, independent of residue labels and of the terminal. -/
def cellDeck2 (c : B.Certified S w W) {T : Tag} (hT : T ∈ B.tags S) : CellDeck2 B T :=
  Classical.choice (c.exists_cellDeck2 hT)
end Config.Certified

namespace CellDeck2
variable {B : Config} {T : Tag} (A : CellDeck2 B T)
abbrev box := A.F.toPrimeBox

theorem axis_eq (i : Fin B.s) : A.box.S i = cell B.η (T.axes[i.val]'(by rw [A.width]; omega)) := by
  change cell B.η (A.F.key i.castSucc) = _
  rw [A.key_eq]; rfl

theorem row_eq : A.box.R = cell B.η (T.axes[B.s]'(by rw [A.width]; omega)) := by
  change cell B.η (A.F.key (Fin.last B.s)) = _
  rw [A.key_eq]; rfl

/-- The actual certified list grid, with no guard or terminal appended. -/
theorem isListGrid : A.box.IsListGrid (grid B.η T.axes) :=
  PrimeBox.IsListGrid.ofLanes T.axes A.width (idx B.η) (cell B.η)
    (fun _ ↦ mem_grid B.hη) (fun _ _ ↦ mem_cell B.hη) A.axis_eq A.row_eq

/-- Every encoded vertex gives a genuine parent in the original, weighted
family, including when there are no short slots. -/
theorem parent_mem {S : Finset (List ℕ)} (hT : T ∈ B.tags S) {P : ℕ} (hP : P ∈ B.terms T)
    (x : A.box.Vertex) (r : A.box.R) : T.parent P (A.box.encode x r) ∈ B.family S :=
  mem_biUnion.mpr ⟨T,hT,B.mem_parents.mpr ⟨P,hP,A.box.encode x r,A.isListGrid.encode_mem x r,rfl⟩⟩

end CellDeck2
end
end MarkedBox12
