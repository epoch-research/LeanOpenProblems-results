import Submission.E101.Process.Code
import Submission.E101.Geometry.DenseSource

/-! # Exact finite encoding in half-open cells

`siteCell S r` is the floor of the *true* site on both axes; `encode S`
uses its fractional coordinates and original ordered slots. An empty flag
has no name (in particular two empty flags do **not** compare equal).
`rootCode S g = Code.shift g (encode S)` uses the sign convention that
`siteCell S r = g + p` puts row `r` in local cell `p`.

The `root_*_of_cell(s)` lemmas read coordinates and equality bits without
unfolding the choice of a row. `rootOff S g w` is the intercept in this lab.
-/
namespace E101.Process
open Finset
open scoped Classical
noncomputable section

variable {gap c B : ℝ} (S : Restart.Sample gap c B)

/-- Integer address, in `(time,height)` order. -/
def siteCell (r : S.R) : Cell := (⌊(S.D.pos r).1⌋, ⌊(S.D.pos r).2⌋)

theorem siteCell_eq_iff (r : S.R) (p : Cell) : siteCell S r = p ↔
    (S.D.pos r).1 ∈ Set.Ico (p.1 : ℝ) (p.1 + 1 : ℝ) ∧
    (S.D.pos r).2 ∈ Set.Ico (p.2 : ℝ) (p.2 + 1 : ℝ) := by
  simp only [Prod.ext_iff, siteCell, Int.floor_eq_iff, Set.mem_Ico]

private theorem abs_sub_lt_one_of_floor_eq {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a-b| < 1 := by
  obtain ⟨ha, ha'⟩ := Int.floor_eq_iff.mp h
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Endpoints do not pose a tie problem: equality of the two floor
coordinates would give sup distance **strictly** below the mesh spacing. -/
theorem siteCell_injective : Function.Injective (siteCell S) := by
  intro r s e
  by_contra ne
  exact (not_lt_of_ge (S.good.separated ne))
    (max_lt (abs_sub_lt_one_of_floor_eq (congrArg Prod.fst e))
      (abs_sub_lt_one_of_floor_eq (congrArg Prod.snd e)))

/-- Partial inverse to `siteCell`. No nonemptiness of the row type is needed. -/
def siteAt (p : Cell) : Option S.R :=
  if h : ∃ r, siteCell S r = p then some h.choose else none

@[simp] theorem siteAt_eq_some_iff {p : Cell} {r : S.R} :
    siteAt S p = some r ↔ siteCell S r = p := by
  unfold siteAt
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => siteCell_injective S (h.choose_spec.trans e.symm)⟩
  · exact ⟨by simp, fun e => (h ⟨_,e⟩).elim⟩

@[simp] theorem siteAt_siteCell (r : S.R) : siteAt S (siteCell S r) = some r :=
  (siteAt_eq_some_iff S).2 rfl

/-- Unlike a real tile in the compact alphabet, a finite fractional part
never takes the value 1. -/
def unitFrac (z : ℝ) : UnitSeg :=
  ⟨Int.fract z, Int.fract_nonneg z, (Int.fract_lt_one z).le⟩

def emptyTile : Tile :=
  (false, (⟨0, by simp⟩, ⟨0, by simp⟩), fun _ => ⟨0, by simp⟩)

def rowTile (r : S.R) : Tile :=
  (true, (unitFrac (S.D.pos r).1, unitFrac (S.D.pos r).2),
    fun k => ⟨S.D.vel (S.D.slot r k), abs_le.mp (S.good.speed _)⟩)

/-- The original name at a flag, or no name on an empty cell. -/
def wireAt (i : Flag) : Option S.W :=
  (siteAt S i.1).map fun r => S.D.slot r i.2

theorem wireAt_eq_some_iff (i : Flag) (w : S.W) : wireAt S i = some w ↔
    ∃ r, siteCell S r = i.1 ∧ S.D.slot r i.2 = w := by
  simp only [wireAt, Option.map_eq_some_iff, siteAt_eq_some_iff]

/-- All rows are encoded. Equality is *named*, not tested by comparing two
floating geometric readings, and is false unless both flags have a name. -/
def encode : Code :=
  (fun p => match siteAt S p with | some r => rowTile S r | none => emptyTile,
   fun ij => decide (∃ w, wireAt S ij.1 = some w ∧ wireAt S ij.2 = some w))

def rootCode (g : Cell) : Code := Code.shift g (encode S)

theorem shift_rootCode (h g : Cell) : Code.shift h (rootCode S g) = rootCode S (h+g) :=
  (Code.shift_add (encode S) h g).symm

/-- Actual translated intercept `h + v*g.t - g.y`. -/
def rootOff (g : Cell) (w : S.W) : ℝ := S.D.off w + S.D.vel w * (g.1 : ℝ) - (g.2 : ℝ)

theorem encode_tile_of_cell {r : S.R} {p : Cell} (hr : siteCell S r = p) :
    (encode S).1 p = rowTile S r := by simp [encode, (siteAt_eq_some_iff S).2 hr]

theorem encode_tile_of_empty {p : Cell} (h : ¬ ∃ r, siteCell S r = p) :
    (encode S).1 p = emptyTile := by simp [encode, siteAt, h]

@[simp] theorem root_live_iff (g p : Cell) :
    (rootCode S g).live p = true ↔ ∃ r, siteCell S r = g + p := by
  by_cases h : ∃ r, siteCell S r = g + p
  · obtain ⟨r, hr⟩ := h
    exact iff_of_true (by simp [rootCode, Code.live, Code.shift, encode_tile_of_cell S hr, rowTile]) ⟨r,hr⟩
  · simp [rootCode, Code.live, Code.shift, encode_tile_of_empty S h, emptyTile, h]

theorem root_loc_lt_one (g p : Cell) :
    ((rootCode S g).loc p).1 < 1 ∧ ((rootCode S g).loc p).2 < 1 := by
  by_cases h : ∃ r, siteCell S r = g + p
  · obtain ⟨r, hr⟩ := h
    simpa only [rootCode, Code.loc, Code.shift, encode_tile_of_cell S hr, rowTile, unitFrac]
      using And.intro (Int.fract_lt_one (S.D.pos r).1) (Int.fract_lt_one (S.D.pos r).2)
  · simp [rootCode, Code.loc, Code.shift, encode_tile_of_empty S h, emptyTile]

/-- Both fractional coordinates are half-open in every finite code,
including its all-zero background. -/
theorem root_loc_mem_Ico (g p : Cell) :
    ((rootCode S g).loc p).1 ∈ Set.Ico (0:ℝ) 1 ∧ ((rootCode S g).loc p).2 ∈ Set.Ico (0:ℝ) 1 :=
  let t := (rootCode S g).1 p
  ⟨⟨t.2.1.1.property.1, (root_loc_lt_one S g p).1⟩, ⟨t.2.1.2.property.1, (root_loc_lt_one S g p).2⟩⟩

theorem root_speed (g : Cell) (i : Flag) : |(rootCode S g).vel i| ≤ 1 :=
  abs_le.2 (((rootCode S g).1 i.1).2.2 i.2).property

theorem root_empty_tile {g p : Cell} (h : (rootCode S g).live p = false) :
    (rootCode S g).1 p = emptyTile :=
  encode_tile_of_empty S fun e => Bool.eq_false_iff.1 h ((root_live_iff S g p).2 e)

theorem root_vel_of_cell (g : Cell) (i : Flag) {r : S.R} (hr : siteCell S r = g + i.1) :
    (rootCode S g).vel i = S.D.vel (S.D.slot r i.2) := by
  simp only [rootCode, Code.vel, Code.shift, encode_tile_of_cell S hr, rowTile]

theorem root_pos_of_cell (g p : Cell) {r : S.R} (hr : siteCell S r = g+p) :
    (rootCode S g).pos p = S.D.pos r - ((g.1 : ℝ), (g.2 : ℝ)) := by
  have orig : (encode S).pos (siteCell S r) = S.D.pos r := by
    simp only [Code.pos, Code.loc, encode_tile_of_cell S (rfl : siteCell S r = _)]
    apply Prod.ext <;> dsimp only [siteCell, rowTile, unitFrac, Int.fract] <;> ring
  rw [rootCode, Code.shift_pos, ← hr, orig]

theorem root_off_of_cell (g : Cell) (i : Flag) {r : S.R} (hr : siteCell S r = g + i.1) :
    (rootCode S g).off i = rootOff S g (S.D.slot r i.2) := by
  rw [Code.off, root_pos_of_cell S _ _ hr, root_vel_of_cell S _ _ hr]
  dsimp only [rootOff, Prod.fst_sub, Prod.snd_sub]
  linear_combination -(S.D.on_wire r i.2)

theorem root_same_iff (g : Cell) (i j : Flag) : (rootCode S g).same i j = true ↔
    ∃ r s, siteCell S r = g+i.1 ∧ siteCell S s = g+j.1 ∧ S.D.slot r i.2 = S.D.slot s j.2 := by
  change decide (∃ w, wireAt S (Code.moveFlag g i) = some w ∧
    wireAt S (Code.moveFlag g j) = some w) = true ↔ _
  rw [decide_eq_true_eq]
  simp only [wireAt_eq_some_iff, Code.moveFlag]
  constructor
  · rintro ⟨_, ⟨r,hr,rfl⟩, s,hs,e⟩; exact ⟨r,s,hr,hs,e.symm⟩
  · rintro ⟨r,s,hr,hs,e⟩; exact ⟨_,⟨r,hr,rfl⟩,s,hs,e.symm⟩

theorem root_same_of_cells (g : Cell) (i j : Flag) {r s : S.R}
    (hr : siteCell S r = g+i.1) (hs : siteCell S s = g+j.1) :
    (rootCode S g).same i j = true ↔ S.D.slot r i.2 = S.D.slot s j.2 := by
  rw [root_same_iff]; constructor
  · rintro ⟨r',s',hr',hs',h⟩
    rwa [siteCell_injective S (hr'.trans hr.symm), siteCell_injective S (hs'.trans hs.symm)] at h
  · exact fun h => ⟨r,s,hr,hs,h⟩

end
end E101.Process
