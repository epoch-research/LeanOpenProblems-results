import Mathlib

/-! A compact shift alphabet for a drawing of used wires through separated
sites. Each half-open integer unit cell holds at most one site in the finite
mesh sources. Boundary offsets 1 are allowed in limits. The Boolean equality
bits store the *names*, so metric coincidences need not be used to take a
limit of finite incidence constraints. -/
namespace E101.Process

abbrev Cell := ℤ × ℤ
abbrev Role := Fin 4
abbrev Flag := Cell × Role
abbrev UnitSeg := Set.Icc (0:ℝ) 1
abbrev SpeedSeg := Set.Icc (-1:ℝ) 1
abbrev Tile := Bool × (UnitSeg × UnitSeg) × (Role → SpeedSeg)

/-- Arrays at integer lab cells, and equality of the wire names read at two flags. -/
abbrev Code := (Cell → Tile) × ((Flag × Flag) → Bool)

namespace Code
variable (x : Code)

def live (p : Cell) : Bool := (x.1 p).1
def loc (p : Cell) : ℝ × ℝ := (((x.1 p).2.1.1:ℝ), ((x.1 p).2.1.2:ℝ))
def pos (p : Cell) : ℝ × ℝ := ((p.1:ℝ) + (x.loc p).1, (p.2:ℝ) + (x.loc p).2)
def vel (i : Flag) : ℝ := (x.1 i.1).2.2 i.2
def off (i : Flag) : ℝ := (x.pos i.1).2 - x.vel i * (x.pos i.1).1
def same (i j : Flag) : Bool := x.2 (i,j)

def moveFlag (g : Cell) (i : Flag) : Flag := (g + i.1, i.2)

/-- Move the lab origin by `g`. A fixed tile/flag in the new lab is read
`g` further along in the old lab. -/
def shift (g : Cell) (x : Code) : Code :=
  (fun p => x.1 (g+p), fun ij => x.2 (moveFlag g ij.1, moveFlag g ij.2))

@[simp] theorem moveFlag_zero (i : Flag) : moveFlag 0 i = i := by simp [moveFlag]
@[simp] theorem moveFlag_add (g h : Cell) (i : Flag) : moveFlag (g+h) i = moveFlag h (moveFlag g i) := by
  simp [moveFlag, add_left_comm, add_comm]
@[simp] theorem shift_zero : shift 0 x = x := by ext <;> simp [shift]
@[simp] theorem shift_add (g h : Cell) : shift (g+h) x = shift g (shift h x) := by
  apply Prod.ext
  · funext p; exact congrArg x.1 (by abel : g+h+p=h+(g+p))
  · funext p; simp only [shift, moveFlag_add]

theorem continuous_shift (g : Cell) : Continuous (shift g) := by
  exact (continuous_pi (fun p => (continuous_apply (g+p)).comp continuous_fst)).prodMk
    (continuous_pi (fun ij => (continuous_apply (moveFlag g ij.1, moveFlag g ij.2)).comp continuous_snd))

@[simp] theorem shift_live (g p : Cell) : (shift g x).live p = x.live (g+p) := rfl
@[simp] theorem shift_vel (g : Cell) (i : Flag) : (shift g x).vel i = x.vel (moveFlag g i) := rfl
@[simp] theorem shift_same (g : Cell) (i j : Flag) :
    (shift g x).same i j = x.same (moveFlag g i) (moveFlag g j) := rfl

@[simp] theorem shift_pos (g p : Cell) : (shift g x).pos p =
    x.pos (g+p) - ((g.1:ℝ),(g.2:ℝ)) := by
  apply Prod.ext <;> simp [pos, loc, shift] <;> ring

@[simp] theorem shift_off (g : Cell) (i : Flag) : (shift g x).off i =
    x.off (moveFlag g i) + x.vel (moveFlag g i) * (g.1:ℝ) - (g.2:ℝ) := by
  dsimp only [off]; simp only [shift_pos, shift_vel, moveFlag, Prod.fst_sub, Prod.snd_sub]; ring

end Code
end E101.Process
