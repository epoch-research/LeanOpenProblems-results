import Submission.Chart

/-! # Interface for the buffered, labelled near-flat local templates -/

namespace Erdos66.Roll

open Finset

/-- Unbuffered payloads are ordered `(x,y)` in the additive group `(Fin p)²`.
`tag` assigns one tag per admitted point; distinct points may share a tag. `raw` forgets the ABBA colour but keeps the parabola/singleton index. -/
structure Tile where
  p : ℕ
  s : ℕ
  H : ℕ
  K : ℕ
  hp : 2 ≤ p
  hs : 2 ≤ s
  tag : Fin p × Fin p → Option ℕ
  raw : ℕ → ℕ
  tag_lt : ∀ x v, tag x = some v → v < H
  raw_lt : ∀ v < H, raw v < K

namespace Tile
variable (t : Tile)

theorem ppos : 0 < t.p := by have := t.hp; omega
theorem spos : 0 < t.s := by have := t.hs; omega

def points : Finset (Fin t.p × Fin t.p) := univ.filter (fun x => (t.tag x).isSome)
def refineSet (l : ℕ) : Finset (Fin t.p × Fin t.p) := univ.filter (fun x => t.tag x = some l)
def rawAt (x : Fin t.p × Fin t.p) : ℕ := t.raw ((t.tag x).getD 0)
def rawSet (u : ℕ) : Finset (Fin t.p × Fin t.p) := t.points.filter (fun x => t.rawAt x = u)

/-- Cyclic *componentwise* representation count (no carries here). -/
def pairs (A B : Finset (Fin t.p × Fin t.p)) (n : Fin t.p × Fin t.p) : ℕ :=
  (A.filter fun x => n - x ∈ B).card

def equalRawMass (n : Fin t.p × Fin t.p) : ℕ :=
  (t.points.filter fun x => n - x ∈ t.points ∧ t.rawAt x = t.rawAt (n - x)).card

noncomputable def density : ℝ := (t.points.card : ℝ) / (t.p : ℝ)^2
noncomputable def mean : ℝ := (t.points.card : ℝ)^2 / (t.p : ℝ)^2

/-- Local input to the rolling estimates. Density and all errors are for the unbuffered payload. -/
structure Good (err : ℝ) : Prop where
  card_ge : t.p ≤ t.points.card
  flat : ∀ n, |(t.pairs t.points t.points n : ℝ) - t.mean| ≤ err * t.mean
  heavy : ∀ n, (t.equalRawMass n : ℝ) ≤ err * t.mean
  rawRoots : ∀ n u v, t.pairs (t.rawSet u) (t.rawSet v) n ≤ 2
  lightRoots : ∀ n a b, t.raw a ≠ t.raw b → t.pairs (t.refineSet a) (t.refineSet b) n ≤ 1
  sectionY : ∀ (u : ℕ) (y : Fin t.p), ((t.rawSet u).filter fun x => x.2 = y).card ≤ 2

def radix : ℕ := (t.p*t.s)^2

def payload (d : ℕ) : Fin t.p × Fin t.p :=
  (⟨d % t.p, Nat.mod_lt _ t.ppos⟩, ⟨d / (t.p * t.s) % t.p, Nat.mod_lt _ t.ppos⟩)

def guardX (d : ℕ) : ℕ := d / t.p % t.s
def guardY (d : ℕ) : ℕ := d / (t.p * t.s * t.p) % t.s
def packLabel (l x y : ℕ) := (l * t.s + x) * t.s + y
def wholeTag (d : ℕ) : Option ℕ :=
  (t.tag (t.payload d)).map fun l => t.packLabel l (t.guardX d) (t.guardY d)

def toSlot : Slot where
  r := t.radix
  hr := by
    have h : 2*2 ≤ t.p*t.s := Nat.mul_le_mul t.hp t.hs
    have h' := Nat.mul_le_mul h h
    simp only [radix, pow_two]
    omega
  lab := t.wholeTag

@[simp] theorem wholeTag_isSome (d : ℕ) : (t.wholeTag d).isSome = (t.tag (t.payload d)).isSome := by
  simp [wholeTag]

@[simp] theorem payload_mem_points (d : ℕ) : t.payload d ∈ t.points ↔ (t.wholeTag d).isSome := by
  simp [points]

end Tile

/-- Arbitrarily accurate templates at each fixed scale/accuracy, in all large logarithmic windows.
`Kcap` need not be uniform in the requested error, tag entropy or guard length. -/
def LocalSupply : Prop := ∀ (err entropy : ℝ), 0 < err → 0 < entropy →
  ∀ s : ℕ, 2 ≤ s → ∃ Kcap : ℕ, ∃ W : ℝ, ∀ w : ℝ, W ≤ w →
    ∃ t : Tile, t.s = s ∧ t.K ≤ Kcap ∧ w ≤ Real.log t.p ∧ Real.log t.p ≤ 10*w ∧
      Real.log (t.H+1 : ℕ) ≤ entropy*w ∧ t.Good err

end Erdos66.Roll
