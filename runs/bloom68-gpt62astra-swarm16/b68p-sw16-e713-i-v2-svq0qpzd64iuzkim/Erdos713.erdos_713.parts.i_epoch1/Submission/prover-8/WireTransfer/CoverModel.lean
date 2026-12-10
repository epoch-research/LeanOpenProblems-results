import Submission.WireTransfer.GeoBase

/-! # Lookups and exceptional events for free four-track inputs

`common` is totalized merely to name coordinates in counting arguments; the
construction uses its incidence properties only after checking for missing pairs.
All label comparisons take place in the one original type `P`.
-/

namespace Erdos713.WGeo

variable {P : Type*}

/-- Number of ordered *distinct* points without a common line. Apply to `dual R`
for the number of ordered distinct lines without a common point. -/
noncomputable def missingCount (R : P → P → Prop) : ℕ :=
  Nat.card {p : P × P // p.1 ≠ p.2 ∧ ¬ ∃ t, R p.1 t ∧ R p.2 t}

namespace Cover

variable {R : P → P → Prop}

def Has (R : P → P → Prop) (a b : P) := ∃ l, R a l ∧ R b l

def Missing (R : P → P → Prop) (a b : P) := a ≠ b ∧ ¬ Has R a b

noncomputable def common (R : P → P → Prop) (a b : P) : P := by
  classical exact if h : Has R a b then h.choose else a

theorem common_spec {a b : P} (h : Has R a b) :
    R a (common R a b) ∧ R b (common R a b) := by
  classical rw [common, dif_pos h]; exact h.choose_spec

theorem common_eq (sf : SquareFree R) {a b l : P} (ab : a ≠ b) (al : R a l) (bl : R b l) :
    common R a b = l := by
  have s := common_spec (show Has R a b from ⟨l, al, bl⟩)
  exact (sf s.1 al s.2 bl).resolve_left ab

variable (x : Input R)

def pole : Bool → P | false => x.U | true => x.V

noncomputable def axis := common R x.U x.V

noncomputable def ray (b : Bool) (i : Fin 3) := common R (pole x b) (x.pt i)

noncomputable def pencil (b : Bool) (j : Track) := j.elim (axis x) (ray x b)

noncomputable def mid (b : Bool) (j : Pos) := j.elim (pole x b) (pencil x b)

noncomputable def zeroMark := common (dual R) x.g (axis x)

noncomputable def mark (j : Track) := j.elim (zeroMark x) x.pt

noncomputable def row (j : Pos) := j.elim x.g (mark x)

noncomputable def tip (j : Track) := common (dual R) x.r (pencil x false j)

noncomputable def first (j : Pos) := j.elim x.r (tip x)

/-- The portion of the g-row known before looking up its intersection with the axis. -/
def base (j : Track) := j.elim x.g x.pt

/-- Targets whose incidence with the axis would collapse/contaminate the special 0-slot. -/
noncomputable def target (b t : Bool) (i : Fin 3) := if t then ray x b i else x.pt i

/-- Candidate labels for collisions with the final free choice `r` and its row. -/
noncomputable def old : Option Bool → Pos → P
  | none => row x
  | some b => mid x b

def Dup := ∃ i j, i ≠ j ∧ x.pt i = x.pt j

def PoleHit (b : Bool) (j : Track) := pole x b = base x j ∨ R (pole x b) (base x j)

/-- When the pole and target are distinct, the axis is forced by them. -/
def AxisHit (b t : Bool) (i : Fin 3) :=
  pole x b ≠ target x b t i ∧ R (pole x b) (axis x) ∧ R (target x b t i) (axis x) ∧
    R (pole x (!b)) (axis x)

def LastHit (s : Option Bool) (j : Pos) := x.r = old x s j ∨ R (old x s j) x.r

def Dirty := Dup x ∨ x.U = x.V ∨ (∃ b j, PoleHit x b j) ∨ (∃ b t i, AxisHit x b t i) ∨
  (∃ s j, LastHit x s j)

def MissUV := Missing R x.U x.V

def MissRay (b : Bool) (i : Fin 3) := Missing R (pole x b) (x.pt i)

def MissZero := Has R x.U x.V ∧ Missing (dual R) x.g (axis x)

def MissTip0 := Has R x.U x.V ∧ Missing (dual R) x.r (axis x)

def MissTip (i : Fin 3) := Has R (pole x false) (x.pt i) ∧ Missing (dual R) x.r (ray x false i)

def Undefined := MissUV x ∨ (∃ b i, MissRay x b i) ∨ MissZero x ∨ MissTip0 x ∨ (∃ i, MissTip x i)

end Cover
end Erdos713.WGeo
