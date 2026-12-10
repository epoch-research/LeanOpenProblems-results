import Mathlib

/-! # A finite binary decision network with one feedback vertex

An open computation moves forward in the index order until a hit or miss.
In the group presentation hits return to the root, and misses go to a sink.
The level records signed left/right displacement, with level 1 on hits. -/

namespace Erdos1.Rotor

inductive Out (m : ℕ) where
  | hit | miss | next (j : Fin m)
  deriving DecidableEq

namespace Out
variable {m : ℕ}

def val {α : Type*} (hit miss : α) (p : Fin m → α) : Out m → α
  | .hit => hit
  | .miss => miss
  | .next j => p j

def Forward (i : Fin m) : Out m → Prop
  | .next j => i < j
  | _ => True

def Step (p : Fin m → ℤ) (target : ℤ) : Out m → Prop
  | .hit => (1 : ℤ) = target
  | .miss => True
  | .next j => p j = target

end Out

structure Net (m : ℕ) where
  root : Fin m
  left : Fin m → Out m
  right : Fin m → Out m
  left_forward : ∀ i, (left i).Forward i
  right_forward : ∀ i, (right i).Forward i
  level : Fin m → ℤ
  root_zero : level root = 0
  left_step : ∀ i, (left i).Step level (level i + 1)
  right_step : ∀ i, (right i).Step level (level i - 1)
  prob : Fin m → ℚ
  harmonic : ∀ i, 2 * prob i = (left i).val 1 0 prob + (right i).val 1 0 prob

namespace Net
variable {m : ℕ}

def unitVec (i : Fin m) : Fin m → ℤ := Pi.single i 1

def dest (D : Net m) (o : Out m) : Fin m → ℤ := o.val (unitVec D.root) 0 unitVec

def leftCol (D : Net m) (i : Fin m) : Fin m → ℤ := unitVec i - D.dest (D.left i)

def rightCol (D : Net m) (i : Fin m) : Fin m → ℤ := unitVec i - D.dest (D.right i)

def pres (D : Net m) : Matrix (Fin m) (Fin m) ℤ := fun j i => (D.leftCol i + D.rightCol i) j

abbrev Group (D : Net m) := (Fin m → ℤ) ⧸ LinearMap.range D.pres.mulVecLin

def label (D : Net m) (i : Fin m) : D.Group := Submodule.Quotient.mk (D.leftCol i)

end Net
end Erdos1.Rotor
