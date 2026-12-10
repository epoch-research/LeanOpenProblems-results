import Submission.Base

/-! Interfaces for a fixed prime-field factor, with all digit coordinates in ℕ. -/
namespace Erdos66.Roll
open Finset
variable (M : Model)

def Model.decCoord (c i x : ℕ) : ℕ :=
  (x^2 * (ZMod.val ((M.slope c i : ZMod (M.p c))⁻¹))) % M.p c

def complement (p z x : ℕ) := (z + p - x) % p

def Model.root (c i j X Y x : ℕ) : Prop :=
  x < M.p c ∧ (M.decCoord c i x + M.decCoord c j (complement (M.p c) X x)) % M.p c = Y

def Model.collision (c i j X Y : ℕ) : Prop := ∃ x x', M.root c i j X Y x ∧
  M.root c i j X Y x' ∧ x ≠ x' ∧ M.hue c i x = M.hue c i x'

def Model.bad (n t s a b : ℕ) : Prop := ∃ c ∈ M.wall t ∩ M.wall s, ∃ d e : Fin 2,
  M.collision c (M.label t a) (M.label s b) (complement (M.p c) (M.x c n) d)
    (complement (M.p c) (M.y c n) e)

def Model.diag (t s a b : ℕ) : Prop := t = s ∧ M.loop t a b

end Erdos66.Roll
