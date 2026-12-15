import Mathlib

/-!
Finite F₂ linear algebra for the eight-term genus-two 2-descent.
The 16 RREF equations and four 2-torsion vectors are the exact data output
by `/workspace/erdos672_geometry_lab/verify_eight_descent.sage`.  This file
kernel-checks only their linear algebra.  The translation from arithmetic to
these equations and the Jacobian rank theorem are not Lean-formalized here.
-/
namespace Erdos672EightSelmerChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def eightRref (v : Fin 20 → Bool) : Prop :=
  v 0 = false ∧
  v 1 = false ∧
  v 2 = false ∧
  v 3 = false ∧
  v 4 = false ∧
  Bool.xor (v 5) (v 10) = false ∧
  Bool.xor (Bool.xor (v 6) (v 10)) (v 15) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 7) (v 10)) (v 13)) (v 15) = false ∧
  v 8 = false ∧
  v 9 = false ∧
  Bool.xor (v 11) (v 17) = false ∧
  v 12 = false ∧
  v 14 = false ∧
  Bool.xor (v 16) (v 17) = false ∧
  v 18 = false ∧
  v 19 = false

def eightParameter (a b c d : Bool) : Fin 20 → Bool :=
  ![false, false, false, false, false, a, Bool.xor a c, Bool.xor (Bool.xor a b) c, false, false, a, d, false, b, false, c, d, d, false, false]

def eightT0 : Fin 20 → Bool := ![false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false]
def eightT1 : Fin 20 → Bool := ![false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, true, true, false, false]
def eightT2 : Fin 20 → Bool := ![false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false]
def eightT3 : Fin 20 → Bool := ![false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false]

def eightTorsionSpan (a b c d : Bool) (i : Fin 20) : Bool :=
  Bool.xor (Bool.xor (a && eightT0 i) (b && eightT1 i))
           (Bool.xor (c && eightT2 i) (d && eightT3 i))

private theorem xor2_zero (a b : Bool) : Bool.xor a b = false → a = b := by
  cases a <;> cases b <;> decide

private theorem xor3_zero (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = false → a = Bool.xor b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor4_zero (a b c d : Bool) :
    Bool.xor (Bool.xor (Bool.xor a b) c) d = false →
      a = Bool.xor (Bool.xor b c) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The 16 equations determine every coordinate from four free bits. -/
theorem rref_parameterization (v : Fin 20 → Bool) (h : eightRref v) :
    v = eightParameter (v 10) (v 13) (v 15) (v 17) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h14, h16, h18, h19⟩
  have e5 := xor2_zero (v 5) (v 10) h5
  have e6 := xor3_zero (v 6) (v 10) (v 15) h6
  have e7 := xor4_zero (v 7) (v 10) (v 13) (v 15) h7
  have e11 := xor2_zero (v 11) (v 17) h11
  have e16 := xor2_zero (v 16) (v 17) h16
  funext i
  fin_cases i <;> simp [eightParameter, h0,h1,h2,h3,h4,h8,h9,h12,h14,h18,h19,
    e5,e6,e7,e11,e16]

/-- Each parameter vector is a combination of the four displayed torsion vectors. -/
theorem parameter_is_torsion (a b c d : Bool) :
    eightParameter a b c d = eightTorsionSpan (Bool.xor a d) d b
      (Bool.xor (Bool.xor a b) c) := by
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Every solution of the displayed finite system lies in the torsion span. -/
theorem rref_in_torsion_span (v : Fin 20 → Bool) (h : eightRref v) :
    ∃ a b c d : Bool, v = eightTorsionSpan a b c d := by
  rw [rref_parameterization v h]
  exact ⟨Bool.xor (v 10) (v 17), v 17, v 13,
    Bool.xor (Bool.xor (v 10) (v 13)) (v 15), parameter_is_torsion _ _ _ _⟩

/-- Conversely, every one of the 16 torsion combinations satisfies the rows. -/
theorem torsion_in_rref (a b c d : Bool) : eightRref (eightTorsionSpan a b c d) := by
  unfold eightRref
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms rref_parameterization
#print axioms parameter_is_torsion
#print axioms rref_in_torsion_span
#print axioms torsion_in_rref
end Erdos672EightSelmerChecks
