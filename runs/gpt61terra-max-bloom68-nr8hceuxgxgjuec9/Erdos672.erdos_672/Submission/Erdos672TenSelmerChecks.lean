import Mathlib

/-!
Finite F₂ linear algebra for the ten-factor genus-two 2-descent.
The rows and basis vectors are exact data from
`/workspace/erdos672_geometry_lab/verify_ten_descent.sage`.
This file checks only their linear algebra.  It does not formalize the
arithmetic-to-matrix map, Kummer descent, or the rational-point classification.
-/
namespace Erdos672TenSelmerChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def tenRref (v : Fin 20 → Bool) : Prop :=
  v 0 = false ∧
  Bool.xor (Bool.xor (v 1) (v 12)) (v 15) = false ∧
  Bool.xor (Bool.xor (v 2) (v 12)) (v 17) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 3) (v 16)) (v 17)) (v 18) = false ∧
  v 4 = false ∧
  Bool.xor (Bool.xor (v 5) (v 12)) (v 18) = false ∧
  Bool.xor (Bool.xor (v 6) (v 16)) (v 17) = false ∧
  v 7 = false ∧
  Bool.xor (v 8) (v 18) = false ∧
  v 9 = false ∧
  Bool.xor (Bool.xor (v 10) (v 12)) (v 18) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 11) (v 12)) (v 15)) (v 16)) (v 17) = false ∧
  v 13 = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 14) (v 15)) (v 16)) (v 17) = false ∧
  v 19 = false

def tenParameter (a b c d e : Bool) : Fin 20 → Bool :=
  ![false, Bool.xor a b, Bool.xor a d, Bool.xor (Bool.xor c d) e,
    false, Bool.xor a e, Bool.xor c d, false, e, false, Bool.xor a e,
    Bool.xor (Bool.xor (Bool.xor a b) c) d, a, false,
    Bool.xor (Bool.xor b c) d, b, c, d, e, false]

def tenB0 : Fin 20 → Bool := ![false, false, false, true, false, true, true, false, false, false, true, true, true, false, false, true, false, true, false, false]
def tenB1 : Fin 20 → Bool := ![false, true, false, false, false, true, true, false, true, false, true, false, false, false, false, true, true, false, true, false]
def tenB2 : Fin 20 → Bool := ![false, true, true, false, false, false, false, false, false, false, false, true, false, false, true, true, true, true, false, false]
def tenB3 : Fin 20 → Bool := ![false, false, true, false, false, false, true, false, true, false, false, true, true, false, false, true, true, false, true, false]
def tenB4 : Fin 20 → Bool := ![false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false]

def tenBasisSpan (a b c d e : Bool) (i : Fin 20) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (a && tenB0 i) (b && tenB1 i))
                     (Bool.xor (c && tenB2 i) (d && tenB3 i))) (e && tenB4 i)

private theorem xor2_zero (a b : Bool) : Bool.xor a b = false → a = b := by
  cases a <;> cases b <;> decide
private theorem xor3_zero (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = false → a = Bool.xor b c := by
  cases a <;> cases b <;> cases c <;> decide
private theorem xor4_zero (a b c d : Bool) :
    Bool.xor (Bool.xor (Bool.xor a b) c) d = false →
      a = Bool.xor (Bool.xor b c) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
private theorem xor5_zero (a b c d e : Bool) :
    Bool.xor (Bool.xor (Bool.xor (Bool.xor a b) c) d) e = false →
      a = Bool.xor (Bool.xor (Bool.xor b c) d) e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- The 15 equations leave exactly five free Boolean coordinates. -/
theorem rref_parameterization (v : Fin 20 → Bool) (h : tenRref v) :
    v = tenParameter (v 12) (v 15) (v 16) (v 17) (v 18) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h14, h19⟩
  have e1 := xor3_zero (v 1) (v 12) (v 15) h1
  have e2 := xor3_zero (v 2) (v 12) (v 17) h2
  have e3 := xor4_zero (v 3) (v 16) (v 17) (v 18) h3
  have e5 := xor3_zero (v 5) (v 12) (v 18) h5
  have e6 := xor3_zero (v 6) (v 16) (v 17) h6
  have e8 := xor2_zero (v 8) (v 18) h8
  have e10 := xor3_zero (v 10) (v 12) (v 18) h10
  have e11 := xor5_zero (v 11) (v 12) (v 15) (v 16) (v 17) h11
  have e14 := xor4_zero (v 14) (v 15) (v 16) (v 17) h14
  funext i
  fin_cases i <;> simp [tenParameter, h0,h4,h7,h9,h13,h19,e1,e2,e3,e5,e6,e8,e10,e11,e14]

/-- Every parameter vector is a combination of the five displayed basis vectors. -/
theorem parameter_is_basis_span (a b c d e : Bool) :
    tenParameter a b c d e = tenBasisSpan (Bool.xor b c)
      (Bool.xor (Bool.xor (Bool.xor a b) c) e)
      (Bool.xor (Bool.xor b c) d)
      (Bool.xor (Bool.xor a b) c) (Bool.xor (Bool.xor b d) e) := by
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem rref_in_basis_span (v : Fin 20 → Bool) (h : tenRref v) :
    ∃ a b c d e : Bool, v = tenBasisSpan a b c d e := by
  rw [rref_parameterization v h]
  exact ⟨Bool.xor (v 15) (v 16),
    Bool.xor (Bool.xor (Bool.xor (v 12) (v 15)) (v 16)) (v 18),
    Bool.xor (Bool.xor (v 15) (v 16)) (v 17),
    Bool.xor (Bool.xor (v 12) (v 15)) (v 16),
    Bool.xor (Bool.xor (v 15) (v 17)) (v 18), parameter_is_basis_span _ _ _ _ _⟩

theorem basis_span_in_rref (a b c d e : Bool) : tenRref (tenBasisSpan a b c d e) := by
  unfold tenRref
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

#print axioms rref_parameterization
#print axioms parameter_is_basis_span
#print axioms rref_in_basis_span
#print axioms basis_span_in_rref
end Erdos672TenSelmerChecks
