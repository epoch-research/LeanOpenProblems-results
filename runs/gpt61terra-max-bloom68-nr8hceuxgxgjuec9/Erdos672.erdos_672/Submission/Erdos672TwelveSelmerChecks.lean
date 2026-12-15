import Mathlib

/-!
Finite F₂ linear algebra for the twelve-factor genus-two 2-descent.
The rows and basis vectors come from the exact computation in
`/workspace/erdos672_geometry_lab/verify_twelve_descent.sage`.
Only the displayed finite system is formalized here, not the arithmetic-to-
Selmer translation, the local index theorem, or the point classification.
-/
namespace Erdos672TwelveSelmerChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def twelveRref (v : Fin 20 → Bool) : Prop :=
  v 0 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 1) (v 13)) (v 14)) (v 15)) (v 16)) (v 18) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 2) (v 15)) (v 16)) (v 18) = false ∧
  Bool.xor (Bool.xor (v 3) (v 16)) (v 19) = false ∧
  Bool.xor (v 4) (v 19) = false ∧
  Bool.xor (Bool.xor (v 5) (v 15)) (v 16) = false ∧
  Bool.xor (Bool.xor (v 6) (v 13)) (v 15) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 7) (v 13)) (v 15)) (v 16)) (v 18)) (v 19) = false ∧
  Bool.xor (Bool.xor (v 8) (v 13)) (v 18) = false ∧
  v 9 = false ∧
  Bool.xor (Bool.xor (v 10) (v 15)) (v 16) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 11) (v 14)) (v 15)) (v 19) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 12) (v 15)) (v 16)) (v 18) = false ∧
  v 17 = false

def twelveParameter (a b c d e f : Bool) : Fin 20 → Bool :=
  ![false, Bool.xor (Bool.xor (Bool.xor (Bool.xor a b) c) d) e,
    Bool.xor (Bool.xor c d) e, Bool.xor d f, f, Bool.xor c d,
    Bool.xor a c, Bool.xor (Bool.xor (Bool.xor (Bool.xor a c) d) e) f,
    Bool.xor a e, false, Bool.xor c d, Bool.xor (Bool.xor b c) f,
    Bool.xor (Bool.xor c d) e, a, b, c, d, false, e, f]

def twelveB0 : Fin 20 → Bool := ![false, false, true, true, true, true, true, false, false, false, true, true, true, false, true, true, false, false, false, true]
def twelveB1 : Fin 20 → Bool := ![false, true, false, false, false, true, false, true, false, false, true, true, false, true, false, true, false, false, true, false]
def twelveB2 : Fin 20 → Bool := ![false, true, true, false, true, false, true, false, true, false, false, false, true, false, false, true, true, false, true, true]
def twelveB3 : Fin 20 → Bool := ![false, false, false, false, true, false, false, false, true, false, false, true, false, true, true, true, true, false, false, true]
def twelveB4 : Fin 20 → Bool := ![false, false, true, false, false, true, false, false, true, false, true, true, true, true, false, true, false, false, false, false]
def twelveB5 : Fin 20 → Bool := ![false, true, false, false, true, false, true, true, false, false, false, true, false, false, true, true, true, false, false, true]

def twelveBasisSpan (a b c d e f : Bool) (i : Fin 20) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (a && twelveB0 i) (b && twelveB1 i))
                     (Bool.xor (c && twelveB2 i) (d && twelveB3 i)))
           (Bool.xor (e && twelveB4 i) (f && twelveB5 i))

private theorem xor2_zero (a b : Bool) : Bool.xor a b = false → a = b := by
  cases a <;> cases b <;> decide
private theorem xor3_zero (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = false → a = Bool.xor b c := by
  cases a <;> cases b <;> cases c <;> decide
private theorem xor4_zero (a b c d : Bool) :
    Bool.xor (Bool.xor (Bool.xor a b) c) d = false →
      a = Bool.xor (Bool.xor b c) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
private theorem xor6_zero (a b c d e f : Bool) :
    Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor a b) c) d) e) f = false →
      a = Bool.xor (Bool.xor (Bool.xor (Bool.xor b c) d) e) f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem rref_parameterization (v : Fin 20 → Bool) (h : twelveRref v) :
    v = twelveParameter (v 13) (v 14) (v 15) (v 16) (v 18) (v 19) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h17⟩
  have e1 := xor6_zero (v 1) (v 13) (v 14) (v 15) (v 16) (v 18) h1
  have e2 := xor4_zero (v 2) (v 15) (v 16) (v 18) h2
  have e3 := xor3_zero (v 3) (v 16) (v 19) h3
  have e4 := xor2_zero (v 4) (v 19) h4
  have e5 := xor3_zero (v 5) (v 15) (v 16) h5
  have e6 := xor3_zero (v 6) (v 13) (v 15) h6
  have e7 := xor6_zero (v 7) (v 13) (v 15) (v 16) (v 18) (v 19) h7
  have e8 := xor3_zero (v 8) (v 13) (v 18) h8
  have e10 := xor3_zero (v 10) (v 15) (v 16) h10
  have e11 := xor4_zero (v 11) (v 14) (v 15) (v 19) h11
  have e12 := xor4_zero (v 12) (v 15) (v 16) (v 18) h12
  funext i
  fin_cases i <;> simp [twelveParameter, h0,h9,h17,e1,e2,e3,e4,e5,e6,e7,e8,e10,e11,e12]

theorem parameter_is_basis_span (a b c d e f : Bool) :
    twelveParameter a b c d e f = twelveBasisSpan (Bool.xor d f)
      (Bool.xor (Bool.xor b e) f) (Bool.xor b f)
      (Bool.xor (Bool.xor a c) f) (Bool.xor (Bool.xor b c) e)
      (Bool.xor (Bool.xor (Bool.xor a b) c) d) := by
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem rref_in_basis_span (v : Fin 20 → Bool) (h : twelveRref v) :
    ∃ a b c d e f : Bool, v = twelveBasisSpan a b c d e f := by
  rw [rref_parameterization v h]
  exact ⟨Bool.xor (v 16) (v 19), Bool.xor (Bool.xor (v 14) (v 18)) (v 19),
    Bool.xor (v 14) (v 19), Bool.xor (Bool.xor (v 13) (v 15)) (v 19),
    Bool.xor (Bool.xor (v 14) (v 15)) (v 18),
    Bool.xor (Bool.xor (Bool.xor (v 13) (v 14)) (v 15)) (v 16),
    parameter_is_basis_span _ _ _ _ _ _⟩

theorem basis_span_in_rref (a b c d e f : Bool) : twelveRref (twelveBasisSpan a b c d e f) := by
  unfold twelveRref
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

#print axioms rref_parameterization
#print axioms parameter_is_basis_span
#print axioms rref_in_basis_span
#print axioms basis_span_in_rref
end Erdos672TwelveSelmerChecks
