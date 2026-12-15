import Mathlib

/-!
Finite F₂ linear algebra for the fourteen-term genus-three quotient.
These masks come from `/workspace/erdos672_geometry_lab/verify_fourteen_descent.sage`.
The arithmetic-to-Selmer translation and all geometric conclusions are not
formalized here; the eighth basis vector is merely a formal local class.
-/
namespace Erdos672FourteenSelmerChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def fourteenRref (v : Fin 36 → Bool) : Prop :=
  v 0 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 1) (v 28)) (v 29)) (v 30)) (v 31) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 2) (v 14)) (v 29)) (v 30)) (v 31)) (v 33)) (v 34) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 3) (v 28)) (v 29)) (v 32)) (v 33) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 4) (v 14)) (v 28)) (v 31)) (v 32) = false ∧
  v 5 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 6) (v 14)) (v 31)) (v 33)) (v 34) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 7) (v 14)) (v 32)) (v 33) = false ∧
  v 8 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 9) (v 14)) (v 30)) (v 31)) (v 32)) (v 34) = false ∧
  Bool.xor (v 10) (v 34) = false ∧
  v 11 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 12) (v 14)) (v 31)) (v 33)) (v 34) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 13) (v 29)) (v 31)) (v 32)) (v 33) = false ∧
  v 15 = false ∧
  Bool.xor (v 16) (v 28) = false ∧
  v 17 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 18) (v 28)) (v 29)) (v 31)) (v 32)) (v 33)) (v 34) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 19) (v 29)) (v 31)) (v 33)) (v 34) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 20) (v 29)) (v 30)) (v 34) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 21) (v 28)) (v 30)) (v 31)) (v 32)) (v 33) = false ∧
  v 22 = false ∧
  v 23 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 24) (v 28)) (v 29)) (v 31)) (v 32)) (v 33)) (v 34) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 25) (v 29)) (v 31)) (v 33)) (v 34) = false ∧
  v 26 = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 27) (v 28)) (v 29)) (v 32) = false ∧
  v 35 = false

def fourteenParameter (a b c d e f g h : Bool) : Fin 36 → Bool :=
  ![false, Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (c)) (d)) (e)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (b) (c)) (f)) (g), Bool.xor (Bool.xor (Bool.xor (a) (b)) (e)) (f), false, Bool.xor (Bool.xor (Bool.xor (a) (e)) (g)) (h), Bool.xor (Bool.xor (a) (f)) (g), false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (d)) (e)) (f)) (h), h, false, Bool.xor (Bool.xor (Bool.xor (a) (e)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (c) (e)) (f)) (g), a, false, b, false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (e)) (f)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (c) (e)) (g)) (h), Bool.xor (Bool.xor (c) (d)) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (d)) (e)) (f)) (g), false, false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (e)) (f)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (c) (e)) (g)) (h), false, Bool.xor (Bool.xor (b) (c)) (f), b, c, d, e, f, g, h, false]

def fourteenB0 : Fin 36 → Bool := ![false, false, false, false, true, false, true, true, false, false, false, false, true, true, true, false, false, false, true, false, true, false, false, false, true, false, false, true, false, false, true, true, true, true, false, false]
def fourteenB1 : Fin 36 → Bool := ![false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, false]
def fourteenB2 : Fin 36 → Bool := ![false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, true, true, false, false, false, true, true, false, false, true, false, true, true, true, false, false, false]
def fourteenB3 : Fin 36 → Bool := ![false, false, true, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false]
def fourteenB4 : Fin 36 → Bool := ![false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, true, true, true, true, false, true, false, false]
def fourteenB5 : Fin 36 → Bool := ![false, true, true, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, true, false, true, false, true, false]
def fourteenB6 : Fin 36 → Bool := ![false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, true, false, true, false, true, false]
def fourteenB7 : Fin 36 → Bool := ![false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, true, true, false, false]

def fourteenBasisSpan (a b c d e f g h : Bool) (i : Fin 36) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor ((a && fourteenB0 i)) ((b && fourteenB1 i))) ((c && fourteenB2 i))) ((d && fourteenB3 i))) ((e && fourteenB4 i))) ((f && fourteenB5 i))) ((g && fourteenB6 i))) ((h && fourteenB7 i))

private theorem xor2_zero (a b : Bool) :
    Bool.xor (a) (b) = false → a = b := by
  cases a <;> cases b <;> decide

private theorem xor3_zero (a b c : Bool) :
    Bool.xor (Bool.xor (a) (b)) (c) = false → a = Bool.xor (b) (c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor4_zero (a b c d : Bool) :
    Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d) = false → a = Bool.xor (Bool.xor (b) (c)) (d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor5_zero (a b c d e : Bool) :
    Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (e) = false → a = Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem xor6_zero (a b c d e f : Bool) :
    Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (e)) (f) = false → a = Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem xor7_zero (a b c d e f g : Bool) :
    Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (e)) (f)) (g) = false → a = Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f)) (g) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem rref_parameterization (v : Fin 36 → Bool) (h : fourteenRref v) :
    v = fourteenParameter (v 14) (v 28) (v 29) (v 30) (v 31) (v 32) (v 33) (v 34) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h35⟩
  have e1 := xor5_zero (v 1) (v 28) (v 29) (v 30) (v 31) h1
  have e2 := xor7_zero (v 2) (v 14) (v 29) (v 30) (v 31) (v 33) (v 34) h2
  have e3 := xor5_zero (v 3) (v 28) (v 29) (v 32) (v 33) h3
  have e4 := xor5_zero (v 4) (v 14) (v 28) (v 31) (v 32) h4
  have e6 := xor5_zero (v 6) (v 14) (v 31) (v 33) (v 34) h6
  have e7 := xor4_zero (v 7) (v 14) (v 32) (v 33) h7
  have e9 := xor6_zero (v 9) (v 14) (v 30) (v 31) (v 32) (v 34) h9
  have e10 := xor2_zero (v 10) (v 34) h10
  have e12 := xor5_zero (v 12) (v 14) (v 31) (v 33) (v 34) h12
  have e13 := xor5_zero (v 13) (v 29) (v 31) (v 32) (v 33) h13
  have e16 := xor2_zero (v 16) (v 28) h16
  have e18 := xor7_zero (v 18) (v 28) (v 29) (v 31) (v 32) (v 33) (v 34) h18
  have e19 := xor5_zero (v 19) (v 29) (v 31) (v 33) (v 34) h19
  have e20 := xor4_zero (v 20) (v 29) (v 30) (v 34) h20
  have e21 := xor6_zero (v 21) (v 28) (v 30) (v 31) (v 32) (v 33) h21
  have e24 := xor7_zero (v 24) (v 28) (v 29) (v 31) (v 32) (v 33) (v 34) h24
  have e25 := xor5_zero (v 25) (v 29) (v 31) (v 33) (v 34) h25
  have e27 := xor4_zero (v 27) (v 28) (v 29) (v 32) h27
  funext i
  fin_cases i <;> simp [fourteenParameter, h0,e1,e2,e3,e4,h5,e6,e7,h8,e9,e10,h11,e12,e13,h15,e16,h17,e18,e19,e20,e21,h22,h23,e24,e25,h26,e27,h35]

theorem parameter_is_basis_span (a b c d e f g h : Bool) :
    fourteenParameter a b c d e f g h = fourteenBasisSpan (Bool.xor (Bool.xor (Bool.xor (a) (b)) (e)) (f)) (Bool.xor (Bool.xor (Bool.xor (b) (f)) (g)) (h)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (d)) (f)) (g)) (h)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (d)) (e)) (f)) (h)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (d)) (f)) (g)) (h)) (Bool.xor (Bool.xor (Bool.xor (a) (c)) (d)) (h)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (f)) (g)) (h)) (Bool.xor (Bool.xor (d) (e)) (h)) := by
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

theorem rref_in_basis_span (v : Fin 36 → Bool) (h : fourteenRref v) :
    ∃ a b c d e f g h : Bool, v = fourteenBasisSpan a b c d e f g h := by
  rw [rref_parameterization v h]
  exact ⟨Bool.xor (Bool.xor (Bool.xor (v 14) (v 28)) (v 31)) (v 32), Bool.xor (Bool.xor (Bool.xor (v 28) (v 32)) (v 33)) (v 34), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 14) (v 30)) (v 32)) (v 33)) (v 34), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 14) (v 30)) (v 31)) (v 32)) (v 34), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 14) (v 28)) (v 30)) (v 32)) (v 33)) (v 34), Bool.xor (Bool.xor (Bool.xor (v 14) (v 29)) (v 30)) (v 34), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 14) (v 28)) (v 29)) (v 30)) (v 32)) (v 33)) (v 34), Bool.xor (Bool.xor (v 30) (v 31)) (v 34), parameter_is_basis_span _ _ _ _ _ _ _ _⟩

theorem basis_span_in_rref (a b c d e f g h : Bool) : fourteenRref (fourteenBasisSpan a b c d e f g h) := by
  unfold fourteenRref
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

#print axioms rref_parameterization
#print axioms parameter_is_basis_span
#print axioms rref_in_basis_span
#print axioms basis_span_in_rref
end Erdos672FourteenSelmerChecks
