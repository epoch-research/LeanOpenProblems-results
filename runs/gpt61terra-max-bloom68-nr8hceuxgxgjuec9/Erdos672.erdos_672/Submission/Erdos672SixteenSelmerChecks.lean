import Mathlib

/-!
Finite F₂ linear algebra for the sixteen-term genus-three quotient.
These masks come from `/workspace/erdos672_geometry_lab/verify_sixteen_descent.sage`.
The arithmetic-to-Selmer translation and all geometric conclusions are not
formalized here; the eighth basis vector is merely a formal local class.
-/
namespace Erdos672SixteenSelmerChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def sixteenRref (v : Fin 42 → Bool) : Prop :=
  v 0 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 1) (v 30)) (v 33)) (v 35)) (v 36)) (v 37)) (v 38)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 2) (v 30)) (v 35)) (v 36)) (v 37) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 3) (v 30)) (v 33)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 4) (v 30)) (v 36)) (v 37)) (v 38) = false ∧
  v 5 = false ∧
  v 6 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 7) (v 30)) (v 33)) (v 35)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 8) (v 30)) (v 33)) (v 35)) (v 36)) (v 37)) (v 38)) (v 40) = false ∧
  v 9 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 10) (v 30)) (v 36)) (v 37)) (v 38)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 11) (v 35)) (v 37)) (v 39)) (v 40) = false ∧
  Bool.xor (v 12) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 13) (v 38)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 14) (v 30)) (v 33)) (v 35)) (v 39)) (v 40) = false ∧
  v 15 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 16) (v 30)) (v 35)) (v 37)) (v 38)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 17) (v 36)) (v 37)) (v 38)) (v 39) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 18) (v 30)) (v 35)) (v 36)) (v 38)) (v 40) = false ∧
  Bool.xor (v 19) (v 33) = false ∧
  v 20 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 21) (v 33)) (v 35)) (v 36)) (v 37)) (v 39) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 22) (v 30)) (v 35)) (v 36)) (v 37)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 23) (v 30)) (v 37)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 24) (v 30)) (v 33)) (v 35)) (v 36)) (v 38)) (v 39) = false ∧
  v 25 = false ∧
  v 26 = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 27) (v 38)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 28) (v 33)) (v 35)) (v 36)) (v 37)) (v 39) = false ∧
  Bool.xor (v 29) (v 36) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 31) (v 35)) (v 37)) (v 38)) (v 39)) (v 40) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 32) (v 33)) (v 35)) (v 36)) (v 37)) (v 38) = false ∧
  v 34 = false ∧
  v 41 = false

def sixteenParameter (a b c d e f g h : Bool) : Fin 42 → Bool :=
  ![false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (e)) (f)) (h), Bool.xor (Bool.xor (Bool.xor (a) (c)) (d)) (e), Bool.xor (Bool.xor (Bool.xor (a) (b)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (a) (d)) (e)) (f), false, false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (e)) (f)) (h), false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (d)) (e)) (f)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (c) (e)) (g)) (h), h, Bool.xor (Bool.xor (f) (g)) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (g)) (h), false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (c)) (e)) (f)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (d) (e)) (f)) (g), Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (c)) (d)) (f)) (h), b, false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (g), Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (c)) (d)) (e)) (h), Bool.xor (Bool.xor (Bool.xor (a) (e)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (f)) (g), false, false, Bool.xor (Bool.xor (f) (g)) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (g), d, a, Bool.xor (Bool.xor (Bool.xor (Bool.xor (c) (e)) (f)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f), b, false, c, d, e, f, g, h, false]

def sixteenB0 : Fin 42 → Bool := ![false, false, true, false, true, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, true, true, false, true, false, false, false, true, true, true, true, true, false, false, true, true, false, true, true, false, false]
def sixteenB1 : Fin 42 → Bool := ![false, false, false, false, false, false, false, true, false, false, false, true, true, true, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, true, true, false, true, true, true, false]
def sixteenB2 : Fin 42 → Bool := ![false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true, true, true, true, false, true, false, false, true, true, false, false]
def sixteenB3 : Fin 42 → Bool := ![false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, true, true, true, true, false, false, false, true, true, true, true, false, false, false]
def sixteenB4 : Fin 42 → Bool := ![false, true, true, true, true, false, false, false, true, false, false, true, false, false, false, false, true, true, true, true, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, true, false, true, true, true, false, false]
def sixteenB5 : Fin 42 → Bool := ![false, true, false, true, true, false, false, false, true, false, true, true, true, false, false, false, false, true, true, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, true, false]
def sixteenB6 : Fin 42 → Bool := ![false, false, true, false, true, false, false, true, false, false, false, true, false, false, true, false, true, true, true, false, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, true, false, true, true, true, false, false]
def sixteenB7 : Fin 42 → Bool := ![false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, true, true, false, false, true, false, false, true, false, false, false, false, false]

def sixteenBasisSpan (a b c d e f g h : Bool) (i : Fin 42) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor ((a && sixteenB0 i)) ((b && sixteenB1 i))) ((c && sixteenB2 i))) ((d && sixteenB3 i))) ((e && sixteenB4 i))) ((f && sixteenB5 i))) ((g && sixteenB6 i))) ((h && sixteenB7 i))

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

private theorem xor8_zero (a b c d e f g h : Bool) :
    Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (e)) (f)) (g)) (h) = false → a = Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f)) (g)) (h) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

theorem rref_parameterization (v : Fin 42 → Bool) (h : sixteenRref v) :
    v = sixteenParameter (v 30) (v 33) (v 35) (v 36) (v 37) (v 38) (v 39) (v 40) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h31, h32, h34, h41⟩
  have e1 := xor8_zero (v 1) (v 30) (v 33) (v 35) (v 36) (v 37) (v 38) (v 40) h1
  have e2 := xor5_zero (v 2) (v 30) (v 35) (v 36) (v 37) h2
  have e3 := xor5_zero (v 3) (v 30) (v 33) (v 39) (v 40) h3
  have e4 := xor5_zero (v 4) (v 30) (v 36) (v 37) (v 38) h4
  have e7 := xor6_zero (v 7) (v 30) (v 33) (v 35) (v 39) (v 40) h7
  have e8 := xor8_zero (v 8) (v 30) (v 33) (v 35) (v 36) (v 37) (v 38) (v 40) h8
  have e10 := xor7_zero (v 10) (v 30) (v 36) (v 37) (v 38) (v 39) (v 40) h10
  have e11 := xor5_zero (v 11) (v 35) (v 37) (v 39) (v 40) h11
  have e12 := xor2_zero (v 12) (v 40) h12
  have e13 := xor4_zero (v 13) (v 38) (v 39) (v 40) h13
  have e14 := xor6_zero (v 14) (v 30) (v 33) (v 35) (v 39) (v 40) h14
  have e16 := xor7_zero (v 16) (v 30) (v 35) (v 37) (v 38) (v 39) (v 40) h16
  have e17 := xor5_zero (v 17) (v 36) (v 37) (v 38) (v 39) h17
  have e18 := xor6_zero (v 18) (v 30) (v 35) (v 36) (v 38) (v 40) h18
  have e19 := xor2_zero (v 19) (v 33) h19
  have e21 := xor6_zero (v 21) (v 33) (v 35) (v 36) (v 37) (v 39) h21
  have e22 := xor6_zero (v 22) (v 30) (v 35) (v 36) (v 37) (v 40) h22
  have e23 := xor5_zero (v 23) (v 30) (v 37) (v 39) (v 40) h23
  have e24 := xor7_zero (v 24) (v 30) (v 33) (v 35) (v 36) (v 38) (v 39) h24
  have e27 := xor4_zero (v 27) (v 38) (v 39) (v 40) h27
  have e28 := xor6_zero (v 28) (v 33) (v 35) (v 36) (v 37) (v 39) h28
  have e29 := xor2_zero (v 29) (v 36) h29
  have e31 := xor6_zero (v 31) (v 35) (v 37) (v 38) (v 39) (v 40) h31
  have e32 := xor6_zero (v 32) (v 33) (v 35) (v 36) (v 37) (v 38) h32
  funext i
  fin_cases i <;> simp [sixteenParameter, h0,e1,e2,e3,e4,h5,h6,e7,e8,h9,e10,e11,e12,e13,e14,h15,e16,e17,e18,e19,h20,e21,e22,e23,e24,h25,h26,e27,e28,e29,e31,e32,h34,h41]

theorem parameter_is_basis_span (a b c d e f g h : Bool) :
    sixteenParameter a b c d e f g h = sixteenBasisSpan (Bool.xor (Bool.xor (a) (d)) (g)) (Bool.xor (Bool.xor (c) (f)) (h)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (c)) (d)) (e)) (g)) (h)) (Bool.xor (c) (g)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f)) (g)) (Bool.xor (c) (f)) (Bool.xor (Bool.xor (b) (d)) (f)) (Bool.xor (Bool.xor (a) (f)) (h)) := by
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

theorem rref_in_basis_span (v : Fin 42 → Bool) (h : sixteenRref v) :
    ∃ a b c d e f g h : Bool, v = sixteenBasisSpan a b c d e f g h := by
  rw [rref_parameterization v h]
  exact ⟨Bool.xor (Bool.xor (v 30) (v 36)) (v 39), Bool.xor (Bool.xor (v 35) (v 38)) (v 40), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 30) (v 35)) (v 36)) (v 37)) (v 39)) (v 40), Bool.xor (v 35) (v 39), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 33) (v 35)) (v 36)) (v 37)) (v 38)) (v 39), Bool.xor (v 35) (v 38), Bool.xor (Bool.xor (v 33) (v 36)) (v 38), Bool.xor (Bool.xor (v 30) (v 38)) (v 40), parameter_is_basis_span _ _ _ _ _ _ _ _⟩

theorem basis_span_in_rref (a b c d e f g h : Bool) : sixteenRref (sixteenBasisSpan a b c d e f g h) := by
  unfold sixteenRref
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

#print axioms rref_parameterization
#print axioms parameter_is_basis_span
#print axioms rref_in_basis_span
#print axioms basis_span_in_rref
end Erdos672SixteenSelmerChecks
