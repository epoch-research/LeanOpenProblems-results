import Mathlib

/-!
Finite F₂ linear algebra for the eighteen-term genus-four quotient.
These masks come from `/workspace/erdos672_geometry_lab/verify_eighteen_descent.sage`.
The arithmetic-to-Selmer translation and geometric conclusions are not
formalized here; the last two basis vectors are merely formal local classes.
-/
namespace Erdos672EighteenSelmerChecks
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def eighteenRref (v : Fin 56 → Bool) : Prop :=
  v 0 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 1) (v 45)) (v 50)) (v 51)) (v 53)) (v 54) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 2) (v 47)) (v 49)) (v 51)) (v 53) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 3) (v 49)) (v 50)) (v 54)) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 4) (v 47)) (v 49)) (v 50)) (v 54) = false ∧
  v 5 = false ∧
  v 6 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 7) (v 44)) (v 45)) (v 47)) (v 49)) (v 50)) (v 54)) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 8) (v 44)) (v 47)) (v 55) = false ∧
  Bool.xor (v 9) (v 51) = false ∧
  Bool.xor (v 10) (v 45) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 11) (v 44)) (v 47)) (v 49)) (v 50)) (v 53) = false ∧
  v 12 = false ∧
  v 13 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 14) (v 44)) (v 45)) (v 47)) (v 49)) (v 50)) (v 54)) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (v 15) (v 43)) (v 51)) (v 55) = false ∧
  Bool.xor (v 16) (v 44) = false ∧
  v 17 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 18) (v 43)) (v 44)) (v 50)) (v 53) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 19) (v 45)) (v 47)) (v 49)) (v 53)) (v 55) = false ∧
  v 20 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 21) (v 43)) (v 44)) (v 47)) (v 50)) (v 51)) (v 54) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 22) (v 43)) (v 44)) (v 47)) (v 49)) (v 51)) (v 53)) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 23) (v 45)) (v 47)) (v 49)) (v 55) = false ∧
  Bool.xor (v 24) (v 45) = false ∧
  v 25 = false ∧
  Bool.xor (v 26) (v 54) = false ∧
  v 27 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 28) (v 43)) (v 44)) (v 47)) (v 50)) (v 51)) (v 54) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 29) (v 43)) (v 44)) (v 47)) (v 49)) (v 51)) (v 53)) (v 55) = false ∧
  v 30 = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 31) (v 47)) (v 49)) (v 50)) (v 53)) (v 54)) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 32) (v 43)) (v 44)) (v 50)) (v 53) = false ∧
  Bool.xor (v 33) (v 47) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 34) (v 45)) (v 47)) (v 51)) (v 54) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 35) (v 44)) (v 45)) (v 47)) (v 50)) (v 51)) (v 53)) (v 54)) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 36) (v 44)) (v 49)) (v 51)) (v 53)) (v 54) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 37) (v 45)) (v 47)) (v 49)) (v 55) = false ∧
  Bool.xor (Bool.xor (v 38) (v 47)) (v 53) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 39) (v 44)) (v 47)) (v 49)) (v 50)) (v 51)) (v 53)) (v 55) = false ∧
  v 40 = false ∧
  Bool.xor (v 41) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 42) (v 44)) (v 45)) (v 47)) (v 50)) (v 51)) (v 53)) (v 54)) (v 55) = false ∧
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 46) (v 47)) (v 49)) (v 50)) (v 53)) (v 54) = false ∧
  v 48 = false ∧
  v 52 = false

def eighteenParameter (a b c d e f g h i j : Bool) : Fin 56 → Bool :=
  ![false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (c) (f)) (g)) (h)) (i), Bool.xor (Bool.xor (Bool.xor (d) (e)) (g)) (h), Bool.xor (Bool.xor (Bool.xor (e) (f)) (i)) (j), Bool.xor (Bool.xor (Bool.xor (d) (e)) (f)) (i), false, false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f)) (i)) (j), Bool.xor (Bool.xor (b) (d)) (j), g, c, Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (d)) (e)) (f)) (h), false, false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f)) (i)) (j), Bool.xor (Bool.xor (a) (g)) (j), b, false, Bool.xor (Bool.xor (Bool.xor (a) (b)) (f)) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (c) (d)) (e)) (h)) (j), false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (d)) (f)) (g)) (i), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (d)) (e)) (g)) (h)) (j), Bool.xor (Bool.xor (Bool.xor (c) (d)) (e)) (j), c, false, i, false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (d)) (f)) (g)) (i), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (d)) (e)) (g)) (h)) (j), false, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (d) (e)) (f)) (h)) (i)) (j), Bool.xor (Bool.xor (Bool.xor (a) (b)) (f)) (h), d, Bool.xor (Bool.xor (Bool.xor (c) (d)) (g)) (i), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (f)) (g)) (h)) (i)) (j), Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (e)) (g)) (h)) (i), Bool.xor (Bool.xor (Bool.xor (c) (d)) (e)) (j), Bool.xor (d) (h), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (d)) (e)) (f)) (g)) (h)) (j), false, j, Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (f)) (g)) (h)) (i)) (j), a, b, c, Bool.xor (Bool.xor (Bool.xor (Bool.xor (d) (e)) (f)) (h)) (i), d, false, e, f, g, false, h, i, j]

def eighteenB0 : Fin 56 → Bool := ![false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, true, false, false, false, true, true, true, true, false, false, false, true, true, true, false, true, false, false, true, true, false, false, true, false, false]
def eighteenB1 : Fin 56 → Bool := ![false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, false, true, true, true, false, false, false, false]
def eighteenB2 : Fin 56 → Bool := ![false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, true, true, false, false, true, false, false, true, true, true, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false]
def eighteenB3 : Fin 56 → Bool := ![false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, false, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false, true, true, true, true, false, false, false, true, false, false, false, false, true, false]
def eighteenB4 : Fin 56 → Bool := ![false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, true, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false]
def eighteenB5 : Fin 56 → Bool := ![false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, true, true, false, false, false, false, true]
def eighteenB6 : Fin 56 → Bool := ![false, true, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, true, false, false]
def eighteenB7 : Fin 56 → Bool := ![false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, true, true, true, false, false, true, true]
def eighteenB8 : Fin 56 → Bool := ![false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, true, false, true, false, false, false, false, true, true, true, false, true, false, true, false, true, true, true, false, true, true, true, false, false, false, false, false, true, true, true]
def eighteenB9 : Fin 56 → Bool := ![false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, true, true, false, true, false, true, false, false, false, true, true, true, false, true, false, true, false, true, false, true, false, false, true, false, false, false, false, true]

def eighteenBasisSpan (a b c d e f g h i j : Bool) (idx : Fin 56) : Bool :=
  Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor ((a && eighteenB0 idx)) ((b && eighteenB1 idx))) ((c && eighteenB2 idx))) ((d && eighteenB3 idx))) ((e && eighteenB4 idx))) ((f && eighteenB5 idx))) ((g && eighteenB6 idx))) ((h && eighteenB7 idx))) ((i && eighteenB8 idx))) ((j && eighteenB9 idx))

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

private theorem xor9_zero (a b c d e f g h i : Bool) :
    Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (e)) (f)) (g)) (h)) (i) = false → a = Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (d)) (e)) (f)) (g)) (h)) (i) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases i <;> decide

theorem rref_parameterization (v : Fin 56 → Bool) (h : eighteenRref v) :
    v = eighteenParameter (v 43) (v 44) (v 45) (v 47) (v 49) (v 50) (v 51) (v 53) (v 54) (v 55) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h46, h48, h52⟩
  have e1 := xor6_zero (v 1) (v 45) (v 50) (v 51) (v 53) (v 54) h1
  have e2 := xor5_zero (v 2) (v 47) (v 49) (v 51) (v 53) h2
  have e3 := xor5_zero (v 3) (v 49) (v 50) (v 54) (v 55) h3
  have e4 := xor5_zero (v 4) (v 47) (v 49) (v 50) (v 54) h4
  have e7 := xor8_zero (v 7) (v 44) (v 45) (v 47) (v 49) (v 50) (v 54) (v 55) h7
  have e8 := xor4_zero (v 8) (v 44) (v 47) (v 55) h8
  have e9 := xor2_zero (v 9) (v 51) h9
  have e10 := xor2_zero (v 10) (v 45) h10
  have e11 := xor6_zero (v 11) (v 44) (v 47) (v 49) (v 50) (v 53) h11
  have e14 := xor8_zero (v 14) (v 44) (v 45) (v 47) (v 49) (v 50) (v 54) (v 55) h14
  have e15 := xor4_zero (v 15) (v 43) (v 51) (v 55) h15
  have e16 := xor2_zero (v 16) (v 44) h16
  have e18 := xor5_zero (v 18) (v 43) (v 44) (v 50) (v 53) h18
  have e19 := xor6_zero (v 19) (v 45) (v 47) (v 49) (v 53) (v 55) h19
  have e21 := xor7_zero (v 21) (v 43) (v 44) (v 47) (v 50) (v 51) (v 54) h21
  have e22 := xor8_zero (v 22) (v 43) (v 44) (v 47) (v 49) (v 51) (v 53) (v 55) h22
  have e23 := xor5_zero (v 23) (v 45) (v 47) (v 49) (v 55) h23
  have e24 := xor2_zero (v 24) (v 45) h24
  have e26 := xor2_zero (v 26) (v 54) h26
  have e28 := xor7_zero (v 28) (v 43) (v 44) (v 47) (v 50) (v 51) (v 54) h28
  have e29 := xor8_zero (v 29) (v 43) (v 44) (v 47) (v 49) (v 51) (v 53) (v 55) h29
  have e31 := xor7_zero (v 31) (v 47) (v 49) (v 50) (v 53) (v 54) (v 55) h31
  have e32 := xor5_zero (v 32) (v 43) (v 44) (v 50) (v 53) h32
  have e33 := xor2_zero (v 33) (v 47) h33
  have e34 := xor5_zero (v 34) (v 45) (v 47) (v 51) (v 54) h34
  have e35 := xor9_zero (v 35) (v 44) (v 45) (v 47) (v 50) (v 51) (v 53) (v 54) (v 55) h35
  have e36 := xor6_zero (v 36) (v 44) (v 49) (v 51) (v 53) (v 54) h36
  have e37 := xor5_zero (v 37) (v 45) (v 47) (v 49) (v 55) h37
  have e38 := xor3_zero (v 38) (v 47) (v 53) h38
  have e39 := xor8_zero (v 39) (v 44) (v 47) (v 49) (v 50) (v 51) (v 53) (v 55) h39
  have e41 := xor2_zero (v 41) (v 55) h41
  have e42 := xor9_zero (v 42) (v 44) (v 45) (v 47) (v 50) (v 51) (v 53) (v 54) (v 55) h42
  have e46 := xor6_zero (v 46) (v 47) (v 49) (v 50) (v 53) (v 54) h46
  funext i
  fin_cases i <;> simp [eighteenParameter, h0,e1,e2,e3,e4,h5,h6,e7,e8,e9,e10,e11,h12,h13,e14,e15,e16,h17,e18,e19,h20,e21,e22,e23,e24,h25,e26,h27,e28,e29,h30,e31,e32,e33,e34,e35,e36,e37,e38,e39,h40,e41,e42,e46,h48,h52]

theorem parameter_injective (a b c d e f g h i j a' b' c' d' e' f' g' h' i' j' : Bool)
    (hparam : eighteenParameter a b c d e f g h i j = eighteenParameter a' b' c' d' e' f' g' h' i' j') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' ∧ i = i' ∧ j = j' := by
  have h0 : a = a' := by
    have heq := congrFun hparam (43 : Fin 56)
    simpa [eighteenParameter] using heq
  have h1 : b = b' := by
    have heq := congrFun hparam (44 : Fin 56)
    simpa [eighteenParameter] using heq
  have h2 : c = c' := by
    have heq := congrFun hparam (45 : Fin 56)
    simpa [eighteenParameter] using heq
  have h3 : d = d' := by
    have heq := congrFun hparam (47 : Fin 56)
    simpa [eighteenParameter] using heq
  have h4 : e = e' := by
    have heq := congrFun hparam (49 : Fin 56)
    simpa [eighteenParameter] using heq
  have h5 : f = f' := by
    have heq := congrFun hparam (50 : Fin 56)
    simpa [eighteenParameter] using heq
  have h6 : g = g' := by
    have heq := congrFun hparam (51 : Fin 56)
    simpa [eighteenParameter] using heq
  have h7 : h = h' := by
    have heq := congrFun hparam (53 : Fin 56)
    simpa [eighteenParameter] using heq
  have h8 : i = i' := by
    have heq := congrFun hparam (54 : Fin 56)
    simpa [eighteenParameter] using heq
  have h9 : j = j' := by
    have heq := congrFun hparam (55 : Fin 56)
    simpa [eighteenParameter] using heq
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem boolNum2 : (2 : Bool) = 0 := by decide
private theorem boolNum3 : (3 : Bool) = 1 := by decide
private theorem boolNum4 : (4 : Bool) = 0 := by decide
private theorem boolNum5 : (5 : Bool) = 1 := by decide
private theorem boolNum6 : (6 : Bool) = 0 := by decide
private theorem boolNum7 : (7 : Bool) = 1 := by decide
private theorem boolNum8 : (8 : Bool) = 0 := by decide
private theorem boolNum9 : (9 : Bool) = 1 := by decide
private theorem boolNum10 : (10 : Bool) = 0 := by decide
private theorem boolNum11 : (11 : Bool) = 1 := by decide
private theorem boolNum12 : (12 : Bool) = 0 := by decide
private theorem boolNum13 : (13 : Bool) = 1 := by decide
private theorem boolNum14 : (14 : Bool) = 0 := by decide
private theorem boolNum15 : (15 : Bool) = 1 := by decide
private theorem boolNum16 : (16 : Bool) = 0 := by decide
private theorem boolNum17 : (17 : Bool) = 1 := by decide
private theorem boolNum18 : (18 : Bool) = 0 := by decide
private theorem boolNum19 : (19 : Bool) = 1 := by decide
private theorem boolNum20 : (20 : Bool) = 0 := by decide
private theorem boolNum21 : (21 : Bool) = 1 := by decide
private theorem boolNum22 : (22 : Bool) = 0 := by decide
private theorem boolNum23 : (23 : Bool) = 1 := by decide
private theorem boolNum24 : (24 : Bool) = 0 := by decide
private theorem boolNum25 : (25 : Bool) = 1 := by decide
private theorem boolNum26 : (26 : Bool) = 0 := by decide
private theorem boolNum27 : (27 : Bool) = 1 := by decide
private theorem boolNum28 : (28 : Bool) = 0 := by decide
private theorem boolNum29 : (29 : Bool) = 1 := by decide
private theorem boolNum30 : (30 : Bool) = 0 := by decide
private theorem boolNum31 : (31 : Bool) = 1 := by decide

theorem parameter_is_basis_span (a b c d e f g h i j : Bool) :
    eighteenParameter a b c d e f g h i j = eighteenBasisSpan (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (e)) (f)) (h)) (j)) (Bool.xor (Bool.xor (Bool.xor (a) (d)) (h)) (i)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (d)) (f)) (i)) (j)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (b)) (c)) (d)) (j)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (d)) (h)) (i)) (j)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (d)) (e)) (f)) (h)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (e)) (f)) (g)) (h)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (d)) (g)) (h)) (i)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (b) (c)) (g)) (h)) (j)) (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (a) (c)) (e)) (f)) (h)) (i)) := by
  funext idx
  fin_cases idx <;> simp [eighteenParameter, eighteenBasisSpan, eighteenB0, eighteenB1, eighteenB2, eighteenB3, eighteenB4, eighteenB5, eighteenB6, eighteenB7, eighteenB8, eighteenB9]
  all_goals simp only [← Bool.add_eq_xor, ← Bool.mul_eq_and, ← Bool.zero_eq_false, ← Bool.one_eq_true]
  all_goals ring_nf
  all_goals try simp only [boolNum2, boolNum3, boolNum4, boolNum5, boolNum6, boolNum7, boolNum8, boolNum9, boolNum10, boolNum11, boolNum12, boolNum13, boolNum14, boolNum15, boolNum16, boolNum17, boolNum18, boolNum19, boolNum20, boolNum21, boolNum22, boolNum23, boolNum24, boolNum25, boolNum26, boolNum27, boolNum28, boolNum29, boolNum30, boolNum31, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add]

theorem rref_in_basis_span (v : Fin 56 → Bool) (h : eighteenRref v) :
    ∃ a b c d e f g h i j : Bool, v = eighteenBasisSpan a b c d e f g h i j := by
  rw [rref_parameterization v h]
  exact ⟨Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 43) (v 44)) (v 45)) (v 49)) (v 50)) (v 53)) (v 55), Bool.xor (Bool.xor (Bool.xor (v 43) (v 47)) (v 53)) (v 54), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 43) (v 47)) (v 50)) (v 54)) (v 55), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 43) (v 44)) (v 45)) (v 47)) (v 55), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 44) (v 47)) (v 53)) (v 54)) (v 55), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 44) (v 47)) (v 49)) (v 50)) (v 53), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 43) (v 49)) (v 50)) (v 51)) (v 53), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 43) (v 47)) (v 51)) (v 53)) (v 54), Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 44) (v 45)) (v 51)) (v 53)) (v 55), Bool.xor (Bool.xor (Bool.xor (Bool.xor (Bool.xor (v 43) (v 45)) (v 49)) (v 50)) (v 53)) (v 54), parameter_is_basis_span _ _ _ _ _ _ _ _ _ _⟩

theorem basis_span_in_rref (a b c d e f g h i j : Bool) : eighteenRref (eighteenBasisSpan a b c d e f g h i j) := by
  simp [eighteenRref, eighteenBasisSpan, eighteenB0, eighteenB1, eighteenB2, eighteenB3, eighteenB4, eighteenB5, eighteenB6, eighteenB7, eighteenB8, eighteenB9]
  all_goals repeat' constructor
  all_goals simp only [← Bool.add_eq_xor, ← Bool.mul_eq_and, ← Bool.zero_eq_false, ← Bool.one_eq_true]
  all_goals ring_nf
  all_goals try simp only [boolNum2, boolNum3, boolNum4, boolNum5, boolNum6, boolNum7, boolNum8, boolNum9, boolNum10, boolNum11, boolNum12, boolNum13, boolNum14, boolNum15, boolNum16, boolNum17, boolNum18, boolNum19, boolNum20, boolNum21, boolNum22, boolNum23, boolNum24, boolNum25, boolNum26, boolNum27, boolNum28, boolNum29, boolNum30, boolNum31, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add]

#print axioms rref_parameterization
#print axioms parameter_injective
#print axioms parameter_is_basis_span
#print axioms rref_in_basis_span
#print axioms basis_span_in_rref
end Erdos672EighteenSelmerChecks
