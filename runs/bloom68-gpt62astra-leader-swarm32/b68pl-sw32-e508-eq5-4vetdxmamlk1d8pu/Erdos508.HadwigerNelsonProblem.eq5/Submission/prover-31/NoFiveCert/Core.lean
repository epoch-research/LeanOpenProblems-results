import Mathlib

/-! # Finite shell-palette obstruction certificate -/
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option linter.unusedVariables false
namespace Erdos508.NoFive
structure Pt where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Pt.sub (p q : Pt) : Pt := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def Pt.isUnit (p : Pt) : Bool := decide (p.a*p.d=p.b*p.c ∧ p.a^2+3*p.b^2+11*p.c^2+33*p.d^2=144)
def Pt.transverse (p q : Pt) : Bool :=
  let h := p.a*q.b - 11*p.d*q.c - q.a*p.b + 11*q.d*p.c
  let k := p.a*q.c - 3*p.d*q.b - q.a*p.c + 3*q.d*p.b
  decide (3*h^2 ≠ 11*k^2)

def V : Nat → Pt
  | 0 => ⟨-12,0,0,0⟩
  | 1 => ⟨-10,0,2,0⟩
  | 2 => ⟨-6,-6,0,0⟩
  | 3 => ⟨-6,6,0,0⟩
  | 4 => ⟨-5,-5,1,1⟩
  | 5 => ⟨-5,5,1,-1⟩
  | 6 => ⟨-3,-1,-3,-1⟩
  | 7 => ⟨-3,1,-3,1⟩
  | 8 => ⟨0,-2,0,-2⟩
  | 9 => ⟨0,2,0,2⟩
  | 10 => ⟨3,-1,3,-1⟩
  | 11 => ⟨3,1,3,1⟩
  | 12 => ⟨5,-5,-1,1⟩
  | 13 => ⟨5,5,-1,-1⟩
  | 14 => ⟨6,-6,0,0⟩
  | 15 => ⟨6,6,0,0⟩
  | 16 => ⟨10,0,-2,0⟩
  | 17 => ⟨12,0,0,0⟩
  | 18 => ⟨-22,0,2,0⟩
  | 19 => ⟨-18,-6,0,0⟩
  | 20 => ⟨-18,6,0,0⟩
  | 21 => ⟨-17,-5,1,1⟩
  | 22 => ⟨-17,5,1,-1⟩
  | 23 => ⟨-16,-6,2,0⟩
  | 24 => ⟨-16,6,2,0⟩
  | 25 => ⟨-15,-5,3,1⟩
  | 26 => ⟨-15,5,3,-1⟩
  | 27 => ⟨-13,-1,-1,-1⟩
  | 28 => ⟨-13,1,-1,1⟩
  | 29 => ⟨-11,-11,1,1⟩
  | 30 => ⟨-11,-1,1,-1⟩
  | 31 => ⟨-11,1,1,1⟩
  | 32 => ⟨-11,11,1,-1⟩
  | 33 => ⟨-9,-1,3,-1⟩
  | 34 => ⟨-9,1,3,1⟩
  | 35 => ⟨-8,-6,-2,0⟩
  | 36 => ⟨-8,6,-2,0⟩
  | 37 => ⟨-7,-5,-1,1⟩
  | 38 => ⟨-7,5,-1,-1⟩
  | 39 => ⟨-6,-4,0,2⟩
  | 40 => ⟨-6,4,0,-2⟩
  | 41 => ⟨-5,-7,1,-1⟩
  | 42 => ⟨-5,7,1,1⟩
  | 43 => ⟨-4,-6,2,0⟩
  | 44 => ⟨-4,6,2,0⟩
  | 45 => ⟨-3,-5,3,1⟩
  | 46 => ⟨-3,5,3,-1⟩
  | 47 => ⟨-2,0,-2,0⟩
  | 48 => ⟨-1,-11,-1,1⟩
  | 49 => ⟨-1,-1,-1,-1⟩
  | 50 => ⟨-1,1,-1,1⟩
  | 51 => ⟨-1,11,-1,-1⟩
  | 52 => ⟨0,-12,0,0⟩
  | 53 => ⟨0,-10,0,2⟩
  | 54 => ⟨0,10,0,-2⟩
  | 55 => ⟨0,12,0,0⟩
  | 56 => ⟨1,-11,1,1⟩
  | 57 => ⟨1,-1,1,-1⟩
  | 58 => ⟨1,1,1,1⟩
  | 59 => ⟨1,11,1,-1⟩
  | 60 => ⟨2,0,2,0⟩
  | 61 => ⟨3,-5,-3,1⟩
  | 62 => ⟨3,5,-3,-1⟩
  | 63 => ⟨4,-6,-2,0⟩
  | 64 => ⟨4,6,-2,0⟩
  | 65 => ⟨5,-7,-1,-1⟩
  | 66 => ⟨5,7,-1,1⟩
  | 67 => ⟨6,-4,0,2⟩
  | 68 => ⟨6,4,0,-2⟩
  | 69 => ⟨7,-5,1,1⟩
  | 70 => ⟨7,5,1,-1⟩
  | 71 => ⟨8,-6,2,0⟩
  | 72 => ⟨8,6,2,0⟩
  | 73 => ⟨9,-1,-3,-1⟩
  | 74 => ⟨9,1,-3,1⟩
  | 75 => ⟨11,-11,-1,1⟩
  | 76 => ⟨11,-1,-1,-1⟩
  | 77 => ⟨11,1,-1,1⟩
  | 78 => ⟨11,11,-1,-1⟩
  | 79 => ⟨13,-1,1,-1⟩
  | 80 => ⟨13,1,1,1⟩
  | 81 => ⟨15,-5,-3,1⟩
  | 82 => ⟨15,5,-3,-1⟩
  | 83 => ⟨16,-6,-2,0⟩
  | 84 => ⟨16,6,-2,0⟩
  | 85 => ⟨17,-5,-1,1⟩
  | 86 => ⟨17,5,-1,-1⟩
  | 87 => ⟨18,-6,0,0⟩
  | 88 => ⟨18,6,0,0⟩
  | 89 => ⟨22,0,-2,0⟩
  | _ => ⟨12,0,0,0⟩

structure Inputs (P : Fin 90 → Fin 5 → Prop) : Prop where
  any : ∀ i : Fin 90, ∃ c, P i c
  two : ∀ i : Fin 90, (V i).isUnit → ∀ k, ∃ c, c ≠ k ∧ P i c
  sep : ∀ i j : Fin 90, ((V i).sub (V j)).isUnit → (V i).transverse (V j) → ∀ c, P i c → P j c → False
  p0_0 : P 0 0
  p0_1 : P 0 1
  p2_2 : P 2 2
  p2_3 : P 2 3

theorem Any {A : Fin 5 → Prop} (h : ∃ c, A c) : (¬ A 0) → (¬ A 1) → (¬ A 2) → (¬ A 3) → (¬ A 4) → False := by
  intro n0 n1 n2 n3 n4
  obtain ⟨c,h⟩ := h
  fin_cases c <;> contradiction

theorem Duo0 {A : Fin 5 → Prop} (h : ∃ c, c ≠ (0:Fin 5) ∧ A c) : (¬ A 1) → (¬ A 2) → (¬ A 3) → (¬ A 4) → False := by
  intro n1 n2 n3 n4
  obtain ⟨c,hc,h⟩ := h
  fin_cases c <;> contradiction

theorem Duo1 {A : Fin 5 → Prop} (h : ∃ c, c ≠ (1:Fin 5) ∧ A c) : (¬ A 0) → (¬ A 2) → (¬ A 3) → (¬ A 4) → False := by
  intro n0 n2 n3 n4
  obtain ⟨c,hc,h⟩ := h
  fin_cases c <;> contradiction

theorem Duo2 {A : Fin 5 → Prop} (h : ∃ c, c ≠ (2:Fin 5) ∧ A c) : (¬ A 0) → (¬ A 1) → (¬ A 3) → (¬ A 4) → False := by
  intro n0 n1 n3 n4
  obtain ⟨c,hc,h⟩ := h
  fin_cases c <;> contradiction

theorem Duo3 {A : Fin 5 → Prop} (h : ∃ c, c ≠ (3:Fin 5) ∧ A c) : (¬ A 0) → (¬ A 1) → (¬ A 2) → (¬ A 4) → False := by
  intro n0 n1 n2 n4
  obtain ⟨c,hc,h⟩ := h
  fin_cases c <;> contradiction

theorem Duo4 {A : Fin 5 → Prop} (h : ∃ c, c ≠ (4:Fin 5) ∧ A c) : (¬ A 0) → (¬ A 1) → (¬ A 2) → (¬ A 3) → False := by
  intro n0 n1 n2 n3
  obtain ⟨c,hc,h⟩ := h
  fin_cases c <;> contradiction

theorem wu0 : (V 0).isUnit = true := by decide

theorem wu1 : (V 1).isUnit = true := by decide

theorem wu2 : (V 2).isUnit = true := by decide

theorem wu3 : (V 3).isUnit = true := by decide

theorem wu4 : (V 4).isUnit = true := by decide

theorem wu5 : (V 5).isUnit = true := by decide

theorem wu6 : (V 6).isUnit = true := by decide

theorem wu7 : (V 7).isUnit = true := by decide

theorem wu8 : (V 8).isUnit = true := by decide

theorem wu9 : (V 9).isUnit = true := by decide

theorem wu10 : (V 10).isUnit = true := by decide

theorem wu11 : (V 11).isUnit = true := by decide

theorem wu12 : (V 12).isUnit = true := by decide

theorem wu13 : (V 13).isUnit = true := by decide

theorem wu14 : (V 14).isUnit = true := by decide

theorem wu15 : (V 15).isUnit = true := by decide

theorem wu16 : (V 16).isUnit = true := by decide

theorem wu17 : (V 17).isUnit = true := by decide

theorem e0 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 2 c → False :=
  h.sep 0 2 (by decide) (by decide) c

theorem e1 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 3 c → False :=
  h.sep 0 3 (by decide) (by decide) c

theorem e2 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 18 c → False :=
  h.sep 0 18 (by decide) (by decide) c

theorem e3 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 19 c → False :=
  h.sep 0 19 (by decide) (by decide) c

theorem e4 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 20 c → False :=
  h.sep 0 20 (by decide) (by decide) c

theorem e5 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 21 c → False :=
  h.sep 0 21 (by decide) (by decide) c

theorem e6 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 22 c → False :=
  h.sep 0 22 (by decide) (by decide) c

theorem e7 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 33 c → False :=
  h.sep 0 33 (by decide) (by decide) c

theorem e8 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 34 c → False :=
  h.sep 0 34 (by decide) (by decide) c

theorem e9 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 37 c → False :=
  h.sep 0 37 (by decide) (by decide) c

theorem e10 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 38 c → False :=
  h.sep 0 38 (by decide) (by decide) c

theorem e11 {P} (h : Inputs P) (c : Fin 5) : P 0 c → P 47 c → False :=
  h.sep 0 47 (by decide) (by decide) c

theorem e12 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 4 c → False :=
  h.sep 1 4 (by decide) (by decide) c

theorem e13 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 5 c → False :=
  h.sep 1 5 (by decide) (by decide) c

theorem e14 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 18 c → False :=
  h.sep 1 18 (by decide) (by decide) c

theorem e15 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 23 c → False :=
  h.sep 1 23 (by decide) (by decide) c

theorem e16 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 24 c → False :=
  h.sep 1 24 (by decide) (by decide) c

theorem e17 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 25 c → False :=
  h.sep 1 25 (by decide) (by decide) c

theorem e18 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 26 c → False :=
  h.sep 1 26 (by decide) (by decide) c

theorem e19 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 27 c → False :=
  h.sep 1 27 (by decide) (by decide) c

theorem e20 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 28 c → False :=
  h.sep 1 28 (by decide) (by decide) c

theorem e21 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 43 c → False :=
  h.sep 1 43 (by decide) (by decide) c

theorem e22 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 44 c → False :=
  h.sep 1 44 (by decide) (by decide) c

theorem e23 {P} (h : Inputs P) (c : Fin 5) : P 1 c → P 60 c → False :=
  h.sep 1 60 (by decide) (by decide) c

theorem e24 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 14 c → False :=
  h.sep 2 14 (by decide) (by decide) c

theorem e25 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 19 c → False :=
  h.sep 2 19 (by decide) (by decide) c

theorem e26 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 23 c → False :=
  h.sep 2 23 (by decide) (by decide) c

theorem e27 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 29 c → False :=
  h.sep 2 29 (by decide) (by decide) c

theorem e28 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 30 c → False :=
  h.sep 2 30 (by decide) (by decide) c

theorem e29 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 39 c → False :=
  h.sep 2 39 (by decide) (by decide) c

theorem e30 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 45 c → False :=
  h.sep 2 45 (by decide) (by decide) c

theorem e31 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 48 c → False :=
  h.sep 2 48 (by decide) (by decide) c

theorem e32 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 49 c → False :=
  h.sep 2 49 (by decide) (by decide) c

theorem e33 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 52 c → False :=
  h.sep 2 52 (by decide) (by decide) c

theorem e34 {P} (h : Inputs P) (c : Fin 5) : P 2 c → P 63 c → False :=
  h.sep 2 63 (by decide) (by decide) c

theorem e35 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 15 c → False :=
  h.sep 3 15 (by decide) (by decide) c

theorem e36 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 20 c → False :=
  h.sep 3 20 (by decide) (by decide) c

theorem e37 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 24 c → False :=
  h.sep 3 24 (by decide) (by decide) c

theorem e38 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 31 c → False :=
  h.sep 3 31 (by decide) (by decide) c

theorem e39 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 32 c → False :=
  h.sep 3 32 (by decide) (by decide) c

theorem e40 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 40 c → False :=
  h.sep 3 40 (by decide) (by decide) c

theorem e41 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 46 c → False :=
  h.sep 3 46 (by decide) (by decide) c

theorem e42 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 50 c → False :=
  h.sep 3 50 (by decide) (by decide) c

theorem e43 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 51 c → False :=
  h.sep 3 51 (by decide) (by decide) c

theorem e44 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 55 c → False :=
  h.sep 3 55 (by decide) (by decide) c

theorem e45 {P} (h : Inputs P) (c : Fin 5) : P 3 c → P 64 c → False :=
  h.sep 3 64 (by decide) (by decide) c

theorem e46 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 12 c → False :=
  h.sep 4 12 (by decide) (by decide) c

theorem e47 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 21 c → False :=
  h.sep 4 21 (by decide) (by decide) c

theorem e48 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 25 c → False :=
  h.sep 4 25 (by decide) (by decide) c

theorem e49 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 29 c → False :=
  h.sep 4 29 (by decide) (by decide) c

theorem e50 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 31 c → False :=
  h.sep 4 31 (by decide) (by decide) c

theorem e51 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 35 c → False :=
  h.sep 4 35 (by decide) (by decide) c

theorem e52 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 41 c → False :=
  h.sep 4 41 (by decide) (by decide) c

theorem e53 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 53 c → False :=
  h.sep 4 53 (by decide) (by decide) c

theorem e54 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 56 c → False :=
  h.sep 4 56 (by decide) (by decide) c

theorem e55 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 58 c → False :=
  h.sep 4 58 (by decide) (by decide) c

theorem e56 {P} (h : Inputs P) (c : Fin 5) : P 4 c → P 69 c → False :=
  h.sep 4 69 (by decide) (by decide) c

theorem e57 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 13 c → False :=
  h.sep 5 13 (by decide) (by decide) c

theorem e58 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 22 c → False :=
  h.sep 5 22 (by decide) (by decide) c

theorem e59 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 26 c → False :=
  h.sep 5 26 (by decide) (by decide) c

theorem e60 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 30 c → False :=
  h.sep 5 30 (by decide) (by decide) c

theorem e61 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 32 c → False :=
  h.sep 5 32 (by decide) (by decide) c

theorem e62 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 36 c → False :=
  h.sep 5 36 (by decide) (by decide) c

theorem e63 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 42 c → False :=
  h.sep 5 42 (by decide) (by decide) c

theorem e64 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 54 c → False :=
  h.sep 5 54 (by decide) (by decide) c

theorem e65 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 57 c → False :=
  h.sep 5 57 (by decide) (by decide) c

theorem e66 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 59 c → False :=
  h.sep 5 59 (by decide) (by decide) c

theorem e67 {P} (h : Inputs P) (c : Fin 5) : P 5 c → P 70 c → False :=
  h.sep 5 70 (by decide) (by decide) c

theorem e68 {P} (h : Inputs P) (c : Fin 5) : P 6 c → P 7 c → False :=
  h.sep 6 7 (by decide) (by decide) c

theorem e69 {P} (h : Inputs P) (c : Fin 5) : P 6 c → P 8 c → False :=
  h.sep 6 8 (by decide) (by decide) c

theorem e70 {P} (h : Inputs P) (c : Fin 5) : P 6 c → P 27 c → False :=
  h.sep 6 27 (by decide) (by decide) c

theorem e71 {P} (h : Inputs P) (c : Fin 5) : P 6 c → P 35 c → False :=
  h.sep 6 35 (by decide) (by decide) c

theorem e72 {P} (h : Inputs P) (c : Fin 5) : P 6 c → P 62 c → False :=
  h.sep 6 62 (by decide) (by decide) c

theorem e73 {P} (h : Inputs P) (c : Fin 5) : P 6 c → P 73 c → False :=
  h.sep 6 73 (by decide) (by decide) c

theorem e74 {P} (h : Inputs P) (c : Fin 5) : P 7 c → P 9 c → False :=
  h.sep 7 9 (by decide) (by decide) c

theorem e75 {P} (h : Inputs P) (c : Fin 5) : P 7 c → P 28 c → False :=
  h.sep 7 28 (by decide) (by decide) c

theorem e76 {P} (h : Inputs P) (c : Fin 5) : P 7 c → P 36 c → False :=
  h.sep 7 36 (by decide) (by decide) c

theorem e77 {P} (h : Inputs P) (c : Fin 5) : P 7 c → P 61 c → False :=
  h.sep 7 61 (by decide) (by decide) c

theorem e78 {P} (h : Inputs P) (c : Fin 5) : P 7 c → P 74 c → False :=
  h.sep 7 74 (by decide) (by decide) c

theorem e79 {P} (h : Inputs P) (c : Fin 5) : P 8 c → P 10 c → False :=
  h.sep 8 10 (by decide) (by decide) c

theorem e80 {P} (h : Inputs P) (c : Fin 5) : P 8 c → P 40 c → False :=
  h.sep 8 40 (by decide) (by decide) c

theorem e81 {P} (h : Inputs P) (c : Fin 5) : P 8 c → P 41 c → False :=
  h.sep 8 41 (by decide) (by decide) c

theorem e82 {P} (h : Inputs P) (c : Fin 5) : P 8 c → P 65 c → False :=
  h.sep 8 65 (by decide) (by decide) c

theorem e83 {P} (h : Inputs P) (c : Fin 5) : P 8 c → P 68 c → False :=
  h.sep 8 68 (by decide) (by decide) c

theorem e84 {P} (h : Inputs P) (c : Fin 5) : P 9 c → P 11 c → False :=
  h.sep 9 11 (by decide) (by decide) c

theorem e85 {P} (h : Inputs P) (c : Fin 5) : P 9 c → P 39 c → False :=
  h.sep 9 39 (by decide) (by decide) c

theorem e86 {P} (h : Inputs P) (c : Fin 5) : P 9 c → P 42 c → False :=
  h.sep 9 42 (by decide) (by decide) c

theorem e87 {P} (h : Inputs P) (c : Fin 5) : P 9 c → P 66 c → False :=
  h.sep 9 66 (by decide) (by decide) c

theorem e88 {P} (h : Inputs P) (c : Fin 5) : P 9 c → P 67 c → False :=
  h.sep 9 67 (by decide) (by decide) c

theorem e89 {P} (h : Inputs P) (c : Fin 5) : P 10 c → P 11 c → False :=
  h.sep 10 11 (by decide) (by decide) c

theorem e90 {P} (h : Inputs P) (c : Fin 5) : P 10 c → P 33 c → False :=
  h.sep 10 33 (by decide) (by decide) c

theorem e91 {P} (h : Inputs P) (c : Fin 5) : P 10 c → P 46 c → False :=
  h.sep 10 46 (by decide) (by decide) c

theorem e92 {P} (h : Inputs P) (c : Fin 5) : P 10 c → P 71 c → False :=
  h.sep 10 71 (by decide) (by decide) c

theorem e93 {P} (h : Inputs P) (c : Fin 5) : P 10 c → P 79 c → False :=
  h.sep 10 79 (by decide) (by decide) c

theorem e94 {P} (h : Inputs P) (c : Fin 5) : P 11 c → P 34 c → False :=
  h.sep 11 34 (by decide) (by decide) c

theorem e95 {P} (h : Inputs P) (c : Fin 5) : P 11 c → P 45 c → False :=
  h.sep 11 45 (by decide) (by decide) c

theorem e96 {P} (h : Inputs P) (c : Fin 5) : P 11 c → P 72 c → False :=
  h.sep 11 72 (by decide) (by decide) c

theorem e97 {P} (h : Inputs P) (c : Fin 5) : P 11 c → P 80 c → False :=
  h.sep 11 80 (by decide) (by decide) c

theorem e98 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 16 c → False :=
  h.sep 12 16 (by decide) (by decide) c

theorem e99 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 37 c → False :=
  h.sep 12 37 (by decide) (by decide) c

theorem e100 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 48 c → False :=
  h.sep 12 48 (by decide) (by decide) c

theorem e101 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 50 c → False :=
  h.sep 12 50 (by decide) (by decide) c

theorem e102 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 53 c → False :=
  h.sep 12 53 (by decide) (by decide) c

theorem e103 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 65 c → False :=
  h.sep 12 65 (by decide) (by decide) c

theorem e104 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 71 c → False :=
  h.sep 12 71 (by decide) (by decide) c

theorem e105 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 75 c → False :=
  h.sep 12 75 (by decide) (by decide) c

theorem e106 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 77 c → False :=
  h.sep 12 77 (by decide) (by decide) c

theorem e107 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 81 c → False :=
  h.sep 12 81 (by decide) (by decide) c

theorem e108 {P} (h : Inputs P) (c : Fin 5) : P 12 c → P 85 c → False :=
  h.sep 12 85 (by decide) (by decide) c

theorem e109 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 16 c → False :=
  h.sep 13 16 (by decide) (by decide) c

theorem e110 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 38 c → False :=
  h.sep 13 38 (by decide) (by decide) c

theorem e111 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 49 c → False :=
  h.sep 13 49 (by decide) (by decide) c

theorem e112 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 51 c → False :=
  h.sep 13 51 (by decide) (by decide) c

theorem e113 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 54 c → False :=
  h.sep 13 54 (by decide) (by decide) c

theorem e114 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 66 c → False :=
  h.sep 13 66 (by decide) (by decide) c

theorem e115 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 72 c → False :=
  h.sep 13 72 (by decide) (by decide) c

theorem e116 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 76 c → False :=
  h.sep 13 76 (by decide) (by decide) c

theorem e117 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 78 c → False :=
  h.sep 13 78 (by decide) (by decide) c

theorem e118 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 82 c → False :=
  h.sep 13 82 (by decide) (by decide) c

theorem e119 {P} (h : Inputs P) (c : Fin 5) : P 13 c → P 86 c → False :=
  h.sep 13 86 (by decide) (by decide) c

theorem e120 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 17 c → False :=
  h.sep 14 17 (by decide) (by decide) c

theorem e121 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 43 c → False :=
  h.sep 14 43 (by decide) (by decide) c

theorem e122 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 52 c → False :=
  h.sep 14 52 (by decide) (by decide) c

theorem e123 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 56 c → False :=
  h.sep 14 56 (by decide) (by decide) c

theorem e124 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 57 c → False :=
  h.sep 14 57 (by decide) (by decide) c

theorem e125 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 61 c → False :=
  h.sep 14 61 (by decide) (by decide) c

theorem e126 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 67 c → False :=
  h.sep 14 67 (by decide) (by decide) c

theorem e127 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 75 c → False :=
  h.sep 14 75 (by decide) (by decide) c

theorem e128 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 76 c → False :=
  h.sep 14 76 (by decide) (by decide) c

theorem e129 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 83 c → False :=
  h.sep 14 83 (by decide) (by decide) c

theorem e130 {P} (h : Inputs P) (c : Fin 5) : P 14 c → P 87 c → False :=
  h.sep 14 87 (by decide) (by decide) c

theorem e131 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 17 c → False :=
  h.sep 15 17 (by decide) (by decide) c

theorem e132 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 44 c → False :=
  h.sep 15 44 (by decide) (by decide) c

theorem e133 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 55 c → False :=
  h.sep 15 55 (by decide) (by decide) c

theorem e134 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 58 c → False :=
  h.sep 15 58 (by decide) (by decide) c

theorem e135 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 59 c → False :=
  h.sep 15 59 (by decide) (by decide) c

theorem e136 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 62 c → False :=
  h.sep 15 62 (by decide) (by decide) c

theorem e137 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 68 c → False :=
  h.sep 15 68 (by decide) (by decide) c

theorem e138 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 77 c → False :=
  h.sep 15 77 (by decide) (by decide) c

theorem e139 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 78 c → False :=
  h.sep 15 78 (by decide) (by decide) c

theorem e140 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 84 c → False :=
  h.sep 15 84 (by decide) (by decide) c

theorem e141 {P} (h : Inputs P) (c : Fin 5) : P 15 c → P 88 c → False :=
  h.sep 15 88 (by decide) (by decide) c

theorem e142 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 47 c → False :=
  h.sep 16 47 (by decide) (by decide) c

theorem e143 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 63 c → False :=
  h.sep 16 63 (by decide) (by decide) c

theorem e144 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 64 c → False :=
  h.sep 16 64 (by decide) (by decide) c

theorem e145 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 79 c → False :=
  h.sep 16 79 (by decide) (by decide) c

theorem e146 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 80 c → False :=
  h.sep 16 80 (by decide) (by decide) c

theorem e147 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 81 c → False :=
  h.sep 16 81 (by decide) (by decide) c

theorem e148 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 82 c → False :=
  h.sep 16 82 (by decide) (by decide) c

theorem e149 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 83 c → False :=
  h.sep 16 83 (by decide) (by decide) c

theorem e150 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 84 c → False :=
  h.sep 16 84 (by decide) (by decide) c

theorem e151 {P} (h : Inputs P) (c : Fin 5) : P 16 c → P 89 c → False :=
  h.sep 16 89 (by decide) (by decide) c

theorem e152 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 60 c → False :=
  h.sep 17 60 (by decide) (by decide) c

theorem e153 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 69 c → False :=
  h.sep 17 69 (by decide) (by decide) c

theorem e154 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 70 c → False :=
  h.sep 17 70 (by decide) (by decide) c

theorem e155 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 73 c → False :=
  h.sep 17 73 (by decide) (by decide) c

theorem e156 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 74 c → False :=
  h.sep 17 74 (by decide) (by decide) c

theorem e157 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 85 c → False :=
  h.sep 17 85 (by decide) (by decide) c

theorem e158 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 86 c → False :=
  h.sep 17 86 (by decide) (by decide) c

theorem e159 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 87 c → False :=
  h.sep 17 87 (by decide) (by decide) c

theorem e160 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 88 c → False :=
  h.sep 17 88 (by decide) (by decide) c

theorem e161 {P} (h : Inputs P) (c : Fin 5) : P 17 c → P 89 c → False :=
  h.sep 17 89 (by decide) (by decide) c

theorem e162 {P} (h : Inputs P) (c : Fin 5) : P 18 c → P 21 c → False :=
  h.sep 18 21 (by decide) (by decide) c

theorem e163 {P} (h : Inputs P) (c : Fin 5) : P 18 c → P 22 c → False :=
  h.sep 18 22 (by decide) (by decide) c

theorem e164 {P} (h : Inputs P) (c : Fin 5) : P 18 c → P 23 c → False :=
  h.sep 18 23 (by decide) (by decide) c

theorem e165 {P} (h : Inputs P) (c : Fin 5) : P 18 c → P 24 c → False :=
  h.sep 18 24 (by decide) (by decide) c

theorem e166 {P} (h : Inputs P) (c : Fin 5) : P 19 c → P 25 c → False :=
  h.sep 19 25 (by decide) (by decide) c

theorem e167 {P} (h : Inputs P) (c : Fin 5) : P 19 c → P 27 c → False :=
  h.sep 19 27 (by decide) (by decide) c

theorem e168 {P} (h : Inputs P) (c : Fin 5) : P 19 c → P 35 c → False :=
  h.sep 19 35 (by decide) (by decide) c

theorem e169 {P} (h : Inputs P) (c : Fin 5) : P 20 c → P 26 c → False :=
  h.sep 20 26 (by decide) (by decide) c

theorem e170 {P} (h : Inputs P) (c : Fin 5) : P 20 c → P 28 c → False :=
  h.sep 20 28 (by decide) (by decide) c

theorem e171 {P} (h : Inputs P) (c : Fin 5) : P 20 c → P 36 c → False :=
  h.sep 20 36 (by decide) (by decide) c

theorem e172 {P} (h : Inputs P) (c : Fin 5) : P 21 c → P 29 c → False :=
  h.sep 21 29 (by decide) (by decide) c

theorem e173 {P} (h : Inputs P) (c : Fin 5) : P 21 c → P 31 c → False :=
  h.sep 21 31 (by decide) (by decide) c

theorem e174 {P} (h : Inputs P) (c : Fin 5) : P 21 c → P 37 c → False :=
  h.sep 21 37 (by decide) (by decide) c

theorem e175 {P} (h : Inputs P) (c : Fin 5) : P 22 c → P 30 c → False :=
  h.sep 22 30 (by decide) (by decide) c

theorem e176 {P} (h : Inputs P) (c : Fin 5) : P 22 c → P 32 c → False :=
  h.sep 22 32 (by decide) (by decide) c

theorem e177 {P} (h : Inputs P) (c : Fin 5) : P 22 c → P 38 c → False :=
  h.sep 22 38 (by decide) (by decide) c

theorem e178 {P} (h : Inputs P) (c : Fin 5) : P 23 c → P 29 c → False :=
  h.sep 23 29 (by decide) (by decide) c

theorem e179 {P} (h : Inputs P) (c : Fin 5) : P 23 c → P 30 c → False :=
  h.sep 23 30 (by decide) (by decide) c

theorem e180 {P} (h : Inputs P) (c : Fin 5) : P 23 c → P 43 c → False :=
  h.sep 23 43 (by decide) (by decide) c

theorem e181 {P} (h : Inputs P) (c : Fin 5) : P 24 c → P 31 c → False :=
  h.sep 24 31 (by decide) (by decide) c

theorem e182 {P} (h : Inputs P) (c : Fin 5) : P 24 c → P 32 c → False :=
  h.sep 24 32 (by decide) (by decide) c

theorem e183 {P} (h : Inputs P) (c : Fin 5) : P 24 c → P 44 c → False :=
  h.sep 24 44 (by decide) (by decide) c

theorem e184 {P} (h : Inputs P) (c : Fin 5) : P 25 c → P 34 c → False :=
  h.sep 25 34 (by decide) (by decide) c

theorem e185 {P} (h : Inputs P) (c : Fin 5) : P 25 c → P 45 c → False :=
  h.sep 25 45 (by decide) (by decide) c

theorem e186 {P} (h : Inputs P) (c : Fin 5) : P 26 c → P 33 c → False :=
  h.sep 26 33 (by decide) (by decide) c

theorem e187 {P} (h : Inputs P) (c : Fin 5) : P 26 c → P 46 c → False :=
  h.sep 26 46 (by decide) (by decide) c

theorem e188 {P} (h : Inputs P) (c : Fin 5) : P 27 c → P 28 c → False :=
  h.sep 27 28 (by decide) (by decide) c

theorem e189 {P} (h : Inputs P) (c : Fin 5) : P 27 c → P 35 c → False :=
  h.sep 27 35 (by decide) (by decide) c

theorem e190 {P} (h : Inputs P) (c : Fin 5) : P 27 c → P 38 c → False :=
  h.sep 27 38 (by decide) (by decide) c

theorem e191 {P} (h : Inputs P) (c : Fin 5) : P 27 c → P 49 c → False :=
  h.sep 27 49 (by decide) (by decide) c

theorem e192 {P} (h : Inputs P) (c : Fin 5) : P 28 c → P 36 c → False :=
  h.sep 28 36 (by decide) (by decide) c

theorem e193 {P} (h : Inputs P) (c : Fin 5) : P 28 c → P 37 c → False :=
  h.sep 28 37 (by decide) (by decide) c

theorem e194 {P} (h : Inputs P) (c : Fin 5) : P 28 c → P 50 c → False :=
  h.sep 28 50 (by decide) (by decide) c

theorem e195 {P} (h : Inputs P) (c : Fin 5) : P 29 c → P 48 c → False :=
  h.sep 29 48 (by decide) (by decide) c

theorem e196 {P} (h : Inputs P) (c : Fin 5) : P 29 c → P 56 c → False :=
  h.sep 29 56 (by decide) (by decide) c

theorem e197 {P} (h : Inputs P) (c : Fin 5) : P 30 c → P 40 c → False :=
  h.sep 30 40 (by decide) (by decide) c

theorem e198 {P} (h : Inputs P) (c : Fin 5) : P 30 c → P 41 c → False :=
  h.sep 30 41 (by decide) (by decide) c

theorem e199 {P} (h : Inputs P) (c : Fin 5) : P 30 c → P 49 c → False :=
  h.sep 30 49 (by decide) (by decide) c

theorem e200 {P} (h : Inputs P) (c : Fin 5) : P 30 c → P 57 c → False :=
  h.sep 30 57 (by decide) (by decide) c

theorem e201 {P} (h : Inputs P) (c : Fin 5) : P 31 c → P 39 c → False :=
  h.sep 31 39 (by decide) (by decide) c

theorem e202 {P} (h : Inputs P) (c : Fin 5) : P 31 c → P 42 c → False :=
  h.sep 31 42 (by decide) (by decide) c

theorem e203 {P} (h : Inputs P) (c : Fin 5) : P 31 c → P 50 c → False :=
  h.sep 31 50 (by decide) (by decide) c

theorem e204 {P} (h : Inputs P) (c : Fin 5) : P 31 c → P 58 c → False :=
  h.sep 31 58 (by decide) (by decide) c

theorem e205 {P} (h : Inputs P) (c : Fin 5) : P 32 c → P 51 c → False :=
  h.sep 32 51 (by decide) (by decide) c

theorem e206 {P} (h : Inputs P) (c : Fin 5) : P 32 c → P 59 c → False :=
  h.sep 32 59 (by decide) (by decide) c

theorem e207 {P} (h : Inputs P) (c : Fin 5) : P 33 c → P 34 c → False :=
  h.sep 33 34 (by decide) (by decide) c

theorem e208 {P} (h : Inputs P) (c : Fin 5) : P 33 c → P 43 c → False :=
  h.sep 33 43 (by decide) (by decide) c

theorem e209 {P} (h : Inputs P) (c : Fin 5) : P 33 c → P 46 c → False :=
  h.sep 33 46 (by decide) (by decide) c

theorem e210 {P} (h : Inputs P) (c : Fin 5) : P 33 c → P 57 c → False :=
  h.sep 33 57 (by decide) (by decide) c

theorem e211 {P} (h : Inputs P) (c : Fin 5) : P 34 c → P 44 c → False :=
  h.sep 34 44 (by decide) (by decide) c

theorem e212 {P} (h : Inputs P) (c : Fin 5) : P 34 c → P 45 c → False :=
  h.sep 34 45 (by decide) (by decide) c

theorem e213 {P} (h : Inputs P) (c : Fin 5) : P 34 c → P 58 c → False :=
  h.sep 34 58 (by decide) (by decide) c

theorem e214 {P} (h : Inputs P) (c : Fin 5) : P 35 c → P 41 c → False :=
  h.sep 35 41 (by decide) (by decide) c

theorem e215 {P} (h : Inputs P) (c : Fin 5) : P 35 c → P 47 c → False :=
  h.sep 35 47 (by decide) (by decide) c

theorem e216 {P} (h : Inputs P) (c : Fin 5) : P 35 c → P 63 c → False :=
  h.sep 35 63 (by decide) (by decide) c

theorem e217 {P} (h : Inputs P) (c : Fin 5) : P 36 c → P 42 c → False :=
  h.sep 36 42 (by decide) (by decide) c

theorem e218 {P} (h : Inputs P) (c : Fin 5) : P 36 c → P 47 c → False :=
  h.sep 36 47 (by decide) (by decide) c

theorem e219 {P} (h : Inputs P) (c : Fin 5) : P 36 c → P 64 c → False :=
  h.sep 36 64 (by decide) (by decide) c

theorem e220 {P} (h : Inputs P) (c : Fin 5) : P 37 c → P 47 c → False :=
  h.sep 37 47 (by decide) (by decide) c

theorem e221 {P} (h : Inputs P) (c : Fin 5) : P 37 c → P 48 c → False :=
  h.sep 37 48 (by decide) (by decide) c

theorem e222 {P} (h : Inputs P) (c : Fin 5) : P 37 c → P 50 c → False :=
  h.sep 37 50 (by decide) (by decide) c

theorem e223 {P} (h : Inputs P) (c : Fin 5) : P 37 c → P 61 c → False :=
  h.sep 37 61 (by decide) (by decide) c

theorem e224 {P} (h : Inputs P) (c : Fin 5) : P 38 c → P 47 c → False :=
  h.sep 38 47 (by decide) (by decide) c

theorem e225 {P} (h : Inputs P) (c : Fin 5) : P 38 c → P 49 c → False :=
  h.sep 38 49 (by decide) (by decide) c

theorem e226 {P} (h : Inputs P) (c : Fin 5) : P 38 c → P 51 c → False :=
  h.sep 38 51 (by decide) (by decide) c

theorem e227 {P} (h : Inputs P) (c : Fin 5) : P 38 c → P 62 c → False :=
  h.sep 38 62 (by decide) (by decide) c

theorem e228 {P} (h : Inputs P) (c : Fin 5) : P 39 c → P 45 c → False :=
  h.sep 39 45 (by decide) (by decide) c

theorem e229 {P} (h : Inputs P) (c : Fin 5) : P 39 c → P 50 c → False :=
  h.sep 39 50 (by decide) (by decide) c

theorem e230 {P} (h : Inputs P) (c : Fin 5) : P 39 c → P 53 c → False :=
  h.sep 39 53 (by decide) (by decide) c

theorem e231 {P} (h : Inputs P) (c : Fin 5) : P 39 c → P 67 c → False :=
  h.sep 39 67 (by decide) (by decide) c

theorem e232 {P} (h : Inputs P) (c : Fin 5) : P 40 c → P 46 c → False :=
  h.sep 40 46 (by decide) (by decide) c

theorem e233 {P} (h : Inputs P) (c : Fin 5) : P 40 c → P 49 c → False :=
  h.sep 40 49 (by decide) (by decide) c

theorem e234 {P} (h : Inputs P) (c : Fin 5) : P 40 c → P 54 c → False :=
  h.sep 40 54 (by decide) (by decide) c

theorem e235 {P} (h : Inputs P) (c : Fin 5) : P 40 c → P 68 c → False :=
  h.sep 40 68 (by decide) (by decide) c

theorem e236 {P} (h : Inputs P) (c : Fin 5) : P 41 c → P 52 c → False :=
  h.sep 41 52 (by decide) (by decide) c

theorem e237 {P} (h : Inputs P) (c : Fin 5) : P 41 c → P 57 c → False :=
  h.sep 41 57 (by decide) (by decide) c

theorem e238 {P} (h : Inputs P) (c : Fin 5) : P 41 c → P 65 c → False :=
  h.sep 41 65 (by decide) (by decide) c

theorem e239 {P} (h : Inputs P) (c : Fin 5) : P 42 c → P 55 c → False :=
  h.sep 42 55 (by decide) (by decide) c

theorem e240 {P} (h : Inputs P) (c : Fin 5) : P 42 c → P 58 c → False :=
  h.sep 42 58 (by decide) (by decide) c

theorem e241 {P} (h : Inputs P) (c : Fin 5) : P 42 c → P 66 c → False :=
  h.sep 42 66 (by decide) (by decide) c

theorem e242 {P} (h : Inputs P) (c : Fin 5) : P 43 c → P 56 c → False :=
  h.sep 43 56 (by decide) (by decide) c

theorem e243 {P} (h : Inputs P) (c : Fin 5) : P 43 c → P 57 c → False :=
  h.sep 43 57 (by decide) (by decide) c

theorem e244 {P} (h : Inputs P) (c : Fin 5) : P 43 c → P 60 c → False :=
  h.sep 43 60 (by decide) (by decide) c

theorem e245 {P} (h : Inputs P) (c : Fin 5) : P 43 c → P 71 c → False :=
  h.sep 43 71 (by decide) (by decide) c

theorem e246 {P} (h : Inputs P) (c : Fin 5) : P 44 c → P 58 c → False :=
  h.sep 44 58 (by decide) (by decide) c

theorem e247 {P} (h : Inputs P) (c : Fin 5) : P 44 c → P 59 c → False :=
  h.sep 44 59 (by decide) (by decide) c

theorem e248 {P} (h : Inputs P) (c : Fin 5) : P 44 c → P 60 c → False :=
  h.sep 44 60 (by decide) (by decide) c

theorem e249 {P} (h : Inputs P) (c : Fin 5) : P 44 c → P 72 c → False :=
  h.sep 44 72 (by decide) (by decide) c

theorem e250 {P} (h : Inputs P) (c : Fin 5) : P 45 c → P 60 c → False :=
  h.sep 45 60 (by decide) (by decide) c

theorem e251 {P} (h : Inputs P) (c : Fin 5) : P 45 c → P 69 c → False :=
  h.sep 45 69 (by decide) (by decide) c

theorem e252 {P} (h : Inputs P) (c : Fin 5) : P 46 c → P 60 c → False :=
  h.sep 46 60 (by decide) (by decide) c

theorem e253 {P} (h : Inputs P) (c : Fin 5) : P 46 c → P 70 c → False :=
  h.sep 46 70 (by decide) (by decide) c

theorem e254 {P} (h : Inputs P) (c : Fin 5) : P 47 c → P 57 c → False :=
  h.sep 47 57 (by decide) (by decide) c

theorem e255 {P} (h : Inputs P) (c : Fin 5) : P 47 c → P 58 c → False :=
  h.sep 47 58 (by decide) (by decide) c

theorem e256 {P} (h : Inputs P) (c : Fin 5) : P 47 c → P 61 c → False :=
  h.sep 47 61 (by decide) (by decide) c

theorem e257 {P} (h : Inputs P) (c : Fin 5) : P 47 c → P 62 c → False :=
  h.sep 47 62 (by decide) (by decide) c

theorem e258 {P} (h : Inputs P) (c : Fin 5) : P 47 c → P 63 c → False :=
  h.sep 47 63 (by decide) (by decide) c

theorem e259 {P} (h : Inputs P) (c : Fin 5) : P 47 c → P 64 c → False :=
  h.sep 47 64 (by decide) (by decide) c

theorem e260 {P} (h : Inputs P) (c : Fin 5) : P 48 c → P 63 c → False :=
  h.sep 48 63 (by decide) (by decide) c

theorem e261 {P} (h : Inputs P) (c : Fin 5) : P 48 c → P 75 c → False :=
  h.sep 48 75 (by decide) (by decide) c

theorem e262 {P} (h : Inputs P) (c : Fin 5) : P 49 c → P 50 c → False :=
  h.sep 49 50 (by decide) (by decide) c

theorem e263 {P} (h : Inputs P) (c : Fin 5) : P 49 c → P 60 c → False :=
  h.sep 49 60 (by decide) (by decide) c

theorem e264 {P} (h : Inputs P) (c : Fin 5) : P 49 c → P 63 c → False :=
  h.sep 49 63 (by decide) (by decide) c

theorem e265 {P} (h : Inputs P) (c : Fin 5) : P 49 c → P 65 c → False :=
  h.sep 49 65 (by decide) (by decide) c

theorem e266 {P} (h : Inputs P) (c : Fin 5) : P 49 c → P 73 c → False :=
  h.sep 49 73 (by decide) (by decide) c

theorem e267 {P} (h : Inputs P) (c : Fin 5) : P 49 c → P 76 c → False :=
  h.sep 49 76 (by decide) (by decide) c

theorem e268 {P} (h : Inputs P) (c : Fin 5) : P 50 c → P 60 c → False :=
  h.sep 50 60 (by decide) (by decide) c

theorem e269 {P} (h : Inputs P) (c : Fin 5) : P 50 c → P 64 c → False :=
  h.sep 50 64 (by decide) (by decide) c

theorem e270 {P} (h : Inputs P) (c : Fin 5) : P 50 c → P 66 c → False :=
  h.sep 50 66 (by decide) (by decide) c

theorem e271 {P} (h : Inputs P) (c : Fin 5) : P 50 c → P 74 c → False :=
  h.sep 50 74 (by decide) (by decide) c

theorem e272 {P} (h : Inputs P) (c : Fin 5) : P 50 c → P 77 c → False :=
  h.sep 50 77 (by decide) (by decide) c

theorem e273 {P} (h : Inputs P) (c : Fin 5) : P 51 c → P 64 c → False :=
  h.sep 51 64 (by decide) (by decide) c

theorem e274 {P} (h : Inputs P) (c : Fin 5) : P 51 c → P 78 c → False :=
  h.sep 51 78 (by decide) (by decide) c

theorem e275 {P} (h : Inputs P) (c : Fin 5) : P 52 c → P 53 c → False :=
  h.sep 52 53 (by decide) (by decide) c

theorem e276 {P} (h : Inputs P) (c : Fin 5) : P 52 c → P 65 c → False :=
  h.sep 52 65 (by decide) (by decide) c

theorem e277 {P} (h : Inputs P) (c : Fin 5) : P 53 c → P 67 c → False :=
  h.sep 53 67 (by decide) (by decide) c

theorem e278 {P} (h : Inputs P) (c : Fin 5) : P 54 c → P 55 c → False :=
  h.sep 54 55 (by decide) (by decide) c

theorem e279 {P} (h : Inputs P) (c : Fin 5) : P 54 c → P 68 c → False :=
  h.sep 54 68 (by decide) (by decide) c

theorem e280 {P} (h : Inputs P) (c : Fin 5) : P 55 c → P 66 c → False :=
  h.sep 55 66 (by decide) (by decide) c

theorem e281 {P} (h : Inputs P) (c : Fin 5) : P 56 c → P 69 c → False :=
  h.sep 56 69 (by decide) (by decide) c

theorem e282 {P} (h : Inputs P) (c : Fin 5) : P 56 c → P 75 c → False :=
  h.sep 56 75 (by decide) (by decide) c

theorem e283 {P} (h : Inputs P) (c : Fin 5) : P 57 c → P 58 c → False :=
  h.sep 57 58 (by decide) (by decide) c

theorem e284 {P} (h : Inputs P) (c : Fin 5) : P 57 c → P 68 c → False :=
  h.sep 57 68 (by decide) (by decide) c

theorem e285 {P} (h : Inputs P) (c : Fin 5) : P 57 c → P 70 c → False :=
  h.sep 57 70 (by decide) (by decide) c

theorem e286 {P} (h : Inputs P) (c : Fin 5) : P 57 c → P 76 c → False :=
  h.sep 57 76 (by decide) (by decide) c

theorem e287 {P} (h : Inputs P) (c : Fin 5) : P 57 c → P 79 c → False :=
  h.sep 57 79 (by decide) (by decide) c

theorem e288 {P} (h : Inputs P) (c : Fin 5) : P 58 c → P 67 c → False :=
  h.sep 58 67 (by decide) (by decide) c

theorem e289 {P} (h : Inputs P) (c : Fin 5) : P 58 c → P 69 c → False :=
  h.sep 58 69 (by decide) (by decide) c

theorem e290 {P} (h : Inputs P) (c : Fin 5) : P 58 c → P 77 c → False :=
  h.sep 58 77 (by decide) (by decide) c

theorem e291 {P} (h : Inputs P) (c : Fin 5) : P 58 c → P 80 c → False :=
  h.sep 58 80 (by decide) (by decide) c

theorem e292 {P} (h : Inputs P) (c : Fin 5) : P 59 c → P 70 c → False :=
  h.sep 59 70 (by decide) (by decide) c

theorem e293 {P} (h : Inputs P) (c : Fin 5) : P 59 c → P 78 c → False :=
  h.sep 59 78 (by decide) (by decide) c

theorem e294 {P} (h : Inputs P) (c : Fin 5) : P 60 c → P 69 c → False :=
  h.sep 60 69 (by decide) (by decide) c

theorem e295 {P} (h : Inputs P) (c : Fin 5) : P 60 c → P 70 c → False :=
  h.sep 60 70 (by decide) (by decide) c

theorem e296 {P} (h : Inputs P) (c : Fin 5) : P 60 c → P 71 c → False :=
  h.sep 60 71 (by decide) (by decide) c

theorem e297 {P} (h : Inputs P) (c : Fin 5) : P 60 c → P 72 c → False :=
  h.sep 60 72 (by decide) (by decide) c

theorem e298 {P} (h : Inputs P) (c : Fin 5) : P 61 c → P 67 c → False :=
  h.sep 61 67 (by decide) (by decide) c

theorem e299 {P} (h : Inputs P) (c : Fin 5) : P 61 c → P 74 c → False :=
  h.sep 61 74 (by decide) (by decide) c

theorem e300 {P} (h : Inputs P) (c : Fin 5) : P 61 c → P 81 c → False :=
  h.sep 61 81 (by decide) (by decide) c

theorem e301 {P} (h : Inputs P) (c : Fin 5) : P 62 c → P 68 c → False :=
  h.sep 62 68 (by decide) (by decide) c

theorem e302 {P} (h : Inputs P) (c : Fin 5) : P 62 c → P 73 c → False :=
  h.sep 62 73 (by decide) (by decide) c

theorem e303 {P} (h : Inputs P) (c : Fin 5) : P 62 c → P 82 c → False :=
  h.sep 62 82 (by decide) (by decide) c

theorem e304 {P} (h : Inputs P) (c : Fin 5) : P 63 c → P 73 c → False :=
  h.sep 63 73 (by decide) (by decide) c

theorem e305 {P} (h : Inputs P) (c : Fin 5) : P 63 c → P 83 c → False :=
  h.sep 63 83 (by decide) (by decide) c

theorem e306 {P} (h : Inputs P) (c : Fin 5) : P 64 c → P 74 c → False :=
  h.sep 64 74 (by decide) (by decide) c

theorem e307 {P} (h : Inputs P) (c : Fin 5) : P 64 c → P 84 c → False :=
  h.sep 64 84 (by decide) (by decide) c

theorem e308 {P} (h : Inputs P) (c : Fin 5) : P 65 c → P 71 c → False :=
  h.sep 65 71 (by decide) (by decide) c

theorem e309 {P} (h : Inputs P) (c : Fin 5) : P 65 c → P 76 c → False :=
  h.sep 65 76 (by decide) (by decide) c

theorem e310 {P} (h : Inputs P) (c : Fin 5) : P 66 c → P 72 c → False :=
  h.sep 66 72 (by decide) (by decide) c

theorem e311 {P} (h : Inputs P) (c : Fin 5) : P 66 c → P 77 c → False :=
  h.sep 66 77 (by decide) (by decide) c

theorem e312 {P} (h : Inputs P) (c : Fin 5) : P 67 c → P 77 c → False :=
  h.sep 67 77 (by decide) (by decide) c

theorem e313 {P} (h : Inputs P) (c : Fin 5) : P 68 c → P 76 c → False :=
  h.sep 68 76 (by decide) (by decide) c

theorem e314 {P} (h : Inputs P) (c : Fin 5) : P 69 c → P 80 c → False :=
  h.sep 69 80 (by decide) (by decide) c

theorem e315 {P} (h : Inputs P) (c : Fin 5) : P 69 c → P 85 c → False :=
  h.sep 69 85 (by decide) (by decide) c

theorem e316 {P} (h : Inputs P) (c : Fin 5) : P 70 c → P 79 c → False :=
  h.sep 70 79 (by decide) (by decide) c

theorem e317 {P} (h : Inputs P) (c : Fin 5) : P 70 c → P 86 c → False :=
  h.sep 70 86 (by decide) (by decide) c

theorem e318 {P} (h : Inputs P) (c : Fin 5) : P 71 c → P 79 c → False :=
  h.sep 71 79 (by decide) (by decide) c

theorem e319 {P} (h : Inputs P) (c : Fin 5) : P 71 c → P 87 c → False :=
  h.sep 71 87 (by decide) (by decide) c

theorem e320 {P} (h : Inputs P) (c : Fin 5) : P 72 c → P 80 c → False :=
  h.sep 72 80 (by decide) (by decide) c

theorem e321 {P} (h : Inputs P) (c : Fin 5) : P 72 c → P 88 c → False :=
  h.sep 72 88 (by decide) (by decide) c

theorem e322 {P} (h : Inputs P) (c : Fin 5) : P 73 c → P 74 c → False :=
  h.sep 73 74 (by decide) (by decide) c

theorem e323 {P} (h : Inputs P) (c : Fin 5) : P 73 c → P 82 c → False :=
  h.sep 73 82 (by decide) (by decide) c

theorem e324 {P} (h : Inputs P) (c : Fin 5) : P 74 c → P 81 c → False :=
  h.sep 74 81 (by decide) (by decide) c

theorem e325 {P} (h : Inputs P) (c : Fin 5) : P 75 c → P 83 c → False :=
  h.sep 75 83 (by decide) (by decide) c

theorem e326 {P} (h : Inputs P) (c : Fin 5) : P 75 c → P 85 c → False :=
  h.sep 75 85 (by decide) (by decide) c

theorem e327 {P} (h : Inputs P) (c : Fin 5) : P 76 c → P 83 c → False :=
  h.sep 76 83 (by decide) (by decide) c

theorem e328 {P} (h : Inputs P) (c : Fin 5) : P 76 c → P 86 c → False :=
  h.sep 76 86 (by decide) (by decide) c

theorem e329 {P} (h : Inputs P) (c : Fin 5) : P 77 c → P 84 c → False :=
  h.sep 77 84 (by decide) (by decide) c

theorem e330 {P} (h : Inputs P) (c : Fin 5) : P 77 c → P 85 c → False :=
  h.sep 77 85 (by decide) (by decide) c

theorem e331 {P} (h : Inputs P) (c : Fin 5) : P 78 c → P 84 c → False :=
  h.sep 78 84 (by decide) (by decide) c

theorem e332 {P} (h : Inputs P) (c : Fin 5) : P 78 c → P 86 c → False :=
  h.sep 78 86 (by decide) (by decide) c

theorem e333 {P} (h : Inputs P) (c : Fin 5) : P 79 c → P 80 c → False :=
  h.sep 79 80 (by decide) (by decide) c

theorem e334 {P} (h : Inputs P) (c : Fin 5) : P 79 c → P 87 c → False :=
  h.sep 79 87 (by decide) (by decide) c

theorem e335 {P} (h : Inputs P) (c : Fin 5) : P 80 c → P 88 c → False :=
  h.sep 80 88 (by decide) (by decide) c

theorem e336 {P} (h : Inputs P) (c : Fin 5) : P 81 c → P 87 c → False :=
  h.sep 81 87 (by decide) (by decide) c

theorem e337 {P} (h : Inputs P) (c : Fin 5) : P 82 c → P 88 c → False :=
  h.sep 82 88 (by decide) (by decide) c

theorem e338 {P} (h : Inputs P) (c : Fin 5) : P 83 c → P 89 c → False :=
  h.sep 83 89 (by decide) (by decide) c

theorem e339 {P} (h : Inputs P) (c : Fin 5) : P 84 c → P 89 c → False :=
  h.sep 84 89 (by decide) (by decide) c

theorem e340 {P} (h : Inputs P) (c : Fin 5) : P 85 c → P 89 c → False :=
  h.sep 85 89 (by decide) (by decide) c

theorem e341 {P} (h : Inputs P) (c : Fin 5) : P 86 c → P 89 c → False :=
  h.sep 86 89 (by decide) (by decide) c

end Erdos508.NoFive
