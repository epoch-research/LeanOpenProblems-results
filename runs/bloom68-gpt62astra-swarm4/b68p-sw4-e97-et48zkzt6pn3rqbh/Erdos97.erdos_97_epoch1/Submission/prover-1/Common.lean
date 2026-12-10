import FormalConjecturesUtil

noncomputable section
namespace E97Witness

abbrev Vec := Fin 49 → ℝ
abbrev Pt := ℝ × ℝ

def turn (a b : ℝ) (p : Pt) : Pt := (a*p.1-b*p.2, b*p.1+a*p.2)
def d2 (p q : Pt) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2
def flip (p : Pt) : Pt := (p.1,-p.2)

/-- k-th power of rotation by 6π/5, described algebraically. -/
def coeff (z : Vec) : ℕ → Pt
  | 0 => (1,0)
  | 1 => (-z 29, -z 30)
  | 2 => (z 29-1/2, 2*z 29*z 30)
  | 3 => (z 29-1/2, -(2*z 29*z 30))
  | _ => (-z 29, z 30)

/-- The 29 vertices before the five rotations: A, mirror A, B, mirror of B without its axis. -/
def base (z : Vec) : ℕ → Pt
  | 0 => (z 0,z 5)
  | 1 => (z 1,z 6)
  | 2 => (z 2,z 7)
  | 3 => (z 3,z 8)
  | 4 => (z 4,z 9)
  | 5 => (z 0,-z 5)
  | 6 => (z 1,-z 6)
  | 7 => (z 2,-z 7)
  | 8 => (z 3,-z 8)
  | 9 => (z 4,-z 9)
  | 10 => (z 10,0)
  | 11 => (z 11,z 20)
  | 12 => (z 12,z 21)
  | 13 => (z 13,z 22)
  | 14 => (z 14,z 23)
  | 15 => (z 15,z 24)
  | 16 => (z 16,z 25)
  | 17 => (z 17,z 26)
  | 18 => (z 18,z 27)
  | 19 => (z 19,z 28)
  | 20 => (z 11,-z 20)
  | 21 => (z 12,-z 21)
  | 22 => (z 13,-z 22)
  | 23 => (z 14,-z 23)
  | 24 => (z 15,-z 24)
  | 25 => (z 16,-z 25)
  | 26 => (z 17,-z 26)
  | 27 => (z 18,-z 27)
  | _ => (z 19,-z 28)

def site (z : Vec) (v : Fin 145) : Pt :=
  let w := coeff z (v.val / 29)
  turn w.1 w.2 (base z (v.val % 29))

def wx (z : Vec) (i : Fin 145) : ℝ := (site z i).1
def wy (z : Vec) (i : Fin 145) : ℝ := (site z i).2

/-- Equations required for the unit stars, phrased at the 29 base sites. -/
structure Geom (z : Vec) : Prop where
  hc : 4*(z 29)^2 - 2*z 29 - 1 = 0
  hs : (z 29)^2 + (z 30)^2 = 1
  e0 : d2 (base z 4) (base z 10) = 1
  e1 : d2 (base z 5) (base z 11) = 1
  e2 : d2 (base z 1) (base z 11) = 1
  e3 : d2 (base z 6) (base z 12) = 1
  e4 : d2 (base z 3) (base z 12) = 1
  e5 : d2 (base z 5) (base z 13) = 1
  e6 : d2 (base z 3) (base z 13) = 1
  e7 : d2 (base z 7) (base z 14) = 1
  e8 : d2 (base z 4) (base z 14) = 1
  e9 : d2 (base z 0) (base z 15) = 1
  e10 : d2 (base z 2) (base z 15) = 1
  e11 : d2 (base z 1) (base z 16) = 1
  e12 : d2 (base z 2) (base z 16) = 1
  e13 : d2 (base z 1) (base z 17) = 1
  e14 : d2 (base z 3) (base z 17) = 1
  e15 : d2 (base z 0) (base z 18) = 1
  e16 : d2 (base z 4) (base z 18) = 1
  e17 : d2 (base z 2) (base z 19) = 1
  e18 : d2 (base z 3) (base z 19) = 1
  e19 : d2 (base z 4) (base z 19) = 1
  e20 : d2 (base z 11) (turn (-z 29) (-z 30) (base z 10)) = 1
  e21 : d2 (base z 12) (turn (-z 29) (-z 30) (base z 11)) = 1
  e22 : d2 (base z 13) (turn (-z 29) (-z 30) (base z 12)) = 1
  e23 : d2 (base z 14) (turn (-z 29) (-z 30) (base z 13)) = 1
  e24 : d2 (base z 15) (turn (-z 29) (-z 30) (base z 14)) = 1
  e25 : d2 (base z 16) (turn (-z 29) (-z 30) (base z 15)) = 1
  e26 : d2 (base z 17) (turn (-z 29) (-z 30) (base z 16)) = 1
  e27 : d2 (base z 18) (turn (-z 29) (-z 30) (base z 17)) = 1
  e28 : d2 (base z 19) (turn (-z 29) (-z 30) (base z 18)) = 1

end E97Witness
