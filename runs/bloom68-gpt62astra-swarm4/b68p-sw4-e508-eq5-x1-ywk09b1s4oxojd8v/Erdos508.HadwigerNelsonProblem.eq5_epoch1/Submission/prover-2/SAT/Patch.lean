import FormalConjecturesUtil

/-!
# The 18-direction patch

The coordinates of `p` stand for
`(a + b√33 + i(c√3 + d√11))/12`. All tests used by the certificates are
integer tests. `SAT.Geometry` relates them to the complex plane.
-/

namespace SAT

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr, Inhabited

instance : Zero Quad := ⟨⟨0,0,0,0⟩⟩
instance : Add Quad := ⟨fun p q => ⟨p.a+q.a, p.b+q.b, p.c+q.c, p.d+q.d⟩⟩
instance : Sub Quad := ⟨fun p q => ⟨p.a-q.a, p.b-q.b, p.c-q.c, p.d-q.d⟩⟩

/-- Multiply by `(1+i√3)/2`. The halves are integral on the seed orbits. -/
def turn (p : Quad) : Quad :=
  ⟨(p.a-3*p.c)/2, (p.b-p.d)/2, (p.a+p.c)/2, (3*p.b+p.d)/2⟩

/-- Offsets `-h, 0, +h`, in that order. -/
def seed (s : Fin 3) : Quad := if s = 0 then ⟨0,2,-2,0⟩ else
  if s = 1 then ⟨12,0,0,0⟩ else ⟨0,2,2,0⟩

/-- Direction `j·60° + (s-1)h` in *local* coordinates. -/
def ring (s : Fin 3) (j : Fin 6) : Quad := (turn^[j.val]) (seed s)

def U : Finset Quad := (Finset.univ : Finset (Fin 3 × Fin 6)).image fun i => ring i.1 i.2

def V : Finset Quad := (U ∪ U.biUnion (fun p => U.image (fun q => p + q))).erase 0

theorem ring_mem_U (s j) : ring s j ∈ U := Finset.mem_image.mpr ⟨(s,j),Finset.mem_univ _,rfl⟩

theorem mem_V_iff {p : Quad} : p ∈ V ↔
    p ≠ 0 ∧ (p ∈ U ∨ ∃ q ∈ U, ∃ r ∈ U, q + r = p) := by
  simp [V, Finset.mem_biUnion, Finset.mem_image]

def normNum (p : Quad) : ℤ := p.a^2 + 33*p.b^2 + 3*p.c^2 + 11*p.d^2
def normRad (p : Quad) : ℤ := p.a*p.b + p.c*p.d

def IsUnit (p : Quad) : Prop := normNum p = 144 ∧ normRad p = 0
instance (p) : Decidable (IsUnit p) := inferInstanceAs (Decidable (_ ∧ _))

def det₃ (p q : Quad) : ℤ := p.a*q.c + 11*p.b*q.d - p.c*q.a - 11*p.d*q.b
def det₁₁ (p q : Quad) : ℤ := p.a*q.d + 3*p.b*q.c - p.d*q.a - 3*p.c*q.b

/-- Unit separation, with the two vectors linearly independent about the origin. -/
def Edge (p q : Quad) : Prop := IsUnit (p - q) ∧ ¬ (det₃ p q = 0 ∧ det₁₁ p q = 0)
instance (p q) : Decidable (Edge p q) := inferInstanceAs (Decidable (_ ∧ _))

abbrev Color := Fin 5
abbrev Labels := Quad → Color → Prop

def Covers (L : Labels) := ∀ p ∈ V, ∃ c, L p c
def Rich (L : Labels) := ∀ p ∈ U, ∃ c d, c ≠ d ∧ L p c ∧ L p d
def Separated (L : Labels) := ∀ p ∈ V, ∀ q ∈ V, Edge p q → ∀ c, L p c → ¬ L q c

/-- Copy `t` is turned through `(t+1)h`. Its slot is `k=t+s`. -/
def firstColor (m : Fin 7) (t : Fin 2) (s : Fin 3) (j : Fin 6) : Color :=
  if 4*(j.val%3) + (t.val+s.val) < m.val then 0 else 2

def Glued (L : Fin 2 → Labels) := ∀ (s : Fin 2) j c,
  L 0 (ring s.succ j) c ↔ L 1 (ring s.castSucc j) c

def Pattern (m : Fin 7) (L : Fin 2 → Labels) := ∀ t s j,
  let a := firstColor m t s j
  L t (ring s j) 4 ∨ (L t (ring s j) a ∧ L t (ring s j) (a+1))

end SAT
