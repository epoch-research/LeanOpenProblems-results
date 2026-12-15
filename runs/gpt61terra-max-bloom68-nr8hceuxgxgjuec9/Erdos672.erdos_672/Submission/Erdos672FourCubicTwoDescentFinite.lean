import Mathlib

/-!
# A finite 2-adic squareclass computation for a possible genus-two descent

This file certifies only the finite residue and F₂ linear-algebra computations
used in an exploratory 2-descent.  It does not formalize that descent, a
Mordell--Weil rank bound, or the missing Erdős 672 statement.
-/
namespace Erdos672FourCubicTwoDescentFinite

/-- Multiplication before reducing coefficients in the first Eisenstein model
`π³ = 2 + 6π + 6π²`. -/
theorem first_cubic_multiplication_identity {R : Type*} [CommRing R]
    (p a b c d e f : R) (hp : p^3=2+6*p+6*p^2) :
    (a+b*p+c*p^2)*(d+e*p+f*p^2) =
      (a*d+2*(b*f+c*e)+12*c*f) +
      (a*e+b*d+6*(b*f+c*e)+38*c*f)*p +
      (a*f+c*d+b*e+6*(b*f+c*e)+42*c*f)*p^2 := by
  linear_combination (b*f+c*e+c*f*(p+6))*hp

/-- Multiplication in the model `π³ = 2`. -/
theorem second_cubic_multiplication_identity {R : Type*} [CommRing R]
    (p a b c d e f : R) (hp : p^3=2) :
    (a+b*p+c*p^2)*(d+e*p+f*p^2) =
      (a*d+2*(b*f+c*e)) +
      (a*e+b*d+2*c*f)*p + (a*f+c*d+b*e)*p^2 := by
  linear_combination (b*f+c*e+c*f*p)*hp

/-- The change of generator used in the first cubic field.  These are
polynomial identities; no number-field class or rank assertion is made. -/
theorem first_cubic_change_of_generator {R : Type*} [CommRing R]
    (p : R) (hp : p^3=2+6*p+6*p^2) :
    let a := 2+7*p-p^2
    a^3=18 ∧ a^2+3*a+6=3*p ∧
      6-a=p*(-19-11*p+2*p^2) := by
  dsimp
  constructor
  · linear_combination (-p^3+15*p^2-57*p+5)*hp
  constructor
  · linear_combination (p-8)*hp
  · linear_combination -2*hp

/-- Residues in the basis `1,π,π²`, modulo the lattice with coefficients
`(8,4,4)`.  This is the residue module modulo `π⁷` in a totally ramified
cubic extension of `ℚ₂`, for the Eisenstein models in the notes. -/
abbrev T := ℕ × ℕ × ℕ

def mul1 (x y : T) : T :=
  let (a,b,c) := x
  let (d,e,f) := y
  ((a*d+2*(b*f+c*e)+12*c*f)%8,
   (a*e+b*d+6*(b*f+c*e)+38*c*f)%4,
   (a*f+c*d+b*e+6*(b*f+c*e)+42*c*f)%4)

def mul2 (x y : T) : T :=
  let (a,b,c) := x
  let (d,e,f) := y
  ((a*d+2*(b*f+c*e))%8,
   (a*e+b*d+2*c*f)%4,
   (a*f+c*d+b*e)%4)

def sq1 (x : Fin 8) (y z : Fin 4) : T :=
  mul1 (x.val,y.val,z.val) (x.val,y.val,z.val)

def sq2 (x : Fin 8) (y z : Fin 4) : T :=
  mul2 (x.val,y.val,z.val) (x.val,y.val,z.val)

def squareList1 : List T := [(1,0,0),(1,0,1),(1,2,1),(5,2,0)]
def squareList2 : List T := [(1,0,0),(1,2,1),(1,2,2),(5,0,3)]

/-- Every unit square in the first finite residue ring appears in this list. -/
theorem unit_square_residues1 (x : Fin 8) (y z : Fin 4) (hx : x.val % 2 = 1) :
    sq1 x y z ∈ squareList1 := by
  revert x y z
  decide

/-- Every unit square in the second finite residue ring appears in this list. -/
theorem unit_square_residues2 (x : Fin 8) (y z : Fin 4) (hx : x.val % 2 = 1) :
    sq2 x y z ∈ squareList2 := by
  revert x y z
  decide

/-- Each listed first-ring class really is the square of a unit. -/
theorem first_square_list_is_exact (t : T) (ht : t ∈ squareList1) :
    ∃ x : Fin 8, ∃ y z : Fin 4, x.val % 2 = 1 ∧ sq1 x y z = t := by
  simp only [squareList1, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h <;> subst t
  · exact ⟨1,0,0,by decide,by decide⟩
  · exact ⟨1,1,1,by decide,by decide⟩
  · exact ⟨1,1,0,by decide,by decide⟩
  · exact ⟨1,0,1,by decide,by decide⟩

/-- Each listed second-ring class really is the square of a unit. -/
theorem second_square_list_is_exact (t : T) (ht : t ∈ squareList2) :
    ∃ x : Fin 8, ∃ y z : Fin 4, x.val % 2 = 1 ∧ sq2 x y z = t := by
  simp only [squareList2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h <;> subst t
  · exact ⟨1,0,0,by decide,by decide⟩
  · exact ⟨1,1,0,by decide,by decide⟩
  · exact ⟨1,0,1,by decide,by decide⟩
  · exact ⟨1,1,1,by decide,by decide⟩

private def one : T := (1,0,0)
private def globalUnit (i : Fin 4) : T := if i.val / 2 = 0 then one else (1,1,0)
private def p1 : T := (1,1,1)
private def p2 : T := (3,3,0)
private def q1 : T := (5,1,2)
private def q2 : T := (7,0,3)
private def correction1 : T := (1,3,3)

private def localUnit1 (j : Fin 4) : T :=
  let p := if j.val % 2 = 0 then one else p1
  let q := if j.val / 2 = 0 then one else q1
  mul1 p q

private def localUnit2 (j : Fin 4) : T :=
  let p := if j.val % 2 = 0 then one else p2
  let q := if j.val / 2 = 0 then one else q2
  mul2 p q

private def scalar (k : Fin 4) : T :=
  match k.val with
  | 0 => (1,0,0)
  | 1 => (7,0,0)
  | 2 => (5,0,0)
  | _ => (3,0,0)

/-- First normalized residue of a global class, a local class and a diagonal
`ℚ₂` unit squareclass. -/
def candidate1 (i j k : Fin 4) : T :=
  let x := mul1 (globalUnit i) (localUnit1 j)
  let x := if (i.val % 2 + j.val / 2) % 2 = 0 then x else mul1 x correction1
  mul1 x (scalar k)

/-- Second normalized residue. -/
def candidate2 (i j k : Fin 4) : T :=
  mul2 (mul2 (globalUnit i) (localUnit2 j)) (scalar k)

/-- The three norm-square parity constraints on the eight global unit
exponents. -/
def normConditions (a b c _d e f g h : ZMod 2) : Prop :=
  a+f=0 ∧ b+e=0 ∧ c+g+h=0

/-- The global norm kernel modulo the three diagonal classes is represented
by the two free bits `s,t`.  The remaining bits `i,j,k` encode the diagonal
classes of `2`, `3` and `-1`. -/
theorem global_kernel_quotient (a b c d e f g h : ZMod 2)
    (hn : normConditions a b c d e f g h) :
    ∃ s t i j k : ZMod 2,
      a=s+i ∧ b=t+j ∧ c=k ∧ d=i+j ∧ e=t+j ∧ f=s+i ∧ g=j+k ∧ h=j := by
  obtain ⟨haf,hbe,hcgh⟩ := hn
  have hadd (x : ZMod 2) : x+x=0 := by fin_cases x <;> decide
  have hf : f=a := by linear_combination haf - hadd a
  have he : e=b := by linear_combination hbe - hadd b
  have hg : g=h+c := by linear_combination hcgh - hadd c - hadd h
  refine ⟨a+d+h,b+h,d+h,h,c, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · calc
      a = a+(d+d)+(h+h) := by rw [hadd,hadd]; simp
      _ = a+d+h+(d+h) := by abel
  · calc
      b = b+(h+h) := by rw [hadd]; simp
      _ = b+h+h := by abel
  · calc
      d = d+(h+h) := by rw [hadd]; simp
      _ = d+h+h := by abel
  · rw [he]
    calc
      b = b+(h+h) := by rw [hadd]; simp
      _ = b+h+h := by abel
  · rw [hf]
    calc
      a = a+(d+d)+(h+h) := by rw [hadd,hadd]; simp
      _ = a+d+h+(d+h) := by abel
  · exact hg

/-- The complete finite local matching table.  Only classes 0 and 2 survive,
and each meets exactly one of the four displayed local classes. -/
theorem local_matching_table (i j k : Fin 4) :
    (candidate1 i j k ∈ squareList1 ∧ candidate2 i j k ∈ squareList2) ↔
      (i=0 ∧ j=0 ∧ k=0) ∨ (i=2 ∧ j=1 ∧ k=3) := by
  revert i j k
  decide

/-- Projecting the table gives two possible global classes. -/
theorem local_matching_projection (i : Fin 4) :
    (∃ j k : Fin 4,
      candidate1 i j k ∈ squareList1 ∧ candidate2 i j k ∈ squareList2) ↔
      i=0 ∨ i=2 := by
  constructor
  · rintro ⟨j,k,h⟩
    rcases (local_matching_table i j k).mp h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rintro (rfl | rfl)
    · exact ⟨0,0,(local_matching_table 0 0 0).mpr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
    · exact ⟨1,3,(local_matching_table 2 1 3).mpr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

#print axioms first_cubic_multiplication_identity
#print axioms second_cubic_multiplication_identity
#print axioms first_cubic_change_of_generator
#print axioms unit_square_residues1
#print axioms unit_square_residues2
#print axioms first_square_list_is_exact
#print axioms second_square_list_is_exact
#print axioms global_kernel_quotient
#print axioms local_matching_table
#print axioms local_matching_projection
end Erdos672FourCubicTwoDescentFinite
