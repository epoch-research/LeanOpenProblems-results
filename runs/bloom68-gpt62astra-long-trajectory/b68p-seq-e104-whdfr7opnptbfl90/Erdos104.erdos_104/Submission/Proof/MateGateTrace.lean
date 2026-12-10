import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! Three formal square roots, with a trace identity valid even at a zero
radicand or a dependent square class. No field extension or division here. -/
namespace MateGate.Rad
noncomputable section
open Finset QuadraticAlgebra
open scoped Classical
abbrev Sign := Bool × Bool × Bool
def idSign : Sign := (false,false,false)
def bit (s : Sign) : Fin 3 → Bool := ![s.1,s.2.1,s.2.2]
def flip {R : Type*} [Neg R] (b : Bool) (x : R) := if b then -x else x
@[simp] theorem flip_twice {R : Type*} [InvolutiveNeg R] (b : Bool) (x : R) : flip b (flip b x) = x := by cases b <;> simp [flip]
@[simp] theorem bit_id (i : Fin 3) : bit idSign i=false := by fin_cases i <;> rfl

variable {R : Type*} [CommRing R]
abbrev Quad (a : R) := QuadraticAlgebra R a 0
abbrev inc (a : R) := algebraMap R (Quad a)

def spec (f : R →+* ℝ) {a : R} (t : ℝ) (h : t^2=f a) : Quad a →+* ℝ where
  toFun z := f z.re + f z.im*t
  map_zero' := by simp
  map_one' := by simp [re_one,im_one]
  map_add' z w := by simp; ring
  map_mul' z w := by simp; rw [← h]; ring

@[simp] theorem spec_inc (f : R →+* ℝ) {a : R} (t : ℝ) (h : t^2=f a) (x : R) :
    spec f t h (inc a x)=f x := by simp [spec,algebraMap_eq]
@[simp] theorem spec_omega (f : R →+* ℝ) {a : R} (t : ℝ) (h : t^2=f a) :
    spec f t h omega=t := by simp [spec]

variable (d : Fin 3 → R)
abbrev A := Quad (d 0)
abbrev B := Quad (inc (d 0) (d 1))
abbrev baseB : R →+* B d := (inc (inc (d 0) (d 1))).comp (inc (d 0))
abbrev Tower := Quad (baseB d (d 2))
abbrev base : R →+* Tower d := (inc (baseB d (d 2))).comp (baseB d)
def roots : Fin 3 → Tower d := ![inc _ (inc _ omega),inc _ omega,omega]
def trace8 (z : Tower d) : R := 8*z.re.re.re

variable (f : R →+* ℝ) (t : Fin 3 → ℝ) (h : ∀ i, t i^2=f (d i))
def readA (s : Sign) : A d →+* ℝ := spec f (flip s.1 (t 0)) (by cases s.1 <;> simp [flip,h])
def readB (s : Sign) : B d →+* ℝ := spec (readA d f t h s) (flip s.2.1 (t 1)) (by
  cases s.2.1 <;> simp [flip,readA,h])
def read (s : Sign) : Tower d →+* ℝ := spec (readB d f t h s) (flip s.2.2 (t 2)) (by
  cases s.2.2 <;> simp [flip,readB,readA,h])
@[simp] theorem read_base (s : Sign) (x : R) : read d f t h s (base d x) = f x := by simp [read,readB,readA]
@[simp] theorem read_roots (s : Sign) (i : Fin 3) : read d f t h s (roots d i) = flip (bit s i) (t i) := by
  fin_cases i <;> simp [roots,bit,read,readB,readA]

/-- Literal sign sum. In particular `trace8` returns an element of the
original coefficient ring, even if that ring is a polynomial ring over ℚ. -/
theorem read_trace (z : Tower d) : f (trace8 d z) = ∑ s : Sign, read d f t h s z := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,read,readB,readA,spec,RingHom.coe_mk,MonoidHom.coe_mk,
    OneHom.coe_mk,flip,if_true,if_false,Bool.false_eq_true,trace8,map_mul,map_ofNat]; ring
end
end MateGate.Rad
