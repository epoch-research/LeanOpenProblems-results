import Mathlib

/-!
# A kernel-checked finite arithmetic certificate for the length-five curve

We encode the quotient by `z^4+z+1` as four `ZMod 7` coordinates.  The
multiplication evaluation lemma is proved symbolically, and all 2,401
vectors are checked by kernel reduction (`decide`, not `native_decide`).
The point-count statements count encoded vectors, not yet rational points on
a smooth projective curve; the geometry remains external to these results.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos672FiniteVector

abbrev Vec := ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7

def mul (a b : Vec) : Vec := Id.run do
  let (a0,a1,a2,a3) := a
  let (b0,b1,b2,b3) := b
  let c0 := a0*b0
  let c1 := a0*b1+a1*b0
  let c2 := a0*b2+a1*b1+a2*b0
  let c3 := a0*b3+a1*b2+a2*b1+a3*b0
  let c4 := a1*b3+a2*b2+a3*b1
  let c5 := a2*b3+a3*b2
  let c6 := a3*b3
  return (c0-c4,c1-c4-c5,c2-c5-c6,c3-c6)

def addConst (x : Vec) (i : ℕ) : Vec := (x.1+i,x.2.1,x.2.2.1,x.2.2.2)
def zvec : Vec := (0,0,0,0)
def onevec : Vec := (1,0,0,0)
def f (t : Vec) : Vec :=
  mul (mul (mul (mul t (addConst t 1)) (addConst t 2)) (addConst t 3)) (addConst t 4)

def pow480 (x : Vec) : Vec :=
  let p2 := mul x x
  let p4 := mul p2 p2
  let p8 := mul p4 p4
  let p16 := mul p8 p8
  let p32 := mul p16 p16
  let p64 := mul p32 p32
  let p128 := mul p64 p64
  let p256 := mul p128 p128
  mul (mul (mul p32 p64) p128) p256

def zeroCount : ℕ := ((Finset.univ : Finset Vec).filter fun t => f t = zvec).card
def goodCount : ℕ := ((Finset.univ : Finset Vec).filter fun t => f t ≠ zvec ∧ pow480 (f t) = onevec).card


/-- Interpret a residue vector at a root of z^4+z+1 in any F7-algebra. -/
def veval {R : Type*} [CommRing R] [Algebra (ZMod 7) R] (z : R) (a : Vec) : R :=
  algebraMap (ZMod 7) R a.1 + algebraMap (ZMod 7) R a.2.1 * z +
    algebraMap (ZMod 7) R a.2.2.1*z^2 + algebraMap (ZMod 7) R a.2.2.2*z^3

/-- The implemented multiplication is polynomial multiplication reduced by
z^4=-z-1. -/
theorem veval_mul {R : Type*} [CommRing R] [Algebra (ZMod 7) R]
    (z : R) (hz : z^4+z+1=0) (a b : Vec) :
    veval z (mul a b) = veval z a * veval z b := by
  rcases a with ⟨a0,a1,a2,a3⟩
  rcases b with ⟨b0,b1,b2,b3⟩
  dsimp [veval,mul]
  simp only [map_sub,map_add,map_mul]
  linear_combination -((algebraMap (ZMod 7) R a1 * algebraMap (ZMod 7) R b3 +
      algebraMap (ZMod 7) R a2 * algebraMap (ZMod 7) R b2 +
      algebraMap (ZMod 7) R a3 * algebraMap (ZMod 7) R b1) +
    (algebraMap (ZMod 7) R a2 * algebraMap (ZMod 7) R b3 +
      algebraMap (ZMod 7) R a3 * algebraMap (ZMod 7) R b2)*z +
    algebraMap (ZMod 7) R a3 * algebraMap (ZMod 7) R b3 * z^2)*hz

theorem veval_addConst {R : Type*} [CommRing R] [Algebra (ZMod 7) R]
    (z : R) (a : Vec) (i : ℕ) : veval z (addConst a i) = veval z a+i := by
  rcases a with ⟨a0,a1,a2,a3⟩
  simp [veval,addConst,map_add]
  ring

theorem veval_f {R : Type*} [CommRing R] [Algebra (ZMod 7) R]
    (z : R) (hz : z^4+z+1=0) (t : Vec) :
    veval z (f t) = (veval z t)*(veval z t+1)*(veval z t+2)*(veval z t+3)*(veval z t+4) := by
  simp only [f, veval_mul z hz, veval_addConst, Nat.cast_ofNat, Nat.cast_one]

theorem veval_pow480 {R : Type*} [CommRing R] [Algebra (ZMod 7) R]
    (z : R) (hz : z^4+z+1=0) (t : Vec) :
    veval z (pow480 t) = (veval z t)^480 := by
  simp only [pow480, veval_mul z hz]
  ring

def pow5 (x : Vec) : Vec := mul (mul (mul (mul x x) x) x) x
theorem nonzero_fermat : ∀ a : Vec, a ≠ zvec → pow5 (pow480 a) = onevec := by decide

/-- There are exactly five vectors for which the five-factor polynomial is zero. -/
theorem zero_count : zeroCount=5 := by decide

/-- Exactly 596 vectors yield a nonzero value with 480th power equal to one. -/
theorem good_count : goodCount=596 := by decide

/-- The arithmetic part of the affine-plus-infinity count. -/
theorem arithmetic_total : zeroCount+5*goodCount+5=2990 := by
  rw [zero_count,good_count]

#print axioms veval_mul
#print axioms veval_addConst
#print axioms veval_f
#print axioms veval_pow480
#print axioms nonzero_fermat
#print axioms zero_count
#print axioms good_count
#print axioms arithmetic_total
end Erdos672FiniteVector
