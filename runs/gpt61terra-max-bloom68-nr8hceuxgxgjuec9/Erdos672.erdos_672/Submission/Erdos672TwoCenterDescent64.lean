import Submission.Erdos672TwoCenterDescent
/-!
# Primitive quartic obstruction modulo 64

This file kernel-checks the combined parity and square-residue table used
for the original curve's signed squareclasses divisible by 3. It does not
establish a global elliptic point classification.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Erdos672TwoCenterCurve
namespace Erdos672TwoCenterDescent64

def sq64 : Finset (ZMod 64) := {0,1,4,9,16,17,25,33,36,41,49,57}

theorem sq_mem (w : ZMod 64) : w^2 ∈ sq64 := by
  have h : ∀ w : ZMod 64, w^2 ∈ sq64 := by decide
  exact h w

theorem forbidden (u v : ZMod 64) (hp : u.val%2=1 ∨ v.val%2=1) :
    (3*u^4+130*u^2*v^2+1323*v^4) ∉ sq64 ∧
    (-3*u^4+130*u^2*v^2-1323*v^4) ∉ sq64 ∧
    (21*u^4+130*u^2*v^2+189*v^4) ∉ sq64 ∧
    (-21*u^4+130*u^2*v^2-189*v^4) ∉ sq64 := by
  have h : ∀ u v : ZMod 64, u.val%2=1 ∨ v.val%2=1 →
    (3*u^4+130*u^2*v^2+1323*v^4) ∉ sq64 ∧
    (-3*u^4+130*u^2*v^2-1323*v^4) ∉ sq64 ∧
    (21*u^4+130*u^2*v^2+189*v^4) ∉ sq64 ∧
    (-21*u^4+130*u^2*v^2-189*v^4) ∉ sq64 := by decide
  exact h u v hp

lemma parity_cast (u : ℤ) :
    (((u : ZMod 64).val % 2 : ℕ) : ℤ) = u % 2 := by
  rw [Int.natCast_mod, ZMod.val_intCast]
  norm_num [Int.emod_emod_of_dvd]

lemma odd_at64 (u v : ℤ) (hc : IsCoprime u v) :
    (u : ZMod 64).val % 2 = 1 ∨ (v : ZMod 64).val % 2 = 1 := by
  have hcop : IsCoprime (u : ZMod 2) (v : ZMod 2) := by
    simpa using hc.map (Int.castRingHom (ZMod 2))
  by_contra h
  push_neg at h
  have hu64 : (u : ZMod 64).val % 2 = 0 := by omega
  have hv64 : (v : ZMod 64).val % 2 = 0 := by omega
  have hu : u % 2 = 0 := by have hh := parity_cast u; rw [hu64] at hh; simpa using hh.symm
  have hv : v % 2 = 0 := by have hh := parity_cast v; rw [hv64] at hh; simpa using hh.symm
  have hu2 : (u : ZMod 2) = 0 := by
    apply (ZMod.intCast_eq_intCast_iff u 0 2).mpr
    simpa [Int.ModEq] using hu
  have hv2 : (v : ZMod 2) = 0 := by
    apply (ZMod.intCast_eq_intCast_iff v 0 2).mpr
    simpa [Int.ModEq] using hv
  rw [hu2,hv2] at hcop
  norm_num [isCoprime_zero_right] at hcop

#print axioms sq_mem
#print axioms forbidden
#print axioms parity_cast
#print axioms odd_at64
end Erdos672TwoCenterDescent64
