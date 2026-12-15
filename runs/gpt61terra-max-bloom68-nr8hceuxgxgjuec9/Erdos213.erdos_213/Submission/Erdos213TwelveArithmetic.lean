import Submission.Erdos213FocalParity

/-!
# A finite residue obstruction at focal distance twelve

This certificate is used only after geometry bounds the two distances from
one peripheral point to the foci. It does not assert an absolute point bound.
-/
namespace Erdos213TwelveArithmetic
open Erdos213ParityResearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Reduced Gram expression for focal length twelve and triangle slack one. -/
def focalGram {R : Type*} [CommRing R] (r s x : R) : R :=
  reducedGram (12^2) (r^2) ((r+x)^2) (s^2) ((s+x)^2) ((x+1)^2)

/-- The bounded focal-distance pairs are ruled out by one of seven small
moduli. Each disjunct asserts nonexistence for *all* residues of the third
integer parameter, not a bounded search in that parameter. -/
theorem bounded_residue_cover : ∀ r s : Fin 25,
    12 ≤ r.val → 12 ≤ s.val → r.val+s.val < 37 →
    (∀ x : ZMod 8, focalGram (r.val : ZMod 8) (s.val : ZMod 8) x ≠ 0) ∨
    (∀ x : ZMod 32, focalGram (r.val : ZMod 32) (s.val : ZMod 32) x ≠ 0) ∨
    (∀ x : ZMod 3, focalGram (r.val : ZMod 3) (s.val : ZMod 3) x ≠ 0) ∨
    (∀ x : ZMod 5, focalGram (r.val : ZMod 5) (s.val : ZMod 5) x ≠ 0) ∨
    (∀ x : ZMod 7, focalGram (r.val : ZMod 7) (s.val : ZMod 7) x ≠ 0) ∨
    (∀ x : ZMod 11, focalGram (r.val : ZMod 11) (s.val : ZMod 11) x ≠ 0) ∨
    (∀ x : ZMod 13, focalGram (r.val : ZMod 13) (s.val : ZMod 13) x ≠ 0) := by decide

/-- Any integer root would induce a root modulo every positive modulus. -/
theorem integer_root_mod (m r s : ℕ) (x : ℤ)
    (h : focalGram (r : ℤ) (s : ℤ) x=0) :
    focalGram (r : ZMod m) (s : ZMod m) (x : ZMod m)=0 := by
  have hh := congrArg (fun z : ℤ => (z : ZMod m)) h
  simp only [focalGram,reducedGram] at hh ⊢
  push_cast at hh
  convert hh using 1 <;> ring

/-- No integral root exists for any of the geometrically relevant pairs. -/
theorem twelve_gap_one_incompatible (r s : ℕ) (x : ℤ)
    (hr : 12 ≤ r) (hs : 12 ≤ s) (hsum : r+s < 37)
    (h : focalGram (r : ℤ) (s : ℤ) x=0) : False := by
  let R : Fin 25 := ⟨r,by omega⟩
  let S : Fin 25 := ⟨s,by omega⟩
  have hc := bounded_residue_cover R S hr hs hsum
  rcases hc with h8 | h32 | h3 | h5 | h7 | h11 | h13
  · exact (h8 (x : ZMod 8)) (integer_root_mod 8 r s x h)
  · exact (h32 (x : ZMod 32)) (integer_root_mod 32 r s x h)
  · exact (h3 (x : ZMod 3)) (integer_root_mod 3 r s x h)
  · exact (h5 (x : ZMod 5)) (integer_root_mod 5 r s x h)
  · exact (h7 (x : ZMod 7)) (integer_root_mod 7 r s x h)
  · exact (h11 (x : ZMod 11)) (integer_root_mod 11 r s x h)
  · exact (h13 (x : ZMod 13)) (integer_root_mod 13 r s x h)

#print axioms bounded_residue_cover
#print axioms integer_root_mod
#print axioms twelve_gap_one_incompatible
end Erdos213TwelveArithmetic
