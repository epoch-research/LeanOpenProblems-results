import Submission.Erdos213ParityResearch

/-!
# A parity obstruction for minimal-slack focal quadrilaterals

For any four planar points with integral distances of the form
`d,r,s,r+x,s+x,x+1`, the focal length is divisible by four and `r-s` is
 even. This is an absolute arithmetic restriction, but it is not an absolute
bound on the number of points. No position assumption is used.
-/

namespace Erdos213FocalParity
open EuclideanGeometry Erdos213ParityResearch
open scoped EuclideanGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The exact finite residue table follows from the planar Gram equation. -/
theorem minimal_slack_mod_eight : ∀ d r s x : ZMod 8,
    reducedGram (d^2) (r^2) ((r+x)^2) (s^2) ((s+x)^2) ((x+1)^2) = 0 →
      2*d=0 ∧ 4*(r-s)=0 := by decide

/-- Divisibility consequence over the integers, without a geometric wrapper. -/
theorem minimal_slack_integer (d r s x : ℤ)
    (hG : reducedGram (d^2) (r^2) ((r+x)^2) (s^2) ((s+x)^2) ((x+1)^2)=0) :
    (4 : ℤ) ∣ d ∧ (2 : ℤ) ∣ (r-s) := by
  have h8 : reducedGram ((d : ZMod 8)^2) ((r : ZMod 8)^2)
      (((r+x : ℤ) : ZMod 8)^2) ((s : ZMod 8)^2)
      (((s+x : ℤ) : ZMod 8)^2) (((x+1 : ℤ) : ZMod 8)^2) = 0 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 8)) hG
    simpa [reducedGram] using hh
  have h8' : reducedGram ((d : ZMod 8)^2) ((r : ZMod 8)^2)
      (((r : ZMod 8)+(x : ZMod 8))^2) ((s : ZMod 8)^2)
      (((s : ZMod 8)+(x : ZMod 8))^2) (((x : ZMod 8)+1)^2) = 0 := by
    simpa using h8
  obtain ⟨hd,hk⟩ := minimal_slack_mod_eight (d : ZMod 8) (r : ZMod 8)
    (s : ZMod 8) (x : ZMod 8) h8'
  have hd8 : (8 : ℤ) ∣ 2*d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (2*d) 8).mp
    simpa using hd
  have hk8 : (8 : ℤ) ∣ 4*(r-s) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (4*(r-s)) 8).mp
    simpa using hk
  obtain ⟨u,hu⟩ := hd8
  obtain ⟨v,hv⟩ := hk8
  constructor
  · refine ⟨u,?_⟩
    omega
  · refine ⟨v,?_⟩
    omega

/-- Actual Euclidean points: when both distance differences to the two foci
coincide and the ordered triangle slack is one, the edge and difference have
these divisibility properties. -/
theorem planar_minimal_slack_divisibility {S : Set ℝ²} (h : DistanceIntegral S)
    {a b p q : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (hdiff : intDist a p-intDist b p=intDist a q-intDist b q)
    (hgap : intDist p q=intDist a q-intDist a p+1) :
    (4 : ℤ) ∣ intDist a b ∧ (2 : ℤ) ∣ (intDist a p-intDist b p) := by
  have hG := intDist_reducedGram h ha hb hp hq
  let x : ℤ := intDist a q-intDist a p
  have h1 : intDist a q=intDist a p+x := by dsimp [x]; ring
  have h2 : intDist b q=intDist b p+x := by dsimp [x]; omega
  have h3 : intDist p q=x+1 := by simpa [x] using hgap
  rw [h1,h2,h3] at hG
  exact minimal_slack_integer (intDist a b) (intDist a p) (intDist b p) x hG

#print axioms minimal_slack_mod_eight
#print axioms minimal_slack_integer
#print axioms planar_minimal_slack_divisibility
end Erdos213FocalParity
