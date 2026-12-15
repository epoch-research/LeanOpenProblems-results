import Submission.Erdos213EightEdge

/-!
# Odd focal edges and the perpendicular bisector

The perpendicular-bisector class contains at most one point for every odd
focal length, regardless of its magnitude or the shortest-edge assumption.
-/
namespace Erdos213MidlineParity
open EuclideanGeometry Erdos213ParityResearch Erdos213LacunaryGeometry
  Erdos213ThinStrips Erdos213ShortestEdgeBound Erdos213EightEdge
open scoped EuclideanGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Two distinct equidistant points with integral mutual distance cannot
lie on the focal midline when the focal distance is odd. -/
theorem odd_midline_cannot_two (d r s c : ℕ) (y z : ℝ)
    (hdodd : Odd d)
    (hy : 4*y^2=4*(r : ℝ)^2-(d : ℝ)^2)
    (hz : 4*z^2=4*(s : ℝ)^2-(d : ℝ)^2)
    (hc : (c : ℝ)^2=(z-y)^2) (hcpos : 0 < c) : False := by
  have hd2le : d^2 ≤ 4*r^2 := by
    have hh : (d : ℝ)^2 ≤ 4*(r : ℝ)^2 := by nlinarith [sq_nonneg y]
    exact_mod_cast hh
  let N : ℕ := 4*r^2-d^2
  have hNR : (N : ℝ)=4*(r : ℝ)^2-(d : ℝ)^2 := by
    dsimp [N]
    rw [Nat.cast_sub hd2le]
    push_cast
    ring
  let Q : ℚ := ((s : ℚ)^2-(r : ℚ)^2-(c : ℚ)^2)/(c : ℚ)
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcpos)
  have hlin : (s : ℝ)^2-(r : ℝ)^2-(c : ℝ)^2 = 2*y*(z-y) := by
    nlinarith only [hy,hz,hc]
  have hQR : (Q : ℝ)=((s : ℝ)^2-(r : ℝ)^2-(c : ℝ)^2)/(c : ℝ) := by
    simp [Q]
  have hQR2 : (Q : ℝ)^2=4*y^2 := by
    rw [hQR,hlin]
    calc
      _ = (2*y)^2*(z-y)^2/(c : ℝ)^2 := by ring
      _ = (2*y)^2 := by rw [←hc]; field_simp
      _ = 4*y^2 := by ring
  have hQrR : (Q : ℝ)^2=(N : ℝ) := by rw [hNR]; linarith [hQR2,hy]
  have hQr : Q^2=(N : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    simpa using hQrR
  have hNsquare : IsSquare N := (Rat.isSquare_natCast_iff).mp
    ((isSquare_iff_exists_sq (N : ℚ)).mpr ⟨Q,hQr.symm⟩)
  obtain ⟨k,hk⟩ := (isSquare_iff_exists_sq N).mp hNsquare
  have hkR : (N : ℝ)=(k : ℝ)^2 := by exact_mod_cast hk
  have hsR : (k : ℝ)^2+(d : ℝ)^2=4*(r : ℝ)^2 := by linarith [hNR,hkR]
  have hsN : k^2+d^2=4*r^2 := by exact_mod_cast hsR
  have hs4 := congrArg (fun z : ℕ => (z : ZMod 4)) hsN
  have hdoddZ : Odd (d : ℤ) := by exact_mod_cast hdodd
  have hd4 : (d : ZMod 4)^2=1 := by
    have hh := (square_mod4_eq_one_iff_odd (d : ℤ)).mpr hdoddZ
    simpa using hh
  have hfour : (4 : ZMod 4)=0 := by decide
  push_cast at hs4
  rw [hfour,zero_mul] at hs4
  rcases square_mod4 (k : ZMod 4) with hk4 | hk4
  · have hh : (1 : ZMod 4)=0 := by simpa [hd4,hk4] using hs4
    exact (by decide : (1 : ZMod 4) ≠ 0) hh
  · have hh : (2 : ZMod 4)=0 := by norm_num [hd4,hk4] at hs4; exact hs4
    exact (by decide : (2 : ZMod 4) ≠ 0) hh

#print axioms odd_midline_cannot_two
end Erdos213MidlineParity
