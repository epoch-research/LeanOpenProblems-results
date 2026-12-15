import Submission.Erdos213PowerDiamondArithmetic
import Submission.Erdos213IncircleConverse

/-!
# Five two-power edges force a circle

In a planar integral-distance configuration with no three collinear, four
distinct vertices spanning five power-of-two edges are necessarily concyclic.
This is uniform in all lengths and uses Pell rigidity rather than a bounded
search. In full general position the power-of-two distance graph is therefore
diamond-free.
-/
namespace Erdos213TwoPowerDiamond
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap
  Erdos213EvenPowerBounds Erdos213PowerTriangle Erdos213PowerDiamondArithmetic
  Erdos213Seven Erdos213IncircleConverse
open scoped EuclideanGeometry

set_option maxHeartbeats 0 in
/-- The Ptolemy polynomial is four times the squared incircle determinant. -/
theorem incircle_square_distance_identity (a b c d : ℝ²) :
    4*(realIncircle a b c d)^2 =
      4*((dist a b)^2*(dist c d)^2)*((dist a c)^2*(dist b d)^2) -
      ((dist a b)^2*(dist c d)^2+(dist a c)^2*(dist b d)^2-
        (dist a d)^2*(dist b c)^2)^2 := by
  simp only [dist_sq_coords,realIncircle,realD2]
  ring

/-- A zero Ptolemy polynomial yields a circle if the first triple is
noncollinear. -/
theorem cyclicPoly_zero_cospherical {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hnon : ¬ Collinear ℝ ({a,b,c} : Set ℝ²))
    (hpoly : cyclicPoly (intDist a b) (intDist a c) (intDist a d)
      (intDist b c) (intDist b d) (intDist c d) = 0) :
    Cospherical ({a,b,c,d} : Set ℝ²) := by
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) hpoly
  simp only [cyclicPoly,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    intDist_cast h ha hb,intDist_cast h ha hc,intDist_cast h ha hd,
    intDist_cast h hb hc,intDist_cast h hb hd,intDist_cast h hc hd,
    Int.cast_zero] at hreal
  have hid := incircle_square_distance_identity a b c d
  have hi : realIncircle a b c d = 0 := by nlinarith [sq_nonneg (realIncircle a b c d)]
  exact cospherical_of_incircle_zero a b c d (noncollinear_area_ne_zero a b c hnon) hi

/-- Any four noncollinear integral-distance points with five power-of-two
edges are concyclic.  No diameter or anchor bounds occur. -/
theorem five_two_power_edges_concyclic {S : Set ℝ²} (h : DistanceIntegral S)
    (htri : NonTrilinear S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k u v w x : ℕ)
    (habp : intDist a b = (2 : ℤ)^k)
    (hacp : intDist a c = (2 : ℤ)^u)
    (hbcp : intDist b c = (2 : ℤ)^v)
    (hadp : intDist a d = (2 : ℤ)^w)
    (hbdp : intDist b d = (2 : ℤ)^x) :
    Cospherical ({a,b,c,d} : Set ℝ²) := by
  have hABC1 := int_triangle_strict h htri ha hb hc hab hac hbc
  have hABC2 := int_triangle_strict h htri ha hc hb hac hab hbc.symm
  have hABC3 := int_triangle_strict h htri hb hc ha hbc hab.symm hac.symm
  rw [intDist_symm c b,habp,hacp,hbcp] at hABC1
  rw [hacp,habp,hbcp] at hABC2
  rw [intDist_symm b a,hbcp,habp,hacp] at hABC3
  obtain ⟨m,j,hC⟩ := two_power_triangle_shape k u v hABC1 hABC2 (by simpa [add_comm] using hABC3)
  have hC' : TwoPowerShape (intDist a b) (intDist a c) (intDist b c) m j := by
    simpa [habp,hacp,hbcp] using hC
  have hABD1 := int_triangle_strict h htri ha hb hd hab had hbd
  have hABD2 := int_triangle_strict h htri ha hd hb had hab hbd.symm
  have hABD3 := int_triangle_strict h htri hb hd ha hbd hab.symm had.symm
  rw [intDist_symm d b,habp,hadp,hbdp] at hABD1
  rw [hadp,habp,hbdp] at hABD2
  rw [intDist_symm b a,hbdp,habp,hadp] at hABD3
  obtain ⟨n,l,hD⟩ := two_power_triangle_shape k w x hABD1 hABD2 (by simpa [add_comm] using hABD3)
  have hD' : TwoPowerShape (intDist a b) (intDist a d) (intDist b d) n l := by
    simpa [habp,hadp,hbdp] using hD
  have hprod := heron_product_integer_square h ha hb hc ha hb hd
  have hgap := two_power_shapes_same_gap hC' hD' _ hprod
  subst l
  have hpos : 0 < intDist a b := by rw [habp]; positivity
  have hfpos : 0 < intDist c d := by
    have hh : (0 : ℝ) < (intDist c d : ℝ) := by
      rw [intDist_cast h hc hd]
      exact dist_pos.mpr hcd
    exact_mod_cast hh
  have hBC := int_triangle_strict h htri ha hc hd hac had hcd
  have hCB := int_triangle_strict h htri ha hd hc had hac hcd.symm
  have hDE := int_triangle_strict h htri hb hc hd hbc hbd hcd
  have hED := int_triangle_strict h htri hb hd hc hbd hbc hcd.symm
  rw [intDist_symm d c] at hBC hDE
  have hgram := intDist_reducedGram h ha hb hc hd
  have hpoly := equal_gap_diamond_cyclic (intDist a b) (intDist a c) (intDist a d)
    (intDist b c) (intDist b d) (intDist c d) m n j hpos hfpos hC' hD'
    hBC hCB hDE hED hgram
  exact cyclicPoly_zero_cospherical h ha hb hc hd (htri ha hb hc hab hbc hac) hpoly

#print axioms incircle_square_distance_identity
#print axioms cyclicPoly_zero_cospherical
#print axioms five_two_power_edges_concyclic
end Erdos213TwoPowerDiamond
