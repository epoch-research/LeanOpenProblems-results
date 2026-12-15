import Submission.Erdos213TwoPowerDiamond

/-!
# Five distances with the same odd part force a circle

The power-of-two diamond theorem is scale invariant: the five edges may
be a common positive integer times powers of two, even though the sixth edge
need not be divisible by that integer.  This implies every fixed-odd-part
distance graph is diamond-free in Erdős general position.
-/
namespace Erdos213SameOddPart
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap
  Erdos213EvenPowerBounds Erdos213PowerTriangle Erdos213PowerDiamondArithmetic
  Erdos213TwoPowerDiamond
open scoped EuclideanGeometry

lemma heron_mul_scale (t a b c : ℤ) :
    heronSq ((t*a)^2) ((t*b)^2) ((t*c)^2) =
      t^4*heronSq (a^2) (b^2) (c^2) := by
  simp only [heronSq]
  ring

lemma TwoPowerShape.scaled_base_cases (t a b c : ℤ) (m j : ℕ)
    (h : TwoPowerShape a b c m j) :
    (t*b=(t*a)*(2 : ℤ)^j ∧ t*c=(t*a)*(2 : ℤ)^j) ∨
    (t*a=(t*b)*(2 : ℤ)^j ∧ t*c=t*a) ∨
    (t*a=(t*c)*(2 : ℤ)^j ∧ t*b=t*a) := by
  rcases h.base_cases with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · left; constructor <;> simp only [h1,h2] <;> ring
  · right; left; constructor <;> simp only [h1,h2] <;> ring
  · right; right; constructor <;> simp only [h1,h2] <;> ring

/-- Five edges `t*2^k` with the same positive factor force concyclicity;
the sixth distance is an arbitrary integer and need not be a multiple of t. -/
theorem five_common_two_scale_edges_concyclic {S : Set ℝ²} (h : DistanceIntegral S)
    (htri : NonTrilinear S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (t : ℤ) (ht : 0 < t) (k u v w x : ℕ)
    (habp : intDist a b = t*(2 : ℤ)^k)
    (hacp : intDist a c = t*(2 : ℤ)^u)
    (hbcp : intDist b c = t*(2 : ℤ)^v)
    (hadp : intDist a d = t*(2 : ℤ)^w)
    (hbdp : intDist b d = t*(2 : ℤ)^x) :
    Cospherical ({a,b,c,d} : Set ℝ²) := by
  have hABC1 := int_triangle_strict h htri ha hb hc hab hac hbc
  have hABC2 := int_triangle_strict h htri ha hc hb hac hab hbc.symm
  have hABC3 := int_triangle_strict h htri hb hc ha hbc hab.symm hac.symm
  rw [intDist_symm c b,habp,hacp,hbcp] at hABC1
  rw [hacp,habp,hbcp] at hABC2
  rw [intDist_symm b a,hbcp,habp,hacp] at hABC3
  have hABC1' : (2 : ℤ)^k < (2 : ℤ)^u+(2 : ℤ)^v :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [hABC1])
  have hABC2' : (2 : ℤ)^u < (2 : ℤ)^k+(2 : ℤ)^v :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [hABC2])
  have hABC3' : (2 : ℤ)^v < (2 : ℤ)^k+(2 : ℤ)^u :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [hABC3])
  obtain ⟨m,j,hC⟩ := two_power_triangle_shape k u v hABC1' hABC2' hABC3'
  have hABD1 := int_triangle_strict h htri ha hb hd hab had hbd
  have hABD2 := int_triangle_strict h htri ha hd hb had hab hbd.symm
  have hABD3 := int_triangle_strict h htri hb hd ha hbd hab.symm had.symm
  rw [intDist_symm d b,habp,hadp,hbdp] at hABD1
  rw [hadp,habp,hbdp] at hABD2
  rw [intDist_symm b a,hbdp,habp,hadp] at hABD3
  have hABD1' : (2 : ℤ)^k < (2 : ℤ)^w+(2 : ℤ)^x :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [hABD1])
  have hABD2' : (2 : ℤ)^w < (2 : ℤ)^k+(2 : ℤ)^x :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [hABD2])
  have hABD3' : (2 : ℤ)^x < (2 : ℤ)^k+(2 : ℤ)^w :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [hABD3])
  obtain ⟨n,l,hD⟩ := two_power_triangle_shape k w x hABD1' hABD2' hABD3'
  have hprod := heron_product_integer_square h ha hb hc ha hb hd
  rw [habp,hacp,hbcp,hadp,hbdp,heron_mul_scale,heron_mul_scale] at hprod
  have hprod' : (t^4)^2 *
      (heronSq (((2 : ℤ)^k)^2) (((2 : ℤ)^u)^2) (((2 : ℤ)^v)^2) *
       heronSq (((2 : ℤ)^k)^2) (((2 : ℤ)^w)^2) (((2 : ℤ)^x)^2)) =
      (polarInt a b a b * polarInt a c a d - polarInt a b a d * polarInt a c a b)^2 := by
    calc
      _ = (t^4*heronSq (((2 : ℤ)^k)^2) (((2 : ℤ)^u)^2) (((2 : ℤ)^v)^2)) *
          (t^4*heronSq (((2 : ℤ)^k)^2) (((2 : ℤ)^w)^2) (((2 : ℤ)^x)^2)) := by ring
      _ = _ := hprod
  obtain ⟨q,hq⟩ := square_after_cancel_square_factor (t^4) _ _ (by positivity) hprod'
  have hgap := two_power_shapes_same_gap hC hD q hq
  subst l
  have hCrel := TwoPowerShape.scaled_base_cases t (2^k) (2^u) (2^v) m j hC
  have hDrel := TwoPowerShape.scaled_base_cases t (2^k) (2^w) (2^x) n j hD
  rw [←habp,←hacp,←hbcp] at hCrel
  rw [←habp,←hadp,←hbdp] at hDrel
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
  have hpoly := relative_gap_diamond_cyclic (intDist a b) (intDist a c) (intDist a d)
    (intDist b c) (intDist b d) (intDist c d) j hpos hfpos hCrel hDrel
    hBC hCB hDE hED hgram
  exact cyclicPoly_zero_cospherical h ha hb hc hd (htri ha hb hc hab hbc hac) hpoly

#print axioms heron_mul_scale
#print axioms TwoPowerShape.scaled_base_cases
#print axioms five_common_two_scale_edges_concyclic
end Erdos213SameOddPart
