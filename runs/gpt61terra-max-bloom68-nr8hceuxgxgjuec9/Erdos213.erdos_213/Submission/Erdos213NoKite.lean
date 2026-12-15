import Submission.Erdos213SameOddPart
import Submission.Erdos213GaussianSplit

/-!
# Dyadic triangles forbid integral kites

A noncollinear triangle with all three edges in one positive two-adic
scale class has non-square Heron discriminant.  Conversely, two distinct
points equidistant from the ends of an integral edge force a square Heron
discriminant.  The global common-characteristic identity therefore makes
these two configurations incompatible, even when they are disjoint.
-/
namespace Erdos213NoKite
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap
  Erdos213EvenPowerBounds Erdos213PowerTriangle Erdos213PowerDiamondArithmetic
  Erdos213SameOddPart Erdos213GaussianSplit
open scoped EuclideanGeometry

/-- A triangle of distances `t*2^k` has non-square Heron discriminant. -/
theorem dyadic_triangle_heron_nonsquare {S : Set ℝ²} (h : DistanceIntegral S)
    (htri : NonTrilinear S) {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : ℤ) (ht : 0 < t) (k u v : ℕ)
    (habp : intDist a b = t*(2 : ℤ)^k)
    (hacp : intDist a c = t*(2 : ℤ)^u)
    (hbcp : intDist b c = t*(2 : ℤ)^v) :
    ¬ ∃ w : ℤ, heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = w^2 := by
  have h1 := int_triangle_strict h htri ha hb hc hab hac hbc
  have h2 := int_triangle_strict h htri ha hc hb hac hab hbc.symm
  have h3 := int_triangle_strict h htri hb hc ha hbc hab.symm hac.symm
  rw [intDist_symm c b,habp,hacp,hbcp] at h1
  rw [hacp,habp,hbcp] at h2
  rw [intDist_symm b a,hbcp,habp,hacp] at h3
  have h1' : (2 : ℤ)^k < (2 : ℤ)^u+(2 : ℤ)^v :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [h1])
  have h2' : (2 : ℤ)^u < (2 : ℤ)^k+(2 : ℤ)^v :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [h2])
  have h3' : (2 : ℤ)^v < (2 : ℤ)^k+(2 : ℤ)^u :=
    (Int.mul_lt_mul_left ht).mp (by nlinarith [h3])
  obtain ⟨m,j,hshape⟩ := two_power_triangle_shape k u v h1' h2' h3'
  rintro ⟨w,hw⟩
  rw [habp,hacp,hbcp,heron_mul_scale,hshape.heron] at hw
  let E : ℤ := (2 : ℤ)^j
  have hE : 1 ≤ E := by dsimp [E]; exact one_le_pow₀ (by norm_num)
  let q : ℤ := t^2*((2 : ℤ)^m)^2
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have he : ((2 : ℤ)^(j+1))^2 = 4*((2 : ℤ)^j)^2 := by rw [pow_succ]; ring
  rw [he] at hw
  have hsq : q^2*(4*E^2-1) = w^2 := by
    calc
      _ = t^4*(((2 : ℤ)^m)^4*(4*((2 : ℤ)^j)^2-1)) := by dsimp [q,E]; ring
      _ = w^2 := hw
  obtain ⟨z,hz⟩ := square_after_cancel_square_factor q _ w hq hsq
  exact four_square_minus_one_nonsquare E z hE hz

/-- The rank-two Gram determinant of an integral kite. -/
lemma kite_gram_factor (A R T V : ℤ) :
    reducedGram (A^2) (R^2) (T^2) (R^2) (T^2) (V^2) =
      -A^2*((R^2-T^2+V^2)^2-V^2*(4*R^2-A^2)) := by
  simp only [reducedGram]
  ring

/-- Two distinct equidistant vertices on an edge's perpendicular bisector
force a square Heron discriminant for the first triangle. -/
theorem kite_heron_square {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hciso : dist a c = dist b c) (hdiso : dist a d = dist b d) :
    ∃ w : ℤ, heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) = w^2 := by
  let A := intDist a b
  let R := intDist a c
  let T := intDist a d
  let V := intDist c d
  have hA : A ≠ 0 := by
    intro he
    have hr : (A : ℝ) = dist a b := intDist_cast h ha hb
    rw [he] at hr
    simp only [Int.cast_zero] at hr
    exact (ne_of_gt (dist_pos.mpr hab)) hr.symm
  have hV : V ≠ 0 := by
    intro he
    have hr : (V : ℝ) = dist c d := intDist_cast h hc hd
    rw [he] at hr
    simp only [Int.cast_zero] at hr
    exact (ne_of_gt (dist_pos.mpr hcd)) hr.symm
  have hr : intDist b c = R := by
    apply Int.cast_injective (α := ℝ)
    dsimp [R]
    rw [intDist_cast h hb hc,intDist_cast h ha hc]
    exact hciso.symm
  have ht : intDist b d = T := by
    apply Int.cast_injective (α := ℝ)
    dsimp [T]
    rw [intDist_cast h hb hd,intDist_cast h ha hd]
    exact hdiso.symm
  have hg := intDist_reducedGram h ha hb hc hd
  change reducedGram (A^2) (R^2) (T^2) (intDist b c^2)
    (intDist b d^2) (V^2) = 0 at hg
  rw [hr,ht,kite_gram_factor] at hg
  have hz := (mul_eq_zero.mp hg).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hA))
  have hsq : V^2*(4*R^2-A^2) = (R^2-T^2+V^2)^2 := by linarith
  obtain ⟨w,hw⟩ := square_after_cancel_square_factor V _ _ hV hsq
  refine ⟨A*w, ?_⟩
  change heronSq (A^2) (R^2) (intDist b c ^ 2) = (A*w)^2
  rw [hr]
  simp only [heronSq]
  nlinarith [hw]

/-- Every nondegenerate integral kite has characteristic one. -/
theorem kite_characteristic_one {S : Set ℝ²} (h : DistanceIntegral S)
    (htri : NonTrilinear S) {a b c d : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d)
    (hciso : dist a c = dist b c) (hdiso : dist a d = dist b d) :
    CharacteristicOne S := by
  obtain ⟨w,hw⟩ := kite_heron_square h ha hb hc hd hab hcd hciso hdiso
  have hposR := noncollinear_heron_positive a b c hab hac hbc
    (htri ha hb hc hab hbc hac)
  have hpos : (0 : ℤ) < heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) := by
    have hcast : (0 : ℝ) < (heronSq (intDist a b ^ 2) (intDist a c ^ 2)
        (intDist b c ^ 2) : ℤ) := by
      simp only [heronSq, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat, intDist_cast h ha hb, intDist_cast h ha hc,
        intDist_cast h hb hc]
      exact hposR
    exact_mod_cast hcast
  have hwne : w ≠ 0 := by intro he; rw [he] at hw; norm_num at hw; omega
  exact ⟨a,ha,b,hb,c,hc,w,hwne,hw⟩

/-- A dyadic triangle and an integral kite cannot coexist, even disjointly. -/
theorem dyadic_triangle_forbids_kite {S : Set ℝ²} (h : DistanceIntegral S)
    (htri : NonTrilinear S)
    {x y z a b c d : ℝ²}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t : ℤ) (ht : 0 < t) (k u v : ℕ)
    (hxyP : intDist x y = t*(2 : ℤ)^k)
    (hxzP : intDist x z = t*(2 : ℤ)^u)
    (hyzP : intDist y z = t*(2 : ℤ)^v)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d)
    (hciso : dist a c = dist b c) (hdiso : dist a d = dist b d) : False := by
  have hchar := kite_characteristic_one h htri ha hb hc hd hab hac hbc hcd hciso hdiso
  have hsq := characteristic_one_all_triangles h hchar hx hy hz
  exact dyadic_triangle_heron_nonsquare h htri hx hy hz hxy hxz hyz t ht k u v hxyP hxzP hyzP hsq

#print axioms dyadic_triangle_heron_nonsquare
#print axioms kite_heron_square
#print axioms kite_characteristic_one
#print axioms dyadic_triangle_forbids_kite
end Erdos213NoKite
