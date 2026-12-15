import Submission.GeometryWork
import Submission.ConvexFour

/-!
# Algebra behind the three-centre obstruction

The final theorem below is the scalar core of a geometric obstruction.  It
is completely independent of the admitted declarations in `Spec.lean`.
-/

open EuclideanGeometry
open scoped EuclideanGeometry InnerProductSpace

namespace Erdos97.Portable.ThreeCentres

/-- Algebraic impossibility underlying the three-circumcentre obstruction.
`A,C,D` are inner products of two adjacent vertex vectors, `B` the square of
an opposite vector, and `l,m` its positive coefficients. `s,t` express two
strict crossings of perpendicular bisectors. -/
theorem scalar_obstruction {l m s t A C D B : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hst : 1 < l + m)
    (hs : 0 < s) (ht : 0 < t)
    (huv : 0 < A + C - 2 * D) (hBpos : 0 < B)
    (hB : B = l^2 * A + 2*l*m*D + m^2*C)
    (hp : B = l*A + m*D - s*m*(C-D))
    (hr : B = l*D + m*C - t*l*(A-D)) : False := by
  let c₁ := l * (1 + t)
  let c₂ := m * (1 + s)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hrel : c₁ * (A-D) = c₂ * (C-D) := by
    dsimp [c₁, c₂]
    nlinarith [hp, hr]
  have hu : 0 < A-D := by
    have hsum : 0 < (A-D) + (C-D) := by linarith
    have hprod : 0 < c₂ * ((A-D) + (C-D)) := mul_pos hc₂ hsum
    have hid : (c₁+c₂)*(A-D) = c₂*((A-D)+(C-D)) := by
      calc
        _ = c₁*(A-D)+c₂*(A-D) := by ring
        _ = c₂*(C-D)+c₂*(A-D) := by rw [hrel]
        _ = _ := by ring
    by_contra hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt (add_pos hc₁ hc₂)) (le_of_not_gt hn)
    rw [hid] at hnonpos
    linarith
  have hv : 0 < C-D := by
    have hsum : 0 < (A-D) + (C-D) := by linarith
    have hprod : 0 < c₁ * ((A-D) + (C-D)) := mul_pos hc₁ hsum
    have hid : (c₁+c₂)*(C-D) = c₁*((A-D)+(C-D)) := by
      calc
        _ = c₁*(C-D)+c₂*(C-D) := by ring
        _ = c₁*(C-D)+c₁*(A-D) := by rw [← hrel]
        _ = _ := by ring
    by_contra hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt (add_pos hc₁ hc₂)) (le_of_not_gt hn)
    rw [hid] at hnonpos
    linarith
  have hf : B-(l*A+m*D) < 0 := by
    have hpos := mul_pos (mul_pos hs hm) hv
    nlinarith [hp]
  have hg : B-(l*D+m*C) < 0 := by
    have hpos := mul_pos (mul_pos ht hl) hu
    nlinarith [hr]
  have hneg : l*(B-(l*A+m*D)) + m*(B-(l*D+m*C)) < 0 :=
    add_neg (mul_neg_of_pos_of_neg hl hf) (mul_neg_of_pos_of_neg hm hg)
  have hpos : 0 < (l+m-1)*B := mul_pos (by linarith) hBpos
  have hid : l*(B-(l*A+m*D)) + m*(B-(l*D+m*C)) = (l+m-1)*B := by
    rw [hB]
    ring
  rw [hid] at hneg
  linarith

/-- Squared equidistance to `0` and `x` gives the usual linear inner-product
identity. -/
lemma equidistant_zero_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p x : V} (h : dist p x = dist p 0) :
    2 * ⟪p, x⟫_ℝ = ⟪x, x⟫_ℝ := by
  have hn : ‖p-x‖ = ‖p‖ := by simpa only [dist_eq_norm, sub_zero] using h
  have hsq := norm_sub_sq_real p x
  rw [hn, ← real_inner_self_eq_norm_sq p, ← real_inner_self_eq_norm_sq x] at hsq
  nlinarith

/-- A coordinate-free version of the three-centre contradiction.  The target
`w` is past the segment `u v` in the positive cone from the origin. The
centre `p` and `q` lie on opposite sides of midpoint `0u`, and `r` and `q`
lie on opposite sides of midpoint `0v`. -/
theorem vector_obstruction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v w p q r : V} {l m s t : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hst : 1 < l+m) (hs : 0 < s) (ht : 0 < t)
    (huv : u ≠ v) (hw : w ≠ 0)
    (hw_eq : w = l • u + m • v)
    (hp_eq : p = ((1+s)/2) • u - s • q)
    (hr_eq : r = ((1+t)/2) • v - t • q)
    (hqu : dist q u = dist q 0) (hqv : dist q v = dist q 0)
    (hpw : dist p w = dist p 0) (hrw : dist r w = dist r 0) : False := by
  let A : ℝ := ⟪u,u⟫_ℝ
  let C : ℝ := ⟪v,v⟫_ℝ
  let D : ℝ := ⟪u,v⟫_ℝ
  let B : ℝ := ⟪w,w⟫_ℝ
  have hqu' : ⟪q,u⟫_ℝ = A/2 := by
    have h := equidistant_zero_inner hqu
    change 2 * ⟪q,u⟫_ℝ = A at h
    linarith
  have hqv' : ⟪q,v⟫_ℝ = C/2 := by
    have h := equidistant_zero_inner hqv
    change 2 * ⟪q,v⟫_ℝ = C at h
    linarith
  have hpw' : ⟪p,w⟫_ℝ = B/2 := by
    have h := equidistant_zero_inner hpw
    change 2 * ⟪p,w⟫_ℝ = B at h
    linarith
  have hrw' : ⟪r,w⟫_ℝ = B/2 := by
    have h := equidistant_zero_inner hrw
    change 2 * ⟪r,w⟫_ℝ = B at h
    linarith
  have hBpos : 0 < B := real_inner_self_pos.mpr hw
  have huvpos : 0 < A+C-2*D := by
    have h := real_inner_self_pos.mpr (sub_ne_zero.mpr huv : u-v ≠ 0)
    simp only [inner_sub_left, inner_sub_right] at h
    have hcomm : ⟪v,u⟫_ℝ = ⟪u,v⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at h
    change 0 < A-D-(D-C) at h
    linarith
  have hB : B = l^2*A+2*l*m*D+m^2*C := by
    dsimp [A,C,D,B]
    rw [hw_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm v u]
    ring
  have hp' : B = l*A+m*D-s*m*(C-D) := by
    rw [hp_eq, hw_eq] at hpw'
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hqu', hqv'] at hpw'
    change l*((1+s)/2*A)-l*(s*(A/2)) +
      (m*((1+s)/2*D)-m*(s*(C/2))) = B/2 at hpw'
    nlinarith [hpw']
  have hr' : B = l*D+m*C-t*l*(A-D) := by
    rw [hr_eq, hw_eq] at hrw'
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hqu', hqv'] at hrw'
    have hcomm : ⟪v,u⟫_ℝ = ⟪u,v⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at hrw'
    change l*((1+t)/2*D)-l*(t*(A/2)) +
      (m*((1+t)/2*C)-m*(t*(C/2))) = B/2 at hrw'
    nlinarith [hrw']
  exact scalar_obstruction hl hm hst hs ht huvpos hBpos hB hp' hr'

/-- Put the near endpoint on the far side of a strict midpoint crossing. -/
lemma beyond_midpoint_coefficients {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p q u : V}
    (h : Sbtw ℝ p (midpoint ℝ 0 u) q) :
    ∃ s : ℝ, 0 < s ∧ p = ((1+s)/2) • u - s • q := by
  obtain ⟨z, hz, heq⟩ := h.symm.right_mem_image_Ioi
  have hz' : 1 < z := hz
  refine ⟨z-1, by linarith, ?_⟩
  rw [← heq, AffineMap.lineMap_apply_module, midpoint_eq_smul_add]
  simp only [zero_add, invOf_eq_inv, smul_smul]
  have h1 : 1-z = -(z-1) := by ring
  have h2 : z*(2:ℝ)⁻¹ = (1+(z-1))/2 := by ring
  rw [h1, h2, neg_smul]
  abel

/-- The coefficient conditions needed by the vector argument follow directly
from strict crossing of the diagonals and the two bisectors. -/
theorem crossing_obstruction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v w p q r x : V} (huv : u ≠ v) (hw : w ≠ 0)
    (hdiag : Sbtw ℝ 0 x w) (hother : Sbtw ℝ u x v)
    (hp : Sbtw ℝ p (midpoint ℝ 0 u) q)
    (hr : Sbtw ℝ r (midpoint ℝ 0 v) q)
    (hqu : dist q u = dist q 0) (hqv : dist q v = dist q 0)
    (hpw : dist p w = dist p 0) (hrw : dist r w = dist r 0) : False := by
  obtain ⟨z, hz, heqz⟩ := hdiag.right_mem_image_Ioi
  have hz' : 1 < z := hz
  obtain ⟨b, hb, heqb⟩ := hother.mem_image_Ioo
  have hb0 : 0 < b := hb.1
  have hb1 : b < 1 := hb.2
  have hwx : w = z • x := by
    rw [← heqz, AffineMap.lineMap_apply_module]
    simp
  have hxuv : x = (1-b) • u + b • v := by
    rw [← heqb, AffineMap.lineMap_apply_module]
  have hweq : w = (z*(1-b)) • u + (z*b) • v := by
    rw [hwx, hxuv, smul_add, smul_smul, smul_smul]
  obtain ⟨s, hs, hpeq⟩ := beyond_midpoint_coefficients hp
  obtain ⟨t, ht, hreq⟩ := beyond_midpoint_coefficients hr
  apply vector_obstruction (l := z*(1-b)) (m := z*b) (s := s) (t := t)
    (by positivity) (by positivity) ?_ hs ht huv hw hweq hpeq hreq hqu hqv hpw hrw
  nlinarith

/-- Three distinct convex-position centres of three different triples of a
four-vertex set are impossible when the designated target diagonals cross.
The crossing hypotheses arise from the cyclic order `d,a,b,c`; unlike the
algebraic theorem above, the midpoint crossings are now derived from convex
independence. -/
theorem three_circumcentres_of_crossing_targets_impossible
    {A : Set ℝ²} (hA : ConvexIndep A)
    {d a b c p q r x : ℝ²}
    (hd : d ∈ A) (ha : a ∈ A) (hc : c ∈ A)
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hda : d ≠ a) (hdc : d ≠ c) (hac : a ≠ c) (hdb : d ≠ b)
    (hpq : p ≠ q) (hrq : r ≠ q)
    (hdbx : Sbtw ℝ d x b) (hacx : Sbtw ℝ a x c)
    (hpda : dist p d = dist p a) (hpdb : dist p d = dist p b)
    (hqda : dist q d = dist q a) (hqdc : dist q d = dist q c)
    (hrdc : dist r d = dist r c) (hrdb : dist r d = dist r b) : False := by
  have hmidpa := Erdos97.GeometryWork.midpoint_strictly_between_equidistant_centres
    hA hd ha hp hq hda hpq hpda hqda
  have hmidrc := Erdos97.GeometryWork.midpoint_strictly_between_equidistant_centres
    hA hd hc hr hq hdc hrq hrdc hqdc
  have hdiag : Sbtw ℝ (0 : ℝ²) (x-d) (b-d) := by
    simpa using hdbx.sub_const d
  have hother : Sbtw ℝ (a-d) (x-d) (c-d) := hacx.sub_const d
  have hp' : Sbtw ℝ (p-d) (midpoint ℝ 0 (a-d)) (q-d) := by
    have h := hmidpa.sub_const d
    rw [midpoint_sub_left] at h
    simpa only [midpoint_eq_smul_add, zero_add] using h
  have hr' : Sbtw ℝ (r-d) (midpoint ℝ 0 (c-d)) (q-d) := by
    have h := hmidrc.sub_const d
    rw [midpoint_sub_left] at h
    simpa only [midpoint_eq_smul_add, zero_add] using h
  have hu : a-d ≠ c-d := by intro he; exact hac (sub_left_inj.mp he)
  have hw : b-d ≠ 0 := sub_ne_zero.mpr hdb.symm
  have hqu : dist (q-d) (a-d) = dist (q-d) 0 := by
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right, sub_zero] using hqda.symm
  have hqv : dist (q-d) (c-d) = dist (q-d) 0 := by
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right, sub_zero] using hqdc.symm
  have hpw : dist (p-d) (b-d) = dist (p-d) 0 := by
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right, sub_zero] using hpdb.symm
  have hrw : dist (r-d) (b-d) = dist (r-d) 0 := by
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right, sub_zero] using hrdb.symm
  exact crossing_obstruction hu hw hdiag hother hp' hr' hqu hqv hpw hrw

/-- **Three-centre obstruction.** Given four distinct vertices in convex
position, three distinct vertices cannot be the centres of three different
triples of those four vertices. The three selected triples are written as
`{d,a,b}`, `{d,a,c}`, and `{d,b,c}`. -/
theorem three_circumcentres_impossible
    {A : Set ℝ²} (hA : ConvexIndep A)
    {d a b c p q r : ℝ²}
    (hd : d ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpda : dist p d = dist p a) (hpdb : dist p d = dist p b)
    (hqda : dist q d = dist q a) (hqdc : dist q d = dist q c)
    (hrdc : dist r d = dist r c) (hrdb : dist r d = dist r b) : False := by
  rcases convex_four_has_crossing_pairing hA hd ha hb hc hda hdb hdc hab hac hbc with
    ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩
  · exact three_circumcentres_of_crossing_targets_impossible hA hd hb hc hp hr hq
      hdb hdc hbc hda hpr hqr hx hy hpdb hpda hrdb hrdc hqdc hqda
  · exact three_circumcentres_of_crossing_targets_impossible hA hd ha hc hp hq hr
      hda hdc hac hdb hpq hqr.symm hx hy hpda hpdb hqda hqdc hrdc hrdb
  · exact three_circumcentres_of_crossing_targets_impossible hA hd ha hb hq hp hr
      hda hdb hab hdc hpq.symm hpr.symm hx hy hqda hqdc hpda hpdb hrdb hrdc

#print axioms scalar_obstruction
#print axioms vector_obstruction
#print axioms crossing_obstruction
#print axioms three_circumcentres_of_crossing_targets_impossible
#print axioms three_circumcentres_impossible

end Erdos97.Portable.ThreeCentres
