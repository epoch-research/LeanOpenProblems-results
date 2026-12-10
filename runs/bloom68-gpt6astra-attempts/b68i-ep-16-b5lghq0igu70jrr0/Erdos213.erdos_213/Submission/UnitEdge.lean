import Submission.ArithmeticModel

/-!
# A unit edge forces at most three points

In a noncollinear triangle with integral side lengths, a side of length one
forces the other two sides to be equal, by the strict triangle inequality.
Consequently every additional point lies on the perpendicular bisector of a
unit edge. Two distinct such points with integral distances would make
`4 * m^2 - 1` a rational square. A rational square that is an integer is an
integer square, whereas this integer is `3` modulo `4`.

No hypothesis about four points on a circle is used. The results concern a
necessary condition, not existence of configurations of arbitrary size.
-/

namespace Erdos213Certificates

open EuclideanGeometry

/-- An integer of the form `4 * m^2 - 1` is not an integer square. -/
theorem not_isSquare_four_mul_sq_sub_one (m : ℤ) :
    ¬ IsSquare (4 * m ^ 2 - 1) := by
  rintro ⟨k, hk⟩
  have hmod := congrArg (fun z : ℤ => z % 4) hk
  have hkmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hkmod with hkmod | hkmod | hkmod | hkmod <;>
    norm_num [Int.sub_emod, Int.mul_emod, hkmod] at hmod

/-- In fact `4 * m^2 - 1` is not even a rational square. No sign assumption
on `m` is needed. -/
theorem rat_sq_ne_four_mul_sq_sub_one (m : ℤ) (q : ℚ) :
    q ^ 2 ≠ 4 * (m : ℚ) ^ 2 - 1 := by
  intro hq
  apply not_isSquare_four_mul_sq_sub_one m
  apply Rat.isSquare_intCast_iff.mp
  refine (isSquare_iff_exists_sq _).mpr ⟨q, ?_⟩
  push_cast
  exact hq.symm

/-- The elementary algebraic obstruction after putting the unit edge at
`(0,0)` and `(1,0)`. -/
private theorem unit_edge_vertical_obstruction (r s t : ℤ) (ht : t ≠ 0) (y z : ℝ)
    (hr : y ^ 2 + 1 / 4 = (r : ℝ) ^ 2)
    (hs : z ^ 2 + 1 / 4 = (s : ℝ) ^ 2)
    (hd : (y - z) ^ 2 = (t : ℝ) ^ 2) : False := by
  have hlin : (r : ℝ) ^ 2 - (s : ℝ) ^ 2 - (t : ℝ) ^ 2 = 2 * z * (y - z) := by
    nlinarith only [hr, hs, hd]
  have hid : ((r : ℝ) ^ 2 - (s : ℝ) ^ 2 - (t : ℝ) ^ 2) ^ 2 =
      (t : ℝ) ^ 2 * (4 * (s : ℝ) ^ 2 - 1) := by
    calc
      _ = (2 * z * (y - z)) ^ 2 := by rw [hlin]
      _ = (y - z) ^ 2 * (4 * (z ^ 2 + 1 / 4) - 1) := by ring
      _ = _ := by rw [hd, hs]
  have hidQ : ((r : ℚ) ^ 2 - (s : ℚ) ^ 2 - (t : ℚ) ^ 2) ^ 2 =
      (t : ℚ) ^ 2 * (4 * (s : ℚ) ^ 2 - 1) := by
    exact_mod_cast hid
  have htQ : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  apply rat_sq_ne_four_mul_sq_sub_one s
    (((r : ℚ) ^ 2 - (s : ℚ) ^ 2 - (t : ℚ) ^ 2) / (t : ℚ))
  rw [div_pow, hidQ, mul_div_cancel_left₀ _ (pow_ne_zero 2 htQ)]

/-- The two integer radii from a point off the line of a unit edge are equal. -/
theorem dist_eq_of_unit_edge_of_noncollinear {a b p : Plane}
    (hab : dist a b = 1) (htri : ¬ Collinear ℝ {a, b, p})
    (hap : dist a p ∈ Set.range (Int.cast : ℤ → ℝ))
    (hbp : dist b p ∈ Set.range (Int.cast : ℤ → ℝ)) :
    dist a p = dist b p := by
  obtain ⟨r, hr⟩ := hap
  obtain ⟨s, hs⟩ := hbp
  have h₁ : dist a p < dist a b + dist b p :=
    dist_lt_dist_add_dist_iff.mpr (fun h => htri h.collinear)
  have h₂ : dist b p < dist b a + dist a p :=
    dist_lt_dist_add_dist_iff.mpr (fun h => htri (by
      simpa only [Set.insert_comm] using h.collinear))
  rw [hab, ← hr, ← hs] at h₁
  rw [dist_comm b a, hab, ← hr, ← hs] at h₂
  have h₁Z : r < 1 + s := by exact_mod_cast h₁
  have h₂Z : s < 1 + r := by exact_mod_cast h₂
  have hrs : r = s := by omega
  rw [← hr, ← hs, hrs]

/-- There cannot be two distinct additional points off the line of a unit
edge when all five remaining distances are integers. Only the two triangles
containing the unit edge need to be noncollinear. -/
theorem unit_edge_extra_points_eq {a b p q : Plane}
    (hab : dist a b = 1)
    (hp : ¬ Collinear ℝ {a, b, p}) (hq : ¬ Collinear ℝ {a, b, q})
    (hap : dist a p ∈ Set.range (Int.cast : ℤ → ℝ))
    (hbp : dist b p ∈ Set.range (Int.cast : ℤ → ℝ))
    (haq : dist a q ∈ Set.range (Int.cast : ℤ → ℝ))
    (hbq : dist b q ∈ Set.range (Int.cast : ℤ → ℝ))
    (hpq : dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) : p = q := by
  by_contra hpqne
  have hpdist := dist_eq_of_unit_edge_of_noncollinear hab hp hap hbp
  have hqdist := dist_eq_of_unit_edge_of_noncollinear hab hq haq hbq
  obtain ⟨r, hr⟩ := hap
  obtain ⟨s, hs⟩ := haq
  obtain ⟨t, ht⟩ := hpq
  have htne : t ≠ 0 := by
    intro hz
    apply hpqne
    apply dist_eq_zero.mp
    simpa only [hz, Int.cast_zero] using ht.symm
  let u := b 0 - a 0
  let v := b 1 - a 1
  let X := fun w : Plane => u * (w 0 - a 0) + v * (w 1 - a 1)
  let Y := fun w : Plane => -v * (w 0 - a 0) + u * (w 1 - a 1)
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    rw [← dist_sq_coordinates, dist_comm, hab]
    norm_num
  have hXa : X a = 0 := by simp [X]
  have hYa : Y a = 0 := by simp [Y]
  have hXb : X b = 1 := by
    change u * u + v * v = 1
    nlinarith only [huv]
  have hYb : Y b = 0 := by dsimp [Y, u, v]; ring
  have hsq (w₁ w₂ : Plane) :
      (X w₁ - X w₂) ^ 2 + (Y w₁ - Y w₂) ^ 2 = dist w₁ w₂ ^ 2 := by
    calc
      _ = (u ^ 2 + v ^ 2) * ((w₁ 0 - w₂ 0) ^ 2 + (w₁ 1 - w₂ 1) ^ 2) := by
        dsimp [X, Y]
        ring
      _ = _ := by rw [huv, one_mul, ← dist_sq_coordinates]
  have hx (w : Plane) (hw : dist a w = dist b w) : X w = 1 / 2 := by
    have h₁ := hsq a w
    have h₂ := hsq b w
    rw [hXa, hYa] at h₁
    rw [hXb, hYb, ← hw] at h₂
    nlinarith only [h₁, h₂]
  have hy : Y p ^ 2 + 1 / 4 = (r : ℝ) ^ 2 := by
    have h := hsq a p
    rw [hXa, hYa, hx p hpdist, ← hr] at h
    nlinarith only [h]
  have hz : Y q ^ 2 + 1 / 4 = (s : ℝ) ^ 2 := by
    have h := hsq a q
    rw [hXa, hYa, hx q hqdist, ← hs] at h
    nlinarith only [h]
  have hd : (Y p - Y q) ^ 2 = (t : ℝ) ^ 2 := by
    have h := hsq p q
    simpa only [hx p hpdist, hx q hqdist, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, ← ht] using h
  exact unit_edge_vertical_obstruction r s t htne (Y p) (Y q) hy hz hd

/-- A finite set in the plane with no three collinear and with pairwise
integer distances has at most three points if it contains a unit edge.
There is no assumption about concyclic quadruples. -/
theorem ncard_le_three_of_unit_edge {S : Set Plane} (hfin : S.Finite)
    (htri : NonTrilinear S)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)))
    {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : dist a b = 1) :
    S.ncard ≤ 3 := by
  have habne : a ≠ b := by
    intro heq
    simp [heq] at hab
  have hrem : (S \ {a, b}).ncard ≤ 1 := by
    apply (Set.ncard_le_one hfin.sdiff).mpr
    intro p hp q hq
    by_cases hpq : p = q
    · exact hpq
    have hpnot : p ≠ a ∧ p ≠ b := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hp.2
    have hqnot : q ≠ a ∧ q ≠ b := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hq.2
    exact unit_edge_extra_points_eq hab
      (htri ha hb hp.1 habne hpnot.2.symm hpnot.1.symm)
      (htri ha hb hq.1 habne hqnot.2.symm hqnot.1.symm)
      (hdist ha hp.1 hpnot.1.symm) (hdist hb hp.1 hpnot.2.symm)
      (hdist ha hq.1 hqnot.1.symm) (hdist hb hq.1 hqnot.2.symm)
      (hdist hp.1 hq.1 hpq)
  have hcard := Set.ncard_sdiff_add_ncard_of_subset (Set.pair_subset ha hb) hfin
  rw [Set.ncard_pair habne] at hcard
  omega

/-- In any such set with at least four points, every distance between
distinct points is at least two. No circle hypothesis is required. -/
theorem two_le_dist_of_four_le_ncard {S : Set Plane} (hfin : S.Finite)
    (htri : NonTrilinear S)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)))
    (hcard : 4 ≤ S.ncard) {a b : Plane} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (2 : ℝ) ≤ dist a b := by
  obtain ⟨k, hk⟩ := hdist ha hb hab
  have hkposR : (0 : ℝ) < (k : ℝ) := by
    rw [hk]
    exact dist_pos.mpr hab
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hkposR
  have hkne : k ≠ 1 := by
    intro heq
    have hunit : dist a b = 1 := by simpa only [heq, Int.cast_one] using hk.symm
    have hbound := ncard_le_three_of_unit_edge hfin htri hdist ha hb hunit
    omega
  have hkle : (2 : ℤ) ≤ k := by omega
  rw [← hk]
  exact_mod_cast hkle

/-- The minimum-distance conclusion in the same `Set.Pairwise` form as the
integer-distance hypothesis. -/
theorem pairwise_two_le_dist_of_four_le_ncard {S : Set Plane} (hfin : S.Finite)
    (htri : NonTrilinear S)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)))
    (hcard : 4 ≤ S.ncard) : S.Pairwise (fun a b => (2 : ℝ) ≤ dist a b) := by
  intro a ha b hb hab
  exact two_le_dist_of_four_le_ncard hfin htri hdist hcard ha hb hab

end Erdos213Certificates

-- Trust audit: only propext, Classical.choice, and Quot.sound are allowed.
#print axioms Erdos213Certificates.not_isSquare_four_mul_sq_sub_one
#print axioms Erdos213Certificates.rat_sq_ne_four_mul_sq_sub_one
#print axioms Erdos213Certificates.unit_edge_vertical_obstruction
#print axioms Erdos213Certificates.dist_eq_of_unit_edge_of_noncollinear
#print axioms Erdos213Certificates.unit_edge_extra_points_eq
#print axioms Erdos213Certificates.ncard_le_three_of_unit_edge
#print axioms Erdos213Certificates.two_le_dist_of_four_le_ncard
#print axioms Erdos213Certificates.pairwise_two_le_dist_of_four_le_ncard
