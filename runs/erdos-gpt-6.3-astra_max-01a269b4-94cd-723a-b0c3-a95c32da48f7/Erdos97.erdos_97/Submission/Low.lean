import Submission.Sites

/-!
# Strict support in layer zero

For a fixed slot profile, restoring the missing marker gives the same full product `B`
for every choice of hole. The bases therefore lie on a circle centered at `w^2 * B`.
The outward radius at one base has negative dot product with the chord to any other.
-/

namespace Erdos97.Construction
open Complex
open scoped ComplexConjugate

theorem Site.low_support {p q : Site} (hp : p.layer = 0) (hq : q.layer = 0)
    (hs : p.slots = q.slots) (hd : p.hole ≠ q.hole)
    (F : Marker) (g m : Index → ℂ) (w D : ℂ) (s c : ℝ)
    (hc : 0 < c) (hD : (c : ℂ) * D = 1 - w^2 * m (p.missing F))
    (hm0 : ∀ i, m i ≠ 0) (hmi : Function.Injective m)
    (hr : ∀ i, ‖(m i)⁻¹ - w^2‖ = s)
    (hp0 : p.base F g m ≠ 0) :
    (conj (D * p.base F g m) * (q.base F g m - p.base F g m)).re < 0 := by
  let B := Site.full F g m p.slots
  have hpB : p.base F g m * m (p.missing F) = B := Site.low_eq_full hp F g m
  have hqB : q.base F g m * m (q.missing F) = B :=
    (Site.low_eq_full hq F g m).trans (congrArg (Site.full F g m) hs.symm)
  have hne : q.base F g m ≠ p.base F g m := by
    intro heq
    rw [heq] at hqB
    have h := hmi (mul_left_cancel₀ hp0 (hpB.trans hqB.symm))
    exact hd (congrArg Prod.fst h)

  have radius (z : ℂ) (i : Index) (hz : z * m i = B) :
      normSq (z - w^2 * B) = (‖B‖ * s)^2 := by
    have h : z - w^2 * B = B * ((m i)⁻¹ - w^2) := by
      rw [mul_sub, mul_comm B (w^2), ← hz, mul_inv_cancel_right₀ (hm0 i)]
    rw [h, normSq_eq_norm_sq, norm_mul, hr]
  let u := p.base F g m - w^2 * B
  let v := q.base F g m - w^2 * B
  have hnorm : normSq v = normSq u := (radius _ _ hqB).trans (radius _ _ hpB).symm
  have hdiff : v - u = q.base F g m - p.base F g m := sub_sub_sub_cancel_right _ _ _

  -- For equal radii, twice this dot product is the negative squared chord length.
  have hdot : (conj u * (v - u)).re < 0 := by
    have hpos : 0 < normSq (v - u) := by
      rw [hdiff, normSq_pos, sub_ne_zero]
      exact hne
    rw [normSq_sub, hnorm] at hpos
    rw [mul_sub, sub_re, mul_comm (conj u) v, ← normSq_eq_conj_mul_self, ofReal_re]
    linarith only [hpos]
  have hu : u = (c : ℂ) * (D * p.base F g m) := by
    dsimp only [u]
    rw [← mul_assoc, hD, ← hpB]
    ring
  rw [hdiff, hu, map_mul, conj_ofReal, mul_assoc, re_ofReal_mul] at hdot
  exact neg_of_mul_neg_right hdot hc.le

end Erdos97.Construction
