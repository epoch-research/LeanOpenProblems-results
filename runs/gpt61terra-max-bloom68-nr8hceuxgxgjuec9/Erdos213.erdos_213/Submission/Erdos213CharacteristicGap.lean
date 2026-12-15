import Submission.Erdos213ParityResearch

/-!
# Common characteristic across all scales

Two disjoint triangles in a planar integral-distance set have the same rational
Heron square class, even after independently removing arbitrary nonzero common
side factors.  If one normalized triangle has three odd sides, 2-adic
divisibility of every distance is an equivalence relation at every depth.
No finite-diameter or fixed-anchor hypotheses occur.
-/

namespace Erdos213CharacteristicGap
open Erdos213ParityResearch
open scoped EuclideanGeometry

lemma square_mod8_cases (z : ZMod 8) : z^2 = 0 ∨ z^2 = 1 ∨ z^2 = 4 := by
  fin_cases z <;> decide

lemma odd_sq_mod8 (z : ℤ) (hz : Odd z) : (z : ZMod 8)^2 = 1 := by
  have hh := Int.eight_dvd_sq_sub_one_of_odd hz
  have hzero : ((z^2 - 1 : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  push_cast at hzero
  linear_combination hzero

lemma even_sq_mod8 (z : ℤ) (hz : Even z) :
    (z : ZMod 8)^2 = 0 ∨ (z : ZMod 8)^2 = 4 := by
  obtain ⟨r,hr⟩ := hz
  have hr' : ((r : ZMod 8)+(r : ZMod 8))^2 = 0 ∨
      ((r : ZMod 8)+(r : ZMod 8))^2 = 4 := by
    generalize (r : ZMod 8) = R
    fin_cases R <;> decide
  rw [hr]
  push_cast
  exact hr'

lemma heron_three_odd (a b c : ℤ) (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    ((heronSq (a^2) (b^2) (c^2) : ℤ) : ZMod 8) = 3 := by
  simp only [heronSq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [odd_sq_mod8 a ha, odd_sq_mod8 b hb, odd_sq_mod8 c hc]
  decide

lemma heron_one_odd (a b c : ℤ) (ha : Odd a) (hb : Even b) (hc : Even c) :
    ((heronSq (a^2) (b^2) (c^2) : ℤ) : ZMod 8) = 7 := by
  simp only [heronSq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [odd_sq_mod8 a ha]
  rcases even_sq_mod8 b hb with hb' | hb' <;>
  rcases even_sq_mod8 c hc with hc' | hc' <;> rw [hb',hc'] <;> decide

/-- An odd/odd/odd triangle and an odd/even/even triangle cannot have
Heron discriminants in the same rational square class. -/
theorem opposite_triangle_types_not_same_squareclass (a b c d e f : ℤ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (hd : Odd d) (he : Even e) (hf : Even f) :
    ¬ ∃ z : ℤ, heronSq (a^2) (b^2) (c^2) * heronSq (d^2) (e^2) (f^2) = z^2 := by
  rintro ⟨z,hz⟩
  have h8 := congrArg (fun x : ℤ => (x : ZMod 8)) hz
  simp only [Int.cast_mul, Int.cast_pow] at h8
  rw [heron_three_odd a b c ha hb hc, heron_one_odd d e f hd he hf] at h8
  rcases square_mod8_cases (z : ZMod 8) with h | h | h
  · rw [h] at h8
    exact (by decide : (3*7 : ZMod 8) ≠ 0) h8
  · rw [h] at h8
    exact (by decide : (3*7 : ZMod 8) ≠ 1) h8
  · rw [h] at h8
    exact (by decide : (3*7 : ZMod 8) ≠ 4) h8

#print axioms opposite_triangle_types_not_same_squareclass

lemma square_after_cancel_square_factor (t x z : ℤ) (ht : t ≠ 0)
    (h : t^2 * x = z^2) : ∃ w : ℤ, x = w^2 := by
  have hd : t^2 ∣ z^2 := ⟨x, h.symm⟩
  have hd' : t ∣ z := (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hd
  obtain ⟨w,hw⟩ := hd'
  refine ⟨w, ?_⟩
  rw [hw] at h
  have hf : t^2*x = t^2*w^2 := by nlinarith [h]
  exact mul_left_cancel₀ (pow_ne_zero 2 ht) hf

/-- Dividing two triangles by arbitrary nonzero common side factors does not
change their common Heron square class.  The two triangles can be disjoint. -/
theorem normalized_heron_product_square {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d e f : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (t u p q r x y z : ℤ) (ht : t ≠ 0) (hu : u ≠ 0)
    (hab : intDist a b = t*p) (hac : intDist a c = t*q) (hbc : intDist b c = t*r)
    (hde : intDist d e = u*x) (hdf : intDist d f = u*y) (hef : intDist e f = u*z) :
    ∃ w : ℤ, heronSq (p^2) (q^2) (r^2) * heronSq (x^2) (y^2) (z^2) = w^2 := by
  have hh := heron_product_integer_square h ha hb hc hd he hf
  rw [hab,hac,hbc,hde,hdf,hef] at hh
  let W := polarInt a b d e * polarInt a c d f - polarInt a b d f * polarInt a c d e
  have hh' : (t^2*u^2)^2 *
      (heronSq (p^2) (q^2) (r^2) * heronSq (x^2) (y^2) (z^2)) = W^2 := by
    calc
      _ = heronSq ((t*p)^2) ((t*q)^2) ((t*r)^2) *
          heronSq ((u*x)^2) ((u*y)^2) ((u*z)^2) := by simp only [heronSq]; ring
      _ = W^2 := hh
  exact square_after_cancel_square_factor (t^2*u^2) _ W
    (mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 hu)) hh'

/-- No matter how the triangles are scaled and no matter how far apart they
are, one cannot have three normalized odd sides in one triangle and exactly
one normalized odd side in another. -/
theorem scaled_triangle_types_incompatible {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d e f : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (t u p q r x y z : ℤ) (ht : t ≠ 0) (hu : u ≠ 0)
    (hab : intDist a b = t*p) (hac : intDist a c = t*q) (hbc : intDist b c = t*r)
    (hde : intDist d e = u*x) (hdf : intDist d f = u*y) (hef : intDist e f = u*z)
    (hp : Odd p) (hq : Odd q) (hr : Odd r) (hx : Odd x) (hy : Even y) (hz : Even z) : False := by
  exact opposite_triangle_types_not_same_squareclass p q r x y z hp hq hr hx hy hz
    (normalized_heron_product_square h ha hb hc hd he hf t u p q r x y z ht hu
      hab hac hbc hde hdf hef)

#print axioms square_after_cancel_square_factor
#print axioms normalized_heron_product_square
#print axioms scaled_triangle_types_incompatible

lemma intDist_symm (x y : ℝ²) : intDist x y = intDist y x := by simp [intDist,dist_comm]

lemma quotient_even_of_next_dvd (r : ℤ) (k : ℕ)
    (h : (2 : ℤ)^(k+1) ∣ r) : Even (r / (2 : ℤ)^k) := by
  obtain ⟨v,hv⟩ := h
  have hp : (2 : ℤ)^k ≠ 0 := pow_ne_zero k (by norm_num)
  have hre : r = (2 : ℤ)^k*(2*v) := by rw [hv,pow_succ]; ring
  rw [hre, Int.mul_ediv_cancel_left _ hp]
  exact ⟨v, by ring⟩

lemma next_dvd_of_quotient_even (r : ℤ) (k : ℕ) (h : (2 : ℤ)^k ∣ r)
    (he : Even (r / (2 : ℤ)^k)) : (2 : ℤ)^(k+1) ∣ r := by
  obtain ⟨v,hv⟩ := he
  refine ⟨v, ?_⟩
  calc
    r = (2 : ℤ)^k*(r / (2 : ℤ)^k) := by
      rw [mul_comm]; exact (Int.ediv_mul_cancel h).symm
    _ = (2 : ℤ)^(k+1)*v := by rw [hv,pow_succ]; ring

/-- If any triangle has three odd sides after removing a common factor,
2-adic divisibility is an equivalence relation at every level, throughout
the whole distance set.  Equivalently, the minimum 2-adic valuation in
any triangle occurs at least twice. -/
theorem two_adic_ultrametric_from_odd_triangle {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (t p q r : ℤ) (ht : t ≠ 0)
    (hab : intDist a b = t*p) (hac : intDist a c = t*q) (hbc : intDist b c = t*r)
    (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (k : ℕ) {x y z : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : (2 : ℤ)^k ∣ intDist x y) (hyz : (2 : ℤ)^k ∣ intDist y z) :
    (2 : ℤ)^k ∣ intDist x z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (2 : ℤ)^k ∣ (2 : ℤ)^(k+1) := by
      rw [pow_succ]; exact dvd_mul_right _ _
    have hxyk : (2 : ℤ)^k ∣ intDist x y := dvd_trans hpow hxy
    have hyzk : (2 : ℤ)^k ∣ intDist y z := dvd_trans hpow hyz
    have hxzk : (2 : ℤ)^k ∣ intDist x z := ih hxyk hyzk
    have hzyk : (2 : ℤ)^k ∣ intDist z y := by rwa [intDist_symm z y]
    have hzy : (2 : ℤ)^(k+1) ∣ intDist z y := by rwa [intDist_symm z y]
    have hY : Even (intDist x y / (2 : ℤ)^k) := quotient_even_of_next_dvd _ k hxy
    have hZ : Even (intDist z y / (2 : ℤ)^k) := quotient_even_of_next_dvd _ k hzy
    by_contra hnot
    have hX : Odd (intDist x z / (2 : ℤ)^k) := by
      apply Int.not_even_iff_odd.mp
      intro heven
      exact hnot (next_dvd_of_quotient_even _ k hxzk heven)
    have hrep (v : ℤ) (hv : (2 : ℤ)^k ∣ v) :
        v = (2 : ℤ)^k * (v / (2 : ℤ)^k) := by
      rw [mul_comm]; exact (Int.ediv_mul_cancel hv).symm
    exact scaled_triangle_types_incompatible h ha hb hc hx hz hy t (2^k) p q r
      (intDist x z / (2 : ℤ)^k) (intDist x y / (2 : ℤ)^k)
      (intDist z y / (2 : ℤ)^k) ht (pow_ne_zero k (by norm_num))
      hab hac hbc (hrep _ hxzk) (hrep _ hxyk) (hrep _ hzyk) hp hq hr hX hY hZ

#print axioms two_adic_ultrametric_from_odd_triangle

end Erdos213CharacteristicGap
