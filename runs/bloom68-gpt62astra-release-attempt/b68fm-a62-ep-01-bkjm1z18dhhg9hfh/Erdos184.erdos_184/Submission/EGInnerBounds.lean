import Submission.EGPacking

/-!
# Numerical accounts for the two inner packing phases

Use `r = floor(sqrt(t))` and `k = floor(r/1000)`. Floors in the endpoint and
job allowances are handled by multiplication before division.
-/

namespace EG.Inner

structure Estimates (n t q r k D : ℕ) : Prop where
  rpos : 0 < r
  kpos : 0 < k
  kle : k ≤ r
  long_batches : ∀ b, b * (k*r) ≤ t*t → b ≤ 8000*t
  long_marks : 500 * (k*(r+1)) ≤ t
  short_marks : 1000 * (r*2) ≤ t
  width : r ≤ n / q^8
  total : 100000 * t * r ≤ n^2 / q^24
  cap_room : 200000000 * r ≤ D

theorem estimates {n t q : ℕ} (ht : t ≤ n) (hq : 10^6 ≤ q) (hn : q^1000 ≤ n) (hbig : n ≤ q*t) :
    Estimates n t q t.sqrt (t.sqrt/1000) (n/(1000*q)) := by
  let r := t.sqrt
  let k := r/1000
  change Estimates n t q r k (n/(1000*q))
  have hpos : 0 < q := by omega
  have hp (i j : ℕ) (h : i ≤ j) : q^i ≤ q^j := Nat.pow_le_pow_right hpos h
  have hqr : q^30 ≤ r := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      q * (q^30)^2 = q^61 := by ring
      _ ≤ q^1000 := hp _ _ (by decide)
      _ ≤ q*t := hn.trans hbig
  have smallpow (i : ℕ) (hi : i ≤ 30) : q^i ≤ r := (hp _ _ hi).trans hqr
  have hqle : q ≤ r := by simpa using smallpow 1 (by decide)
  have hr : 2000 ≤ r := by omega
  have hrsq : r*r ≤ t := Nat.sqrt_le _
  have hkt : 1000*k ≤ r := by dsimp [k]; omega
  have hrk : r ≤ 2000*k := by dsimp [k]; omega
  have htpos : 0 < t := by have := Nat.sqrt_le_self t; change r ≤ t at this; omega
  have pay : t ≤ 8000*(k*r) := by
    calc
      t ≤ (r+1)*(r+1) := (Nat.lt_succ_sqrt t).le
      _ ≤ (2*r)*(2*r) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4*(r*r) := by ring
      _ ≤ 4*((2000*k)*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hrk)
      _ = _ := by ring
  refine ⟨by omega, by dsimp [k]; omega, by dsimp [k]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    apply Nat.le_of_mul_le_mul_right _ htpos
    calc
      b*t ≤ b*(8000*(k*r)) := Nat.mul_le_mul_left _ pay
      _ = 8000*(b*(k*r)) := by ring
      _ ≤ 8000*(t*t) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  · calc
      500*(k*(r+1)) ≤ 500*(k*(2*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (1000*k)*r := by ring
      _ ≤ t := (Nat.mul_le_mul_right _ hkt).trans hrsq
  · calc
      1000*(r*2) = 2000*r := by ring
      _ ≤ t := (Nat.mul_le_mul_right _ hr).trans hrsq
  · apply (Nat.le_div_iff_mul_le (Nat.pow_pos hpos)).mpr
    exact (Nat.mul_le_mul_left _ (smallpow 8 (by decide))).trans (hrsq.trans ht)
  · apply (Nat.le_div_iff_mul_le (Nat.pow_pos hpos)).mpr
    have hfactor : 100000*q^24 ≤ r := calc
      _ ≤ q*q^24 := Nat.mul_le_mul_right _ (by omega)
      _ = q^25 := by ring
      _ ≤ r := smallpow _ (by decide)
    calc
      100000*t*r*q^24 = t*(r*(100000*q^24)) := by ring
      _ ≤ n*(r*r) := Nat.mul_le_mul ht (Nat.mul_le_mul_left _ hfactor)
      _ ≤ n*n := Nat.mul_le_mul_left _ (hrsq.trans ht)
      _ = n^2 := by ring
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have hc : 200000000000 ≤ q^2 := calc
      _ ≤ (10^6 : ℕ)^2 := by decide
      _ ≤ _ := Nat.pow_le_pow_left hq 2
    have hfactor : 200000000000*q ≤ r := calc
      _ ≤ q^2*q := Nat.mul_le_mul_right _ hc
      _ = q^3 := by ring
      _ ≤ r := smallpow _ (by decide)
    calc
      200000000*r*(1000*q) = (200000000000*q)*r := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ hfactor).trans (hrsq.trans ht)

/-- Each saturated vertex accounts for at least `D` of the two ends per job. -/
theorem sat_bound {z t r D : ℕ} (hr : 0 < r) (hroom : 200000000*r ≤ D)
    (hmass : z*D ≤ 2*(100000*t*r)) : 1000*z ≤ t := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 200000*r by positivity)
  calc
    1000*z*(200000*r) = z*(200000000*r) := by ring
    _ ≤ z*D := Nat.mul_le_mul_left _ hroom
    _ ≤ 2*(100000*t*r) := hmass
    _ = t*(200000*r) := by ring

end EG.Inner
