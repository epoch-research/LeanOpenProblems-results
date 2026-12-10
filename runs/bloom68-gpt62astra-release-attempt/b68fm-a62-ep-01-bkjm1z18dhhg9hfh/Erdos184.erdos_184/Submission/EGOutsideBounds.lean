import Submission.EGPacking

/-!
# Numerical allowances for exterior packing

A job costs one crossing edge, and batches all have `k = floor(n/q⁸)` jobs.
Keep the floors in the batch and load estimates by multiplying through by
positive denominators. The two blockers and the thin layers each cost at
most one thousandth of the terminal set.
-/

namespace EG.Exterior

structure Budget (n t m q r k D : ℕ) : Prop where
  rpos : 0 < r
  kpos : 0 < k
  batches : ∀ b, b*k ≤ m → b ≤ t
  total : m ≤ n^2 / q^24
  cap_room : 2000*k ≤ D
  block : 1000*(k*(2*r+1+1)) ≤ t
  layer : ∀ z, r*z ≤ n → 1000*z ≤ t

theorem budget {n t m q : ℕ} (hm : m*q^30 ≤ n^2) (hq : 10^6 ≤ q)
    (hn : q^1000 ≤ n) (hbig : n ≤ q*t) : Budget n t m q (q^2) (n/q^8) (n/(1000*q)) := by
  let k := n/q^8
  have hpos : 0 < q := by omega
  have hp (i j : ℕ) (h : i ≤ j) : q^i ≤ q^j := Nat.pow_le_pow_right hpos h
  have hp8 : 0 < q^8 := Nat.pow_pos hpos
  have hk : 0 < k := Nat.div_pos ((hp 8 1000 (by decide)).trans hn) hp8
  have hklo : k*q^8 ≤ n := Nat.div_mul_le_self ..
  have hkhi : n ≤ q^8*(2*k) := (Nat.lt_mul_div_succ n hp8).le.trans (Nat.mul_le_mul_left _ (by change k+1 ≤ 2*k; omega))
  have hcoeff : 2*q^9 ≤ q^30 := calc
    _ ≤ q*q^9 := Nat.mul_le_mul_right _ (by omega)
    _ = q^10 := by ring
    _ ≤ _ := hp _ _ (by decide)
  refine ⟨Nat.pow_pos hpos, hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    apply Nat.le_of_mul_le_mul_right (c := k*q^30) _ (by positivity)
    calc
      b*(k*q^30) = b*k*q^30 := by ring
      _ ≤ n^2 := (Nat.mul_le_mul_right _ hb).trans hm
      _ ≤ (q*t)*(q^8*(2*k)) := by rw [sq]; exact Nat.mul_le_mul hbig hkhi
      _ = t*k*(2*q^9) := by ring
      _ ≤ t*k*q^30 := Nat.mul_le_mul_left _ hcoeff
      _ = _ := by ring
  · apply (Nat.le_div_iff_mul_le (Nat.pow_pos hpos)).mpr
    exact (Nat.mul_le_mul_left m (hp 24 30 (by decide))).trans hm
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have h2 : 2000000 ≤ q^2 := (by decide : 2000000 ≤ (10^6 : ℕ)^2).trans (Nat.pow_le_pow_left hq 2)
    have hc : 2000000*q ≤ q^8 := calc
      _ ≤ q^2*q := Nat.mul_le_mul_right _ h2
      _ = q^3 := by ring
      _ ≤ _ := hp _ _ (by decide)
    calc
      2000*k*(1000*q) = k*(2000000*q) := by ring
      _ ≤ n := (Nat.mul_le_mul_left _ hc).trans hklo
  · have h2 : 0 < q^2 := Nat.pow_pos hpos
    have hc : 4000*q^3 ≤ q^8 := calc
      _ ≤ q*q^3 := Nat.mul_le_mul_right _ (by omega)
      _ = q^4 := by ring
      _ ≤ _ := hp _ _ (by decide)
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      1000*(k*(2*q^2+1+1))*q ≤ 1000*(k*(4*q^2))*q := by gcongr; omega
      _ = k*(4000*q^3) := by ring
      _ ≤ n := (Nat.mul_le_mul_left _ hc).trans hklo
      _ ≤ t*q := hbig.trans_eq (Nat.mul_comm ..)
  · intro z hz
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      q*(1000*z) ≤ q*(q*z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = q^2*z := by ring
      _ ≤ q*t := hz.trans hbig

/-- Two ends per job, at most `t` batches of width `k`, and capacity
at least `2000*k` give the small saturated set. -/
theorem sat_size {k D t z : ℕ} (hk : 0 < k) (hroom : 2000*k ≤ D) (hmass : z*D ≤ 2*(t*k)) :
    1000*z ≤ t := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*k by positivity)
  calc
    1000*z*(2*k) = z*(2000*k) := by ring
    _ ≤ z*D := Nat.mul_le_mul_left _ hroom
    _ ≤ 2*(t*k) := hmass
    _ = _ := by ring

end EG.Exterior
