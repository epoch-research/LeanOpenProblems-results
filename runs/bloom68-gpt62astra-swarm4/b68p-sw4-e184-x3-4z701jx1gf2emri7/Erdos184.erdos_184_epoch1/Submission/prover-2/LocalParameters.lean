import Submission.Outer
import Submission.Enrich

/-! Integer estimates for a local rank step. The cut charge has a factor of four
of slack, so padding the quotient never endangers the next density bound. -/

namespace E184.Local

/-- Rounding down a positive useful scale costs at most a factor two. -/
theorem floor_cover {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) : N ≤ (N / d) * (2 * d) := by
  have hp := Nat.div_pos hdN hd
  calc N ≤ d * (N / d + 1) := (Nat.lt_mul_div_succ N hd).le
       _ ≤ d * (2 * (N / d)) := Nat.mul_le_mul_left d (by omega)
       _ = _ := by ring

/-- The splitter cap differs from `rankScale j` by at most twenty units in
base `rankUnit j`. The starting deficit provides fifty such units. -/
theorem cut_budget {j N : ℕ} (hj : 0 < j) (hN : 0 < N)
    (hcap : N ≤ 3 * rankScale (j + 1) * rankUnit j ^ 2) :
    4 * ((N / Enrich.rankStart j) * N * (N.log2 + 1)) ≤ rankScale j * N := by
  let u := rankUnit j
  let d := rankScale j
  have hu : 2 ≤ u := Nat.le_self_pow (pow_ne_zero 3 hj.ne') 2
  have hj3 : j ≤ j ^ 3 := Nat.le_self_pow (by decide) j
  have hj23 : j ^ 2 ≤ j ^ 3 := Nat.pow_le_pow_right hj (by decide)
  have hexp : 2 + (j + 1)^4 + 2*j^3 ≤ j^4 + 20*j^3 := by
    have := Nat.one_le_pow 3 j hj
    nlinarith only [this, hj3, hj23]
  have hexpN : N ≤ 2 ^ (j ^ 4 + 20 * j ^ 3) := calc
    N ≤ 3 * rankScale (j + 1) * rankUnit j ^ 2 := hcap
    _ ≤ (2 ^ 2) * rankScale (j + 1) * rankUnit j ^ 2 := by gcongr; decide
    _ = 2 ^ (2 + (j + 1)^4 + 2*j^3) := by
      simp only [rankScale, rankUnit, pow_add, Nat.mul_comm 2 (j^3), pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp
  have hNu : N ≤ d * u^20 := by
    simpa only [d, u, rankScale, rankUnit, Nat.mul_comm 20 (j^3), pow_add, pow_mul] using hexpN
  have hlog : N.log2 ≤ j^4 + 20*j^3 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le hN.ne').trans hexpN)
  have hju : j ≤ u := hj3.trans Nat.lt_two_pow_self.le
  have hu4 : 1 ≤ u^4 := Nat.one_le_pow _ _ (by omega)
  have hlogu : 4 * (N.log2 + 1) ≤ u^11 := calc
    4 * (N.log2 + 1) ≤ 88 * u^4 := by
      have h3 : j^3 ≤ u^4 := (Nat.pow_le_pow_left hju 3).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
      have h4 := Nat.pow_le_pow_left hju 4
      omega
    _ ≤ u^7 * u^4 := Nat.mul_le_mul_right _ ((by decide : 88 ≤ 2^7).trans (Nat.pow_le_pow_left hu 7))
    _ = _ := (pow_add u 7 4).symm
  have hq : 0 < u^50 := pow_pos (by omega) _
  have hpay : (N / u^50) * (4 * (N.log2+1)) ≤ d := by
    apply Nat.le_of_mul_le_mul_right (c := u^50) _ hq
    calc (N / u^50) * (4 * (N.log2+1)) * u^50 = (N / u^50 * u^50) * (4 * (N.log2+1)) := by ring
         _ ≤ N * u^11 := Nat.mul_le_mul (Nat.div_mul_le_self ..) hlogu
         _ ≤ (d * u^20) * u^11 := Nat.mul_le_mul_right _ hNu
         _ = d * u^31 := by rw [Nat.mul_assoc, ← pow_add]
         _ ≤ d * u^50 := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by decide))
  change 4 * ((N / u^50) * N * (N.log2 + 1)) ≤ d * N
  calc _ = ((N / u^50) * (4 * (N.log2 + 1))) * N := by ring
       _ ≤ _ := Nat.mul_le_mul_right N hpay

set_option exponentiation.threshold 10000 in
/-- The initial scale is useful even on a single (possibly tiny-mass) core. -/
theorem start_budget {j N : ℕ} (hj : Enrich.rankCutoff ≤ j) (hN : rankScale j ≤ N) :
    let q := Enrich.rankStart j
    0 < N / q ∧ (2*q)^10000 ≤ N / q := by
  let q := Enrich.rankStart j
  have hjpos := (by decide : 0 < Enrich.rankCutoff).trans_le hj
  have hq := Enrich.rank_start_large hjpos
  have hq0 : 0 < q := lt_of_lt_of_le (by decide : 0 < 1000) hq
  have hB : (4*q^34)^10000 ≤ N := by
    simpa only [Enrich.param_zero] using (Enrich.rank_param_bounds (S := N) (u := 0) hj hN
      (Nat.le_mul_of_pos_right N (pow_pos hjpos 4)) (by simp)).2
  have hcore : (2*q)^10000 ≤ N/q := by
    apply (Nat.le_div_iff_mul_le hq0).mpr
    calc (2*q)^10000*q ≤ (2*q)^10000*q^10000 :=
          Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) q)
         _ = (2*(q^2))^10000 := by rw [← mul_pow, Nat.mul_assoc, pow_two]
         _ ≤ (4*q^34)^10000 := Nat.pow_le_pow_left
           (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hq0 (by decide))) _
         _ ≤ N := hB
  exact ⟨lt_of_lt_of_le (pow_pos (Nat.mul_pos (by decide) hq0) _) hcore, hcore⟩

/-- Slack left by `q^34` also covers the factor of two of expansion spent in routing. -/
theorem growth_budget {N q : ℕ} (hq : 1000 ≤ q) (hqN : q ≤ N) :
    N / q^30 ≤ N/q - (N/q)/2 ∧
    2 * N * (N/q^34) ≤ (N/q - (N/q)/2) * (N/q^30) := by
  have hp : 0 < q := by omega
  let h := N / q
  let r := N / q^30
  let t := N / q^34
  have hden : 2*q ≤ q^30 := calc
    2*q ≤ q*q := Nat.mul_le_mul_right q (by omega)
    _ = q^2 := (pow_two q).symm
    _ ≤ q^30 := Nat.pow_le_pow_right hp (by decide)
  have hdeg : 2*r ≤ h := (Nat.le_div_iff_mul_le hp).mpr (calc
    2*r*q = r*(2*q) := by ring
    _ ≤ r*q^30 := Nat.mul_le_mul_left r hden
    _ ≤ N := Nat.div_mul_le_self ..)
  have hpay : 8*q*t ≤ r := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp 30)).mpr
    calc 8*q*t*q^30 = (t*q^31)*8 := by ring
         _ ≤ (t*q^31)*q^3 := Nat.mul_le_mul_left _
           ((by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) 3))
         _ = t*q^34 := by rw [Nat.mul_assoc, ← pow_add]
         _ ≤ N := Nat.div_mul_le_self ..
  change r ≤ h - h/2 ∧ 2*N*t ≤ (h-h/2)*r
  refine ⟨by omega, ?_⟩
  have hcover : N ≤ h*(2*q) := floor_cover hp hqN
  calc 2*N*t ≤ 2*(h*(2*q))*t := by gcongr
       _ ≤ 2*((2*(h-h/2))*(2*q))*t := by gcongr; omega
       _ = (h-h/2)*(8*q*t) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ hpay

end E184.Local
