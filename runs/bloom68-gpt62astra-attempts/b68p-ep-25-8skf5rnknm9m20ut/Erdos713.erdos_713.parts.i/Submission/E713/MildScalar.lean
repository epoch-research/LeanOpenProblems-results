import Submission.E713.MildIncidence

/-! # Scalar endgame of the three-layer bound

Here `r = sqrt n`, `B` is the number of layers, `T` is the first mass in the
chosen point layer, and `D` bounds the degrees after regularization. All estimates
are finite; no asymptotic division by a variable-sized layer is needed. -/
namespace E713.MildProof

/-- Small `k` is paid for by the cap on `T`. For large `k` the two richness-test
errors absorb into `k*T`, leaving the coarse mixed-link bound. -/
theorem layer_algebra {n r e B T k D : ℝ}
    (hr : 1 ≤ r) (hr2 : r^2 = n) (hB : 1 ≤ B) (hk : 1 ≤ k) (hT : 0 ≤ T)
    (hreg : n*D ≤ 4096*e) (hcs : e^2 ≤ n*(e+B*T)) (hcap : T ≤ 2*k*n^2)
    (hmix : k*T ≤ T + B*(3600*n^2 + 1000*T + 100*D*e +
      B*k*(4*n^2 + 1048576*r*e))) : e ≤ 8000000*B^3*(n*r) := by
  have hr' : 0 < r := by linarith
  have hn : 0 < n := hr2 ▸ sq_pos_of_pos hr'
  have hB' : 0 < B := by linarith
  have hk' : 0 < k := by linarith
  have hB2 : 1 ≤ B^2 := one_le_pow₀ hB
  have hB3 : 1 ≤ B^3 := one_le_pow₀ hB
  have hBB : B ≤ B^2 := by simpa [sq] using mul_le_mul_of_nonneg_left hB hB'.le
  by_cases hsmall : e ≤ 2*(n*r)
  · exact hsmall.trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 8000000*B^3) (by positivity))
  have he : 0 < e := by nlinarith only [hsmall,mul_pos hn hr']
  have hne : 2*n ≤ e := by nlinarith only [hsmall,mul_le_mul_of_nonneg_left hr hn.le]
  have hcs' : e^2 ≤ 2*n*B*T := by nlinarith only [hcs,mul_le_mul_of_nonneg_right hne he.le]
  have harea : n^2 ≤ r*e := by
    calc
      _ = r*(n*r) := by rw [← hr2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hsmall,mul_pos hn hr']) hr'.le
  by_cases hks : k ≤ 2000000*B^2
  · have hs : e^2 ≤ 8000000*B^3*n^3 := calc
          _ ≤ 2*n*B*(2*k*n^2) := hcs'.trans (mul_le_mul_of_nonneg_left hcap (by positivity))
          _ ≤ 2*n*B*(2*(2000000*B^2)*n^2) := by gcongr
          _ = _ := by ring
    apply (mul_le_mul_iff_left₀ (mul_pos hn hr')).mp
    calc
      _ ≤ e^2 := by nlinarith only [mul_le_mul_of_nonneg_left (show n*r ≤ e by nlinarith only [hsmall,mul_pos hn hr']) he.le]
      _ ≤ _ := hs
      _ = _ := by rw [← hr2]; ring
  have hprice : D*e ≤ 8192*B*T := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith only [mul_le_mul_of_nonneg_right hreg he.le,hcs']
  have herr : T + B*(1000*T + 100*D*e) ≤ 820201*B^2*T := by
    calc
      _ ≤ T + B*(1000*T + 100*(8192*B*T)) := by nlinarith only [mul_le_mul_of_nonneg_left hprice hB'.le]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hB2 hT, mul_le_mul_of_nonneg_right hBB hT]
  have habs : 2 * (T + B*(1000*T + 100*D*e)) ≤ k*T := calc
    _ ≤ 2*(820201*B^2*T) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith only [hks,hB2]
  have hlin : 3600*B*n^2 + B^2*k*(4*n^2 + 1048576*r*e) ≤ B^2*k*(1052180*r*e) := by
    have hbk : B ≤ B^2*k := hBB.trans (by simpa using mul_le_mul_of_nonneg_left hk (sq_nonneg B))
    calc
      _ ≤ 3600*(B^2*k)*(r*e) + B^2*k*(4*(r*e) + 1048576*r*e) := by gcongr
      _ = _ := by ring
  have hm : T ≤ 2104360*B^2*r*e := by
    apply (mul_le_mul_iff_right₀ hk').mp
    nlinarith only [hmix,habs,hlin]
  apply (mul_le_mul_iff_left₀ he).mp
  calc
    _ ≤ 2*n*B*T := by simpa only [sq] using hcs'
    _ ≤ 2*n*B*(2104360*B^2*r*e) := by gcongr
    _ ≤ _ := by nlinarith only [show 0 ≤ B^3*n*r*e by positivity]

end E713.MildProof
