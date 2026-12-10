import Submission.E773.WeylReturns
import Submission.E773.WeylSlice

/-! # Inverting large univariate and bivariate quadratic exponential sums on integer boxes -/

noncomputable section

namespace E773.Weyl25

open Finset

/-- Translation of a sum of a bounded function along an interval only sees its ends. -/
lemma sum_shift_boundary (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (lo hi : ℤ) (q : ℕ) :
    ‖(∑ n ∈ Icc lo hi, f (n+(q:ℤ))) - ∑ n ∈ Icc lo hi, f n‖ ≤ 2*(q:ℝ) := by
  let S (j : ℕ) := ∑ n ∈ Icc lo hi, f (n + (j:ℤ))
  have step (j : ℕ) : ‖S (j+1) - S j‖ ≤ 2 := by
    let m := (hi+1-lo).toNat
    let g (k : ℕ) := f (lo + (k:ℤ) + (j:ℤ))
    have he : S (j+1) - S j = g m - g 0 := by
      rw [← sum_range_sub g m]
      dsimp only [S]
      rw [← sum_sub_distrib, Int.Icc_eq_finset_map, sum_map]
      refine sum_congr rfl fun k _ => ?_
      change f ((lo + (k:ℤ)) + ((j+1:ℕ):ℤ)) - _ = f (lo + ((k+1:ℕ):ℤ) + (j:ℤ)) - _
      congr 2
      push_cast; ring
    rw [he]
    exact (norm_sub_le ..).trans (by dsimp only [g]; linarith [hf (lo + (m:ℤ) + j), hf (lo + (0:ℕ) + j)])
  have ht := calc ‖S q - S 0‖ = ‖∑ j ∈ range q, (S (j+1) - S j)‖ := by rw [sum_range_sub]
                  _ ≤ ∑ j ∈ range q, ‖S (j+1) - S j‖ := norm_sum_le ..
                  _ ≤ ∑ _j ∈ range q, (2:ℝ) := sum_le_sum fun j _ => step j
                  _ = 2 * (q:ℝ) := by simp [mul_comm]
  simpa [S] using ht

/-- The linear coefficient can be tested on the very same denominator as the quadratic
coefficient. The shift by `q` is compared without splitting the sum into progressions. -/
theorem linear_return {X q : ℕ} {lo hi : ℤ} {a b : ℝ} (hqx : q ≤ X)
    (hs : (Icc lo hi).card ≤ X) (hb : ∀ n ∈ Icc lo hi, |n| ≤ (X:ℤ)) (z : ℤ) :
    4 * |(q:ℝ)*b - round ((q:ℝ)*b)| * ‖∑ n ∈ Icc lo hi, E (a*(n:ℝ)^2+b*n)‖ ≤
      2*(q:ℝ) + 24 * (|(q:ℝ)*a-z| *(X:ℝ)^2) := by
  let f (n:ℤ) := E (a*(n:ℝ)^2+b*n)
  let I := Icc lo hi
  set r := ((q:ℝ)*a-z)
  have hp (n:ℤ) : E ((q:ℝ)*b) * f n - f (n+q) =
      (1 - E ((2*(n:ℝ)+q)*r)) * (E ((q:ℝ)*b) * f n) := by
    simp only [sub_mul, one_mul, sub_right_inj]
    dsimp only [f,r]
    rw [← E_add, ← E_add]
    have he : a * ((n+(q:ℤ):ℤ):ℝ)^2 + b * ((n+(q:ℤ):ℤ):ℝ) =
        (2*(n:ℝ)+q)*((q:ℝ)*a-z)+((q:ℝ)*b+(a*(n:ℝ)^2+b*n)) + (((2*n+(q:ℤ))*z:ℤ):ℝ) := by
      push_cast; ring
    rw [he, E_add_int]
  have hterm (n:ℤ) (hn:n∈I) : ‖E ((q:ℝ)*b) * f n - f (n+q)‖ ≤ 24*(X:ℝ)* |r| := by
    rw [hp, norm_mul, norm_mul, norm_E, show ‖f n‖ = 1 from norm_E _, norm_sub_rev, one_mul, mul_one]
    refine (E_chord_upper _).trans ?_
    have hn' : |(n:ℝ)| ≤ X := by exact_mod_cast hb n hn
    have hq' : (q:ℝ) ≤ X := by exact_mod_cast hqx
    have hm : |2*(n:ℝ)+q| ≤ 3*X := calc
      _ ≤ |2*(n:ℝ)| + |(q:ℝ)| := abs_add_le ..
      _ ≤ 3*X := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)]; linarith
    rw [abs_mul]
    calc 2 * Real.pi * (|2*(n:ℝ)+q| * |r|) ≤ (2*4) * (3*(X:ℝ)* |r|) := by gcongr; exact Real.pi_lt_four.le
         _ = _ := by ring
  have ha : ‖E ((q:ℝ)*b)*(∑ n ∈ I, f n) - ∑ n ∈ I, f (n+q)‖ ≤ 24 * (|r| *(X:ℝ)^2) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le ..).trans ((sum_le_sum hterm).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    calc _ ≤ (X:ℝ) * (24*(X:ℝ)* |r|) := by gcongr
         _ = _ := by ring
  have hf (n:ℤ) : ‖f n‖ ≤ 1 := (norm_E _).le
  have hδ := sum_shift_boundary f hf lo hi q
  have hδ' := (norm_sub_le_norm_sub_add_norm_sub (E ((q:ℝ)*b)*(∑ n ∈ I, f n)) (∑ n ∈ I, f (n+q)) (∑ n ∈ I, f n)).trans (add_le_add ha hδ)
  have hz := mul_le_mul_of_nonneg_right (E_chord_lower_round ((q:ℝ)*b)) (norm_nonneg (∑ n ∈ I,f n))
  rw [← norm_mul, sub_mul, one_mul] at hz
  exact hz.trans (hδ'.trans_eq (add_comm ..))

/-- Explicit positive common denominator for near-maximal quadratic interval sums. -/
theorem intervalLaw : IntervalLaw := by
  intro X K lo hi a b c hK hX hcard hbound hbig
  have hKpos : 0 < K := by omega
  have hxpos : 0 < X := lt_of_lt_of_le (by positivity : 0 < K^8) hX
  have hKr : (8:ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ K := by linarith
  set S := ∑ n ∈ Icc lo hi, E (a*(n:ℝ)^2+b*n)
  have hbig' : (X:ℝ) ≤ (K:ℝ) * ‖S‖ := by
    simpa only [E_add _ c, ← sum_mul, norm_mul, norm_E, mul_one, S] using hbig
  obtain ⟨T,hsub,hd,hhits⟩ := many_lags_explicit hxpos hcard hbig'
  have hrm : 128 ≤ K^4 := (by decide : 128 ≤ 8^4).trans (Nat.pow_le_pow_left hK 4)
  have hspace : 8*(4*K^2)^2 ≤ X := calc
    _ = 128*K^4 := by ring
    _ ≤ K^4 * K^4 := Nat.mul_le_mul_right _ hrm
    _ = K^8 := by ring
    _ ≤ X := hX
  have hhit' (h:ℤ) (hh:h∈T) : ∃ z:ℤ, |(h:ℝ)*(2*a)-z| * (X:ℝ) ≤ ((4*K^2:ℕ):ℝ) := by
    obtain ⟨z,hz⟩ := hhits h hh
    use z
    push_cast; nlinarith only [hz, sq_nonneg (K:ℝ)]
  obtain ⟨j,hj,hj',z,hz⟩ := return_of_many_hits_explicit (by positivity : 0 < 4*K^2) hspace hsub hd hhit'
  let q := 2*j
  have hq' : q ≤ K^4 := calc
    _ ≤ 2*(2*(4*K^2)) := Nat.mul_le_mul_left _ hj'
    _ = 16*K^2 := by ring
    _ ≤ K^2*K^2 := Nat.mul_le_mul_right _ ((by decide : 16 ≤ 8^2).trans (Nat.pow_le_pow_left hK 2))
    _ = _ := by ring
  have hqa : |(q:ℝ)*a-z| *(X:ℝ)^2 ≤ (K:ℝ)^13 := calc
    _ = |(j:ℝ)*(2*a)-z| *(X:ℝ)^2 := by dsimp only [q]; push_cast; ring_nf
    _ ≤ 40*((4*K^2:ℕ):ℝ)^4 := hz
    _ = 10240*(K:ℝ)^8 := by push_cast; ring
    _ ≤ (K:ℝ)^5 * K^8 := mul_le_mul_of_nonneg_right (by calc
      (10240:ℝ) ≤ (8:ℝ)^5 := by norm_num
      _ ≤ _ := by gcongr) (by positivity)
    _ = _ := by ring
  refine ⟨q, by dsimp [q]; omega, hq', ⟨z,hqa⟩, round ((q:ℝ)*b), ?_⟩
  have h4 : K^4 ≤ K^8 := Nat.pow_le_pow_right hKpos (by decide)
  have hl := linear_return (a:=a) (b:=b) (hq'.trans (h4.trans hX)) hcard hbound z
  change 4 * |(q:ℝ)*b - round ((q:ℝ)*b)| * ‖S‖ ≤ _ at hl
  let d := |(q:ℝ)*b - round ((q:ℝ)*b)|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hqf : (q:ℝ) ≤ (K:ℝ)^13 := (show (q:ℝ)≤(K:ℝ)^4 by exact_mod_cast hq').trans (pow_le_pow_right₀ hK1 (by decide))
  have hT : 4*d*‖S‖ ≤ 26*(K:ℝ)^13 := by dsimp only [d]; linarith only [hl,hqf,hqa]
  calc d*(X:ℝ) ≤ d*((K:ℝ)*‖S‖) := mul_le_mul_of_nonneg_left hbig' hd0
       _ ≤ K*(26*(K:ℝ)^13) := by
          rw [mul_left_comm d]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          linarith only [hT, mul_nonneg hd0 (norm_nonneg S)]
       _ ≤ K*((K:ℝ)^2 * K^13) := by gcongr; calc
                                          (26:ℝ) ≤ 8^2 := by norm_num
                                          _ ≤ _ := by gcongr
       _ = _ := by ring

end E773.Weyl25
