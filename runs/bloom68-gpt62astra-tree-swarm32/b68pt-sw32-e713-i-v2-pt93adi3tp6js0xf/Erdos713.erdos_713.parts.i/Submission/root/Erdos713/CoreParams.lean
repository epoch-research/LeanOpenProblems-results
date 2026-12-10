import Submission.Erdos713.BoolNetCommon

/-! Quantitative changes of scale when passing to a large minimum-degree core. -/

namespace Erdos713.BoolNet

/-- For fixed peeling parameter `K`, the defect and edge errors stay small when the surviving
core of size `m` is measured on the scale `sqrt m`. -/
theorem coreParams (K : ℕ) (η : ℝ) (hη : 0 < η) (_ : η ≤ 1/10) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ q0 : ℝ, 1 ≤ q0 ∧
    ∀ q n m E D : ℝ, q0 ≤ q → (1-δ)*q^2 ≤ n → n ≤ (1+δ)*q^2 → m ≤ n →
      (1-δ)*n*q - 2*(K:ℝ)*n ≤ E → E ≤ m*((1+δ)*q) → D ≤ δ*n^2+(K:ℝ)^2*n →
      (1-η)*n ≤ m ∧ (1-η)*q ≤ Real.sqrt m ∧ Real.sqrt m ≤ (1+η)*q ∧
      10^85 ≤ Real.sqrt m ∧ (1+δ)*q ≤ 2*Real.sqrt m ∧
      (1-1/10^80)*m*Real.sqrt m ≤ E ∧ D ≤ m^2/10^80 := by
  let δ := min ((1:ℝ)/10^90) (η/10)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδcap : δ ≤ 1/10^90 := min_le_left _ _
  have hδrel : δ ≤ η/10 := min_le_right _ _
  let q0 := 10^86 + (2*(K:ℝ)+(K:ℝ)^2)/δ
  have hq0 : 10^86 ≤ q0 := le_add_of_nonneg_right (by positivity)
  refine ⟨δ, hδ, by linarith only [hδcap], q0, by linarith only [hq0], ?_⟩
  intro q n m E D hq hnl hnu hmn hEl hEu hD
  have hqHigh := hq0.trans hq
  have hqpos : 0 < q := by linarith only [hqHigh]
  have hKq : 2*(K:ℝ)+(K:ℝ)^2 ≤ δ*q := by
    rw [mul_comm δ q]
    apply (div_le_iff₀ hδ).mp
    exact (le_add_of_nonneg_left (by norm_num : 0 ≤ (10:ℝ)^86)).trans hq
  have hK1 : 2*(K:ℝ) ≤ δ*q := (le_add_of_nonneg_right (sq_nonneg (K:ℝ))).trans hKq
  have hqn : q ≤ n := calc
    _ ≤ (1/2:ℝ)*q^2 := by nlinarith only [mul_nonneg hqpos.le (show 0 ≤ q-2 by linarith only [hqHigh])]
    _ ≤ (1-δ)*q^2 := mul_le_mul_of_nonneg_right (by linarith only [hδcap]) (sq_nonneg q)
    _ ≤ _ := hnl
  have hn : 0 ≤ n := hqpos.le.trans hqn
  have hK2 : (K:ℝ)^2 ≤ δ*n := calc
    _ ≤ 2*(K:ℝ)+(K:ℝ)^2 := le_add_of_nonneg_left (by positivity)
    _ ≤ δ*q := hKq
    _ ≤ _ := mul_le_mul_of_nonneg_left hqn hδ.le
  have hlE : (1-2*δ)*n*q ≤ E := by
    linarith only [hEl,mul_le_mul_of_nonneg_right hK1 hn]
  have hb : (1-2*δ)*n ≤ m*(1+δ) := by
    apply le_of_mul_le_mul_right _ hqpos
    simpa only [mul_assoc] using hlE.trans hEu
  have hm3 : (1-3*δ)*n ≤ m := by
    linarith only [hb,mul_le_mul_of_nonneg_right hmn hδ.le]
  have hhalf : (1/2:ℝ)*n ≤ m :=
    (mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-3*δ by linarith only [hδcap]) hn).trans hm3
  have hm0 : 0 ≤ m := (mul_nonneg (by norm_num) hn).trans hhalf
  have hm4 : (1-4*δ)*q^2 ≤ m := calc
    _ ≤ (1-3*δ)*((1-δ)*q^2) := by nlinarith only [mul_nonneg (sq_nonneg δ) (sq_nonneg q)]
    _ ≤ (1-3*δ)*n := mul_le_mul_of_nonneg_left hnl (by linarith only [hδcap])
    _ ≤ m := hm3
  have hslo : (1-4*δ)*q ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show (1-4*δ)^2 ≤ 1-4*δ by
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1-4*δ by linarith only [hδcap])]) (sq_nonneg q)).trans hm4
  have hshi : Real.sqrt m ≤ (1+δ)*q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow]
    exact (hmn.trans hnu).trans (mul_le_mul_of_nonneg_right (show 1+δ ≤ (1+δ)^2 by
      nlinarith only [hδ.le, sq_nonneg δ]) (sq_nonneg q))
  suffices (1-1/10^80)*m*Real.sqrt m ≤ E ∧ D ≤ m^2/10^80 by
    refine ⟨?_, ?_, ?_, ?_, ?_, this⟩
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hδrel,hδ.le]) hn).trans hm3
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hδrel,hδ.le]) hqpos.le).trans hslo
    · exact hshi.trans (mul_le_mul_of_nonneg_right (by linarith only [hδrel,hδ.le]) hqpos.le)
    · have h := (mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1-4*δ by linarith only [hδcap]) hqpos.le).trans hslo
      linarith only [h,hqHigh]
    · have h := mul_le_mul_of_nonneg_right (show 1+δ ≤ 2*(1-4*δ) by linarith only [hδcap]) hqpos.le
      linarith only [h,hslo]
  constructor
  · have ht : 0 ≤ (1:ℝ)-1/10^80 := by norm_num
    calc
      _ ≤ (1-1/10^80)*n*((1+δ)*q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmn ht) hshi (Real.sqrt_nonneg _) (mul_nonneg ht hn)
      _ = ((1-1/10^80)*(1+δ))*n*q := by ring
      _ ≤ (1-2*δ)*n*q := by
        apply mul_le_mul_of_nonneg_right _ hqpos.le
        apply mul_le_mul_of_nonneg_right _ hn
        linarith only [hδcap,hδ.le]
      _ ≤ E := hlE
  · have hnsq : n^2 ≤ (2*m)^2 := (sq_le_sq₀ hn (by positivity)).mpr (by linarith only [hhalf])
    calc
      _ ≤ 2*δ*n^2 := by linarith only [hD, mul_le_mul_of_nonneg_right hK2 hn]
      _ ≤ 2*δ*(2*m)^2 := mul_le_mul_of_nonneg_left hnsq (by positivity)
      _ = 8*δ*m^2 := by ring
      _ ≤ ((1:ℝ)/10^80)*m^2 := mul_le_mul_of_nonneg_right (by linarith only [hδcap]) (sq_nonneg m)
      _ = _ := by ring

end Erdos713.BoolNet
