import Submission.E773.PolarAPI
import Submission.E773.PolarSharpen

/-! Specialize two-multiplier sharpening to the polarization budgets. -/

namespace E773.Polar7

/-- Products of two positive offsets give natural multipliers without truncation. -/
private theorem multiplier_bounds {R : ℕ} {x y : ℤ} (hx : x ∈ pos R) (hy : y ∈ pos R) :
    ((2 * x * y).toNat : ℤ) = 2 * x * y ∧
    1 ≤ (2 * x * y).toNat ∧ (2 * x * y).toNat ≤ 2 * R ^ 2 := by
  obtain ⟨hx₁, hxR⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy₁, hyR⟩ := Finset.mem_Icc.mp hy
  have hp : 0 < 2 * x * y := mul_pos (mul_pos (by decide) (by omega)) (by omega)
  have hu : 2 * x * y ≤ 2 * (R : ℤ) ^ 2 := by
    rw [mul_assoc, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hxR hyR (by omega) (Int.natCast_nonneg R))
      (by decide)
  exact ⟨Int.toNat_of_nonneg hp.le, by omega, Int.toNat_le.mpr (by exact_mod_cast hu)⟩

/-- Multiplying the two gap inequalities pays for `M²` at the long multiplier. -/
private theorem long_lower {L M Q : ℕ} {m n : ℤ} (hm : (M : ℤ) ≤ (L : ℤ) * m)
    (hn : (M : ℤ) ≤ (L : ℤ) * n) (hQ : (Q : ℤ) = 2 * m * n) : M ^ 2 ≤ L ^ 2 * Q := by
  have hprod := mul_le_mul hm hn (Int.natCast_nonneg M) ((Int.natCast_nonneg M).trans hm)
  have h : (M : ℤ) ^ 2 ≤ (L : ℤ) ^ 2 * Q := by
    rw [hQ]
    nlinarith only [hprod, sq_nonneg (M : ℤ)]
  exact_mod_cast h

/-- Either raw fit has numerator at most `4 * (3*M) * (6*M) = 72*M²`. -/
private theorem raw_budget {P M K V R : ℕ} {v x y : ℤ} (hv : v ∈ pos V)
    (hx : x ∈ pos R) (hy : y ∈ pos R) (hV : V ≤ M) (hR : R ≤ M) (hK : 72 ≤ K) :
    4 * ((↑|v| : ℝ) + ↑|x| + ↑|y|) * (6 * M / P) ≤ (K : ℝ) * M ^ 2 / P := by
  have bound {N : ℕ} {z : ℤ} (hz : z ∈ pos N) (hN : N ≤ M) : (↑|z| : ℝ) ≤ M := by
    obtain ⟨hz₁, hzN⟩ := Finset.mem_Icc.mp hz
    rw [abs_of_nonneg (by omega : 0 ≤ z)]
    exact_mod_cast hzN.trans (Int.ofNat_le.mpr hN)
  calc
    _ ≤ 4 * ((M : ℝ) + M + M) * (6 * M / P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (bound hv hV) (bound hx hR)) (bound hy hR)) (by norm_num))
        (by positivity)
    _ = 72 * (M : ℝ) ^ 2 / P := by ring
    _ ≤ _ := by gcongr; exact_mod_cast hK

/-- Sharpen at `K = J^323`, retaining every column and its original carrier point. -/
theorem finishLaw : FinishLaw := by
  intro J M S P v s t m n k F Z B a b a' b' hJ hJS hSM hM hP hv hs ht hm hMm hn hMn
    hF hd hB herr
  let K := J ^ 323
  have mono {i j : ℕ} (h : i ≤ j) : J ^ i ≤ J ^ j := Nat.pow_le_pow_right (by omega) h
  have h72 : 72 ≤ K := (by decide : 72 ≤ (2 : ℕ) ^ 7).trans <|
    (Nat.pow_le_pow_left hJ 7).trans (mono (by decide : 7 ≤ 323))
  have h250 : (J ^ 125) ^ 2 = J ^ 250 := (pow_mul J 125 2).symm
  have hK6 : K ^ 6 = J ^ 1938 :=
    (pow_mul J 323 6).symm.trans (congrArg (J ^ ·) (by decide : 323 * 6 = 1938))
  obtain ⟨hqCast, hq₁, hqU⟩ := multiplier_bounds hs ht
  obtain ⟨hQCast, hQ₁, hQU⟩ := multiplier_bounds hm hn
  have hqK : (2 * s * t).toNat ≤ K := calc
    _ ≤ 2 * (J ^ 125) ^ 2 := hqU
    _ = 2 * J ^ 250 := by rw [h250]
    _ ≤ J ^ 250 * J := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hJ
    _ = J ^ 251 := (pow_succ J 250).symm
    _ ≤ K := mono (by decide : 251 ≤ 323)
  have hMQ : M ^ 2 ≤ K * (2 * m * n).toNat := calc
    _ ≤ (J ^ 125) ^ 2 * (2 * m * n).toNat := long_lower hMm hMn hQCast
    _ ≤ _ := Nat.mul_le_mul_right _ (h250.le.trans (mono (by decide : 250 ≤ 323)))
  have es := raw_budget (P := P) hv hs ht hSM (hJS.trans hSM) h72
  have el := raw_budget (P := P) hv hm hn hSM le_rfl h72
  obtain ⟨q, hq, hqB, α, β, hfit⟩ := sharpen (K := K) ((by decide : 2 ≤ 72).trans h72)
    (by simpa only [hK6] using hM) (by simpa only [hK6] using hP) hF hd hq₁ hqK hMQ hQ₁ hQU
    Z a b a' b'
    (fun j hj => by rw [hqCast]; exact (herr j hj).1.trans es)
    (fun j hj => by rw [hQCast]; exact (herr j hj).2.trans el)
  rw [hK6] at hqB hfit
  have hKB : K ≤ J ^ 1938 := mono (by decide : 323 ≤ 1938)
  exact ⟨q, hq, hqB, α, β, F, hF, hd.trans (Nat.mul_le_mul_right _ hKB),
    fun e he => ⟨Z e, hB e he, hfit e he⟩⟩

end E773.Polar7
