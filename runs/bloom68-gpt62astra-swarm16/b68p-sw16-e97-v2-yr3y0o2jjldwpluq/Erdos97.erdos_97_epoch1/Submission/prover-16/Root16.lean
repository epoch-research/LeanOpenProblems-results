import Submission.Int16
import Submission.ApproxRoot
/-! Existential certificate for the exact real coordinates, from the integer bounds. -/
namespace E97Cert
set_option maxHeartbeats 1000000
open Matrix

private theorem divdot (f v : n → ℤ) (d e : ℝ) :
    ∑ j, ((f j : ℝ) / d) * ((v j : ℝ) / e) = (↑(∑ j, f j * v j) : ℝ) / (d * e) := by
  push_cast
  simp only [div_mul_div_comm, Finset.sum_div]

private theorem absRows (f : n → ℤ) (d : ℝ) (hd : 0 ≤ d) :
    ∑ j, |(f j:ℝ) / d| = (↑(∑ j, |f j|) : ℝ) / d := by
  push_cast
  simp only [abs_div, abs_of_nonneg hd, Finset.sum_div]

/-- Certified coordinates of the 29 group-orbit representatives (axis coordinates shared). -/
theorem root_exists16 : ∃ t : n → ℝ, (∀ i, |t i - (C i:ℝ) / 2^96| ≤ (1:ℝ)/2^70) ∧
    ∀ i, (∑ j, (H i j:ℝ) * t j)^2 + 3*(∑ j, (L i j:ℝ) * t j)^2 = 4 := by
  let c : n → ℝ := fun i => (C i:ℝ)/2^96
  let A : Matrix n n ℝ := fun i j => H i j
  let B : Matrix n n ℝ := fun i j => L i j
  let K : Matrix n n ℝ := fun i j => (U i j:ℝ)/2^120
  have hAH (i : n) : (A *ᵥ c) i = (HC i:ℝ)/2^96 := by
    change (∑ j, (H i j:ℝ)*((C j:ℝ)/_)) = _
    simpa only [div_one, one_mul] using (divdot (H i) C 1 (2^96)).trans (by rw [hHC, one_mul])
  have hBL (i : n) : (B *ᵥ c) i = (LC i:ℝ)/2^96 := by
    change (∑ j, (L i j:ℝ)*((C j:ℝ)/_)) = _
    simpa only [div_one, one_mul] using (divdot (L i) C 1 (2^96)).trans (by rw [hLC, one_mul])
  have hJ (i j : n) : ApproxRoot.jac A B c i j = (IJ i j:ℝ)/2^96 := by
    rw [ApproxRoot.jac, hAH, hBL, irJ]; dsimp only [A,B]; push_cast; ring
  have hF (i : n) : ApproxRoot.residual A B c i = (IF i:ℝ)/2^192 := by
    rw [ApproxRoot.residual, hAH, hBL, irF]; push_cast; ring
  have hA (i : n) : ∑ j, |A i j| ≤ 6 := by dsimp only [A]; exact_mod_cast (irH i)
  have hB (i : n) : ∑ j, |B i j| ≤ 4 := by dsimp only [B]; exact_mod_cast (irL i)
  have hK (i : n) : ∑ j, |K i j| ≤ 2^37 := by
    change (∑ j, |(U i j:ℝ)/2^120|) ≤ _
    rw [absRows _ _ (by positivity), div_le_iff₀ (by positivity)]
    have h : (↑(∑ j, |U i j|) : ℝ) ≤ 2^157 := by exact_mod_cast irU i
    exact h.trans (by norm_num)
  have herr (i j : n) : |(1 - K * ApproxRoot.jac A B c) i j| ≤ 1 / 224 := by
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]; simp_rw [hJ]
    change |(if i=j then (1:ℝ) else 0) - ∑ k, ((U i k:ℝ)/2^120) * ((IJ k j:ℝ)/2^96)| ≤ _
    rw [divdot (U i) (fun k => IJ k j), show (2:ℝ)^120 * 2^96 = 2^216 by norm_num]
    let Q : ℤ := (if i=j then 2^216 else 0) - ∑ k, U i k * IJ k j
    have hz : 224*|Q| ≤ (2:ℤ)^216 := irErr i j
    have he : 224 * |(Q:ℝ)| ≤ 2^216 := by exact_mod_cast hz
    have eq : (if i=j then (1:ℝ) else 0) - (↑(∑ k, U i k * IJ k j) : ℝ) / 2^216 = (Q:ℝ)/2^216 := by
      dsimp [Q]; split_ifs <;> push_cast <;> ring
    rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2^216),div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]; exact he
  have hE (i : n) : ∑ j, |(1 - K * ApproxRoot.jac A B c) i j| ≤ 1 / 4 := by
    calc _ ≤ ∑ _j : n, (1:ℝ)/224 := Finset.sum_le_sum (fun j _ => herr i j)
         _ = 1 / 4 := by norm_num [n]
  have hr (i : n) : |(K *ᵥ ApproxRoot.residual A B c) i| ≤ (1 / 2^70)/2 := by
    rw [Matrix.mulVec,dotProduct]; simp_rw [hF]
    change |∑ j, ((U i j:ℝ)/2^120) * ((IF j:ℝ)/2^192)| ≤ _
    rw [divdot (U i) IF, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2^120*2^192), div_le_iff₀ (by positivity)]
    have h : |(↑(∑ j, U i j * IF j) : ℝ)| ≤ 2^241 := by exact_mod_cast irCorr i
    exact h.trans (by norm_num)
  exact ApproxRoot.square_root A B K c (1/2^70) (2^37) (1/4) 6 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hA hB hK hE hr (by norm_num)
end E97Cert
