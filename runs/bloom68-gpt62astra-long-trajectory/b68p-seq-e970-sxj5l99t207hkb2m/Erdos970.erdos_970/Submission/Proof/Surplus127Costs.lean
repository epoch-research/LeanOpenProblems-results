import Submission.Proof.Surplus127Norm
import Submission.Proof.Surplus127Family

/-! Finite costs, including the original right-column multiplicities. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 Brun
noncomputable section
namespace Family
variable (F : Family)

theorem cap_le : (F.cap:ℝ) ≤ 2*F.X*F.W := Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) F.X_nonneg) (zero_le_one.trans F.hW))

theorem left_bound (d : ℕ) : |F.left d| ≤ 2*(phiMass (ordinary F.cap))^2 := calc
  _ ≤ |flat F.O d| + |flat F.J d| := abs_add_le ..
  _ ≤ _ := by linarith only [flat_bound (F.Osub.trans (fun _ => F.mem_cap)) d,flat_bound (fun _ => F.mem_cap) d]

/-- `|v_d| ≪ (log N)^2`, uniformly in all masks, including the endpoint `cap=0`. -/
theorem left_log_bound : ∃ C > (0:ℝ), ∀ (F : Family) (N : ℕ), F.cap ≤ N → 1 ≤ Real.log N →
    ∀ d, |F.left d| ≤ C*(Real.log N)^2 := by
  obtain ⟨C,hC,hh⟩ := ordinary_bounds
  refine ⟨2*(1+C)^2,by positivity,fun F N hn hL d => ?_⟩
  by_cases hc : 0 < F.cap
  · have up := (hh F.cap hc).2.trans (add_le_add_left (Real.log_le_log (Nat.cast_pos.mpr hc) (Nat.cast_le.mpr hn)) C)
    have up' : phiMass (ordinary F.cap) ≤ (1+C)*Real.log N := by nlinarith only [up,mul_le_mul_of_nonneg_left hL hC.le]
    calc _ ≤ _ := F.left_bound d
         _ ≤ 2*((1+C)*Real.log N)^2 := by gcongr; exact sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
         _ = _ := by ring
  · have he : F.cap = 0 := by omega
    have h := F.left_bound d; have hh : phiMass (ordinary F.cap) = 0 := by simp [he,phiMass,ordinary]
    rw [hh] at h; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at h
    exact h.trans (by positivity)

theorem ord_cost : ∑ i ∈ F.ordI, |F.coeff (.inl i)| ≤ (8*(F.Z:ℝ))^2 := by
  have h := (flat_l1 F.O (divs F.O) (fun _ hj => F.sf (F.Osub hj))).trans (cost_le (show F.O ⊆ ordinary F.Z from Subset.rfl))
  rw [ordI,sum_product]; simp only [coeff,abs_mul,← mul_sum,← sum_mul,← sq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h 2

theorem left_cost : ∑ d ∈ divs F.J, |F.left d| ≤ 16*(F.cap:ℝ) := by
  have hO := (flat_l1 F.O (divs F.J) (fun _ hj => F.sf (F.Osub hj))).trans (cost_le (F.Osub.trans (fun _ => F.mem_cap)))
  have hJ := (flat_l1 F.J (divs F.J) (fun _ => F.sf)).trans (cost_le (fun _ => F.mem_cap))
  apply (sum_le_sum (fun d (_ : d ∈ divs F.J) => abs_add_le (flat F.O d) (flat F.J d))).trans
  rw [sum_add_distrib]; linarith only [hO,hJ]

theorem right_cost : ∑ a ∈ F.names, columnCost (F.rest a) * columnCost (F.block a) ≤ 8*(F.cap:ℝ) := by
  have hh := cost_le (F.Asub.trans (fun _ => F.mem_cap)); rw [F.name_sum] at hh
  convert hh using 1
  apply sum_congr rfl; intro a ha; rw [F.factor ha,columnCost_mul (F.factor ha ▸ F.name_sf ha)]

theorem mix_cost : ∑ i ∈ F.mixI, |F.coeff (.inr i)| ≤ 128*(F.cap:ℝ)^2 := by
  rw [mixI,sum_sigma,sum_product]; simp only [sum_product,coeff,abs_mul,mul_assoc,← mul_sum,← sum_mul]
  calc _ ≤ (16*(F.cap:ℝ)) * (8*(F.cap:ℝ)) := by
             apply mul_le_mul F.left_cost F.right_cost (sum_nonneg fun a _ => mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)
       _ = _ := by ring

/-- The total one-norm (not the number of retained groups) is uniform in
all banks and in the forced-prime choice. For X=√T this is `768 T W²`. -/
theorem total_cost : ∑ i ∈ F.indices, |F.coeff i| ≤ 768*F.X^2*F.W^2 := by
  rw [indices,sum_disjSum]
  have hc := F.cap_le
  have hz : (F.Z:ℝ) ≤ 2*F.X*F.W := F.hZ.trans (by nlinarith only [F.X_nonneg,mul_le_mul_of_nonneg_left F.hW F.X_nonneg])
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg F.Z) hz 2
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg F.cap) hc 2
  linarith only [F.ord_cost,F.mix_cost,h₁,h₂]

end Family
end
end Erdos970.Research.Surplus127
