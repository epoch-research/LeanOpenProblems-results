import Submission.Proof.Surplus127Costs
import Submission.Proof.Surplus127Poles

/-! Exact grouping data for the unnormalized parent: fixed coefficient,
positive moving tariff, canonical ordering and the optional `1/t` length gain. -/
namespace Erdos970.Research.Surplus127
open Finset Supply126 ClassSmooth126
noncomputable section
namespace Family
variable (F : Family)

def fixedCoeff (d e f t : ℕ) : ℝ := F.left d * single f e * single t t * (-1:ℝ)^(F.r+1)

theorem coeff_factor {a : Name} (ha : a ∈ F.names) (d e : ℕ) :
    F.coeff (.inr ⟨(d,a),e,F.block a⟩) = F.fixedCoeff d e (F.rest a) a.2.1 *
      (pole a.1 * ((slots F.S F.r a.2.2).map pole).prod) := by
  dsimp only [coeff,fixedCoeff]; rw [F.pole_factor ha]; ring

theorem rest_weight {a : Name} (ha : a ∈ F.names) {e : ℕ} (he : e ∈ (F.rest a).divisors) :
    |single (F.rest a) e| ≤ phiMass (ordinary F.cap) := by
  have hf := (F.factor_spec ha).2.1
  have fj : F.rest a ∣ column a := F.factor ha ▸ dvd_mul_right (F.rest a) (F.block a)
  exact (abs_single ..).le.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hf.ne_zero.bot_lt (Nat.dvd_of_mem_divisors he))) (Nat.cast_nonneg _)).trans
    (ratio_le_mass hf ((Nat.le_of_dvd (F.name_sf ha).ne_zero.bot_lt fj).trans (F.le_cap (F.name_mem ha)))))

theorem defect_weight {a : Name} (ha : a ∈ F.names) : |single a.2.1 a.2.1| ≤ 2 := by
  rcases F.defect_cases ha with h | ⟨_,h⟩
  · rw [h]; norm_num [single,sign]
  · rw [full_prime h,abs_neg,abs_of_nonneg (show 0≤pole a.2.1 by unfold pole; positivity)]; exact pole_le _

theorem fixedCoeff_bound {a : Name} (ha : a ∈ F.names) (d : ℕ) {e : ℕ} (he : e ∈ (F.rest a).divisors) :
    |F.fixedCoeff d e (F.rest a) a.2.1| ≤ 4*(phiMass (ordinary F.cap))^3 := by
  simp only [fixedCoeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  have hh := mul_le_mul (mul_le_mul (F.left_bound d) (F.rest_weight ha he) (abs_nonneg _) (by positivity)) (F.defect_weight ha) (abs_nonneg _) (by
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
  linarith only [hh]

/-- Logarithmic prefactor bound; absolute constant independent of the masks. -/
theorem fixedCoeff_log_bound : ∃ C > (0:ℝ), ∀ (F : Family) (N : ℕ), F.cap ≤ N → 1 ≤ Real.log N →
    ∀ a ∈ F.names, ∀ d, ∀ e ∈ (F.rest a).divisors, |F.fixedCoeff d e (F.rest a) a.2.1| ≤ C*(Real.log N)^3 := by
  obtain ⟨C,hC,up⟩ := ordinary_bounds
  refine ⟨4*(1+C)^3,by positivity,fun F N hn hL a ha d e he => ?_⟩
  have hc := (F.name_sf ha).ne_zero.bot_lt.trans_le (F.le_cap (F.name_mem ha))
  have hb := (up F.cap hc).2.trans (add_le_add_left (Real.log_le_log (Nat.cast_pos.mpr hc) (Nat.cast_le.mpr hn)) C)
  have hm : phiMass (ordinary F.cap) ≤ (1+C)*Real.log N := by nlinarith only [hb,mul_le_mul_of_nonneg_left hL hC.le]
  calc _ ≤ _ := F.fixedCoeff_bound ha d he
       _ ≤ 4*((1+C)*Real.log N)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hm _) (by norm_num)
       _ = _ := by ring

/-- Inverse to the designation on actual rows: numerically identical
(q,t,f,ordered slots) cannot denote two different occurrences. -/
theorem name_ext {a a' : Name} (ha : a ∈ F.names) (ha' : a' ∈ F.names) (hq : a.1=a'.1) (ht : a.2.1=a'.2.1)
    (hf : F.rest a=F.rest a') (hs : slots F.S F.r a.2.2 = slots F.S F.r a'.2.2) : a=a' := by
  have en {b : Name} (hh : b ∈ F.names) := eligible_name F.X_nonneg hh
  have rec' {b : Name} (hh : b ∈ F.names) : F.rest b * (slots F.S F.r b.2.2).prod = b.2.2 := (slots_spec F.banks.slotPrime (en hh).many (en hh).sf).2.2.2.1
  exact Prod.ext hq (Prod.ext ht ((rec' ha).symm.trans (by rw [hf,hs,rec' ha'])))

theorem name_length {a : Name} (ha : a ∈ F.names) :
    ((F.rest a:ℕ):ℝ) * ((F.slotProd a:ℕ):ℝ) * a.2.1 * base a.1 ≤ F.X * F.W := by
  obtain ⟨_,ht,hv⟩ := mem_names.mp ha
  have el := eligible_name F.X_nonneg ha
  have hz : 0 ≤ F.X/(base a.1:ℝ)/a.2.1 := by have := F.X_nonneg; positivity
  have up := ((mem_annulus hz).mp hv).2.1
  have ht0 : (0:ℝ)<a.2.1 := Nat.cast_pos.mpr (F.banks.pole_pos ht)
  have hq0 : (0:ℝ)<base a.1 := Nat.cast_pos.mpr (base_pos _)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up ht0.le) hq0.le
  rw [← Nat.cast_mul,show F.rest a * F.slotProd a = a.2.2 from (slots_spec F.banks.slotPrime el.many el.sf).2.2.2.1]
  apply hh.trans_eq; field_simp

end Family
end
end Erdos970.Research.Surplus127
