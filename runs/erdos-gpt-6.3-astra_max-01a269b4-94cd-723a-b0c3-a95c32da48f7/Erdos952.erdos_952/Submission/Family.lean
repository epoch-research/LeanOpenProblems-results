import Submission.StartData
import Submission.Variance
import Submission.PrimeMass
/-! Thick dyadic prime bands of large total reciprocal mass at a common scale. -/
noncomputable section
namespace Moat.Start
open Finset Filter
open scoped BigOperators

set_option autoImplicit false

private lemma poly_le_dyadic (a d : ℕ) : ∀ᶠ u : ℕ in atTop, (a*u)^d ≤ 2^u := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (by norm_num : (1:ℝ) < 2)
  filter_upwards [(h.const_mul_left ((a:ℝ)^d)).eventuallyLE] with u hu
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hu
  rw [mul_pow]
  exact_mod_cast hu

/-- Choose the window of slots at a common scale, with room to discard thin bands. -/
private lemma band_window (K C A : ℕ) (hK : 1 ≤ K) :
    ∃ h H : ℕ, 100 ≤ h ∧ K ≤ 2^h ∧ A ≤ H ∧ C*H ≤ 2^h ∧
      ∀ j ∈ Ico H (C*H), Ready K j h := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ready K hK)
  obtain ⟨u, hu, hsmall⟩ := ((eventually_ge_atTop (A+B+C+K+100)).and
    (poly_le_dyadic (10^60*2) 50)).exists
  have hu₂ : u ≤ 2^u := Nat.lt_two_pow_self.le
  have hhigh : C * 2^u ≤ (2:ℕ)^(2*u) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨2*u, 2^u, by omega, (show K ≤ 2*u by omega).trans Nat.lt_two_pow_self.le,
    by omega, hhigh, ?_⟩
  intro j hj
  rw [mul_assoc] at hsmall
  exact hB (2*u) (by omega) j (hsmall.trans (mem_Ico.mp hj).1)
    ((mem_Ico.mp hj).2.le.trans hhigh)

/-- Each discarded slot contributes at most the reciprocal of `2^h`. -/
private lemma thin_mass (h : ℕ) (T : Finset ℕ) (I : ℕ → Finset SP) (hc : T.card ≤ 2^h)
    (ht : ∀ j ∈ T, ((I j).card:ℝ) ≤ E ((j:ℤ)-h)) :
    (∑ j ∈ T, ((I j).card:ℝ) / E j) ≤ 1 := by
  refine (sum_le_card_nsmul T _ (E h)⁻¹ ?_).trans ?_
  · intro j hj
    refine (div_le_div_of_nonneg_right (ht j hj) (E_nonneg j)).trans_eq ?_
    rw [E_div, E_inv, sub_right_comm, sub_self, zero_sub]
  · rw [nsmul_eq_mul, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by rw [← E_natCast]; exact_mod_cast hc) (E_nonneg _)

theorem family (K D : ℕ) (hK : 1 ≤ K) :
    ∃ (h : ℕ) (S : Finset ℕ) (I : ℕ → Finset SP), 100 ≤ h ∧ K ≤ 2^h ∧
      (∀ j ∈ S, Ready K j h ∧ Band j (I j) ∧ E ((j:ℤ)-h) ≤ ((I j).card:ℝ)) ∧
      (D:ℝ) ≤ ∑ j ∈ S, ((I j).card:ℝ) / E j := by
  obtain ⟨C, hC⟩ := prime_mass (D+1)
  obtain ⟨A, hA⟩ := eventually_atTop.mp hC
  obtain ⟨h, H, hh, hk, ha, hhigh, hr⟩ := band_window K C A hK
  obtain ⟨P, hP, hmass⟩ := hA H ha
  let J := Ico H (C*H)
  let I (j : ℕ) := P.filter fun i ↦ slot i = j
  have hslot (i : SP) (hi : i ∈ P) : slot i ∈ J :=
    mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (hP i hi).1,
      Nat.log_lt_of_lt_pow i.prime.ne_zero (hP i hi).2⟩
  have hband (j : ℕ) : Band j (I j) := by
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact slot_bounds i
  have hsum : (D:ℝ) + 1 ≤ ∑ j ∈ J, ((I j).card:ℝ) / E j := by
    rw [Nat.cast_add, Nat.cast_one, ← sum_fiberwise_of_maps_to hslot _] at hmass
    refine hmass.trans (sum_le_sum fun j _ ↦ ?_)
    rw [div_eq_mul_inv, ← nsmul_eq_mul]
    exact sum_le_card_nsmul (I j) _ (E j)⁻¹ fun i hi ↦ inv_anti₀ (E_pos _) ((hband j).lo hi)
  let thick (j : ℕ) := E ((j:ℤ)-h) ≤ ((I j).card:ℝ)
  refine ⟨h, J.filter thick, I, hh, hk, ?_, ?_⟩
  · intro j hj
    obtain ⟨hj, ht⟩ := mem_filter.mp hj
    exact ⟨hr j hj, hband j, ht⟩
  · have hc : J.card ≤ 2^h := by
      rw [show J = Ico H (C*H) from rfl, Nat.card_Ico]
      exact (Nat.sub_le ..).trans hhigh
    apply le_of_add_le_add_right (a := (1:ℝ))
    refine hsum.trans ?_
    rw [← sum_filter_add_sum_filter_not J thick _]
    exact add_le_add le_rfl (thin_mass h _ I ((card_filter_le _ _).trans hc)
      fun j hj ↦ le_of_not_ge (mem_filter.mp hj).2)

end Moat.Start
