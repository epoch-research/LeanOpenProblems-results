import Mathlib

/-!
# Counting with a modulus attached to a divisor

If `d ∣ z` and `L ∣ z-1`, then `z/d` is in a single residue class
modulo `L`. We use this to bound the union over `d` of these constraints
when the moduli are large.
-/

namespace Erdos1057
open Finset

private lemma congruence_fiber {d L X T : ℕ} (hT : 0 < T) (hL : T ≤ L)
    (S : Finset ℕ) (hS : ∀ z ∈ S, 0 < z ∧ z ≤ X ∧ d ∣ z ∧ L ∣ z-1) :
    S.card ≤ X / d / T + 1 := by
  rw [← card_range (X / d / T + 1)]
  apply card_le_card_of_injOn (fun z => z / d / L)
  · intro z hz
    apply mem_range.mpr
    have hzx := (hS z hz).2.1
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right (Nat.div_le_div_right hzx)).trans
      (Nat.div_le_div_left hL hT))
  · intro z hz w hw heq
    obtain ⟨hz1, -, hdz, hLz⟩ := hS z hz
    obtain ⟨hw1, -, hdw, hLw⟩ := hS w hw
    have hco : L.Coprime d := ((Nat.coprime_self_sub_left hz1).mpr
      (Nat.coprime_one_left z)).of_dvd_left hLz |>.of_dvd_right hdz
    have hm : z / d ≡ w / d [MOD L] := by
      apply Nat.ModEq.cancel_left_of_coprime hco
      rw [Nat.mul_div_cancel' hdz, Nat.mul_div_cancel' hdw]
      exact ((Nat.modEq_iff_dvd' hz1).mpr hLz).symm.trans ((Nat.modEq_iff_dvd' hw1).mpr hLw)
    have he : z / d = w / d := calc
      _ = z / d % L + L * (z / d / L) := (Nat.mod_add_div ..).symm
      _ = w / d % L + L * (w / d / L) := congrArg₂ (· + ·) hm (congrArg (L * ·) heq)
      _ = _ := Nat.mod_add_div ..
    calc
      _ = d * (z / d) := (Nat.mul_div_cancel' hdz).symm
      _ = d * (w / d) := by rw [he]
      _ = _ := Nat.mul_div_cancel' hdw

lemma congruence_count {T U X : ℕ} (hT : 0 < T) (f : ℕ → ℕ) (S : Finset ℕ)
    (hS : ∀ z ∈ S, 0 < z ∧ z ≤ X ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ U ∧ d ∣ z ∧ T ≤ f d ∧ f d ∣ z-1) :
    (S.card : ℝ) * T ≤ (U : ℝ) * T + X * (1 + Real.log U) := by
  let F := fun d => S.filter fun z => d ∣ z ∧ T ≤ f d ∧ f d ∣ z-1
  have hcover : S ⊆ (Icc 1 U).biUnion F := by
    intro z hz
    obtain ⟨-, -, d, hd, hdu, hh⟩ := hS z hz
    exact mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hd, hdu⟩, mem_filter.mpr ⟨hz, hh⟩⟩
  have hcard (d : ℕ) : (F d).card ≤ X / d / T + 1 := by
    by_cases hf : T ≤ f d
    · apply congruence_fiber hT hf
      intro z hz
      obtain ⟨hz', hdz, -, hL⟩ := mem_filter.mp hz
      exact ⟨(hS z hz').1, (hS z hz').2.1, hdz, hL⟩
    · simp [F, hf]
  have hsum : S.card ≤ ∑ d ∈ Icc 1 U, (X / d / T + 1) :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun d _ => hcard d))
  calc
    _ ≤ (↑(∑ d ∈ Icc 1 U, (X / d / T + 1)) : ℝ) * T := by gcongr
    _ ≤ ∑ d ∈ Icc 1 U, ((T : ℝ) + X * (d : ℝ)⁻¹) := by
      rw [Nat.cast_sum, sum_mul]
      refine sum_le_sum fun d _ => ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, ← div_eq_mul_inv]
      refine add_le_add le_rfl (le_trans ?_ Nat.cast_div_le)
      exact_mod_cast Nat.div_mul_le_self (X / d) T
    _ = (U : ℝ) * T + X * (harmonic U : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        ← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log U)
      (Nat.cast_nonneg X))

end Erdos1057
