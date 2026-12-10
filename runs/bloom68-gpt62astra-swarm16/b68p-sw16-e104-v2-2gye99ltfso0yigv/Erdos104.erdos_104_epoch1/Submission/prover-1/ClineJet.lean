import Mathlib
set_option autoImplicit false
namespace Erdos104.ClineJet
section Ring
variable {R S : Type*} [CommRing R] [CommRing S]
structure SplitPair (a b c p m : R) : Prop where
  unit_a : IsUnit a
  linear : b = -(a * (p + m))
  constant : c = a * p * m
namespace SplitPair
variable {a b c p m : R} (H : SplitPair a b c p m)
include H
theorem factor (x : R) : a * x^2 + b * x + c = a * (x - p) * (x - m) := by
  rw [H.linear, H.constant]
  ring
theorem root_plus : a * p^2 + b * p + c = 0 := by simp [H.factor p]
theorem root_minus : a * m^2 + b * m + c = 0 := by simp [H.factor m]
theorem map (j : R →+* S) : SplitPair (j a) (j b) (j c) (j p) (j m) where
  unit_a := H.unit_a.map j
  linear := by rw [H.linear, map_neg, map_mul, map_add]
  constant := by rw [H.constant, map_mul, map_mul]
theorem map_root_iff [IsDomain S] (j : R →+* S) (y : S) :
    j a * y^2 + j b * y + j c = 0 ↔ y = j p ∨ y = j m := by
  rw [(H.map j).factor]
  simp [mul_eq_zero, (H.unit_a.map j).ne_zero, sub_eq_zero]
end SplitPair
end Ring
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]
theorem exists_sqrt_lift {T : K⟦X⟧} {r : K} (hr : r^2 = constantCoeff T) (hr0 : r ≠ 0) :
    ∃ u : K⟦X⟧, u^2 = T ∧ constantCoeff u = r := by
  let I : Ideal K⟦X⟧ := Ideal.span {X}
  let f : Polynomial K⟦X⟧ := Polynomial.X^2 - Polynomial.C T
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hmod : f.eval (C r) ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [f, hr]
  have hunit : IsUnit (f.derivative.eval (C r)) := by
    apply isUnit_iff_constantCoeff.mpr
    simp [f, isUnit_iff_ne_zero, hr0]
  obtain ⟨u, hu, hur⟩ := HenselianRing.is_henselian (I := I) f hf (C r) hmod (hunit.map _)
  refine ⟨u, ?_, ?_⟩
  · simpa [Polynomial.IsRoot, f, sub_eq_zero] using hu
  · simpa [sub_eq_zero] using X_dvd_iff.mp (Ideal.mem_span_singleton.mp hur)
theorem split_of_discrim_sq {a b c s : K⟦X⟧} (ha0 : constantCoeff a ≠ 0)
    (hs : s^2 = discrim a b c) :
    ∃ p m : K⟦X⟧, SplitPair a b c p m ∧ 2*a*p = s - b ∧ 2*a*m = -s - b := by
  let : CharZero K⟦X⟧ := RingHom.charZero constantCoeff
  have hden : constantCoeff (2*a) ≠ 0 := by
    rw [map_mul, map_ofNat]
    exact mul_ne_zero two_ne_zero ha0
  let branch (t : K⟦X⟧) := (2*a)⁻¹ * (t - b)
  have he (t : K⟦X⟧) : 2*a*branch t = t - b := by
    dsimp only [branch]
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hden, one_mul]
  let p := branch s
  let m := branch (-s)
  have hp : 2*a*p = s - b := he s
  have hm : 2*a*m = -s - b := he (-s)
  have ha : IsUnit a := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha0)
  refine ⟨p, m, ⟨ha, ?_, ?_⟩, hp, hm⟩
  · apply mul_left_cancel₀ (two_ne_zero : (2 : K⟦X⟧) ≠ 0)
    linear_combination hp + hm
  · have hprod : (2*a*p) * (2*a*m) = (s - b) * (-s - b) := by rw [hp, hm]
    apply mul_left_cancel₀ (mul_ne_zero (show (4 : K⟦X⟧) ≠ 0 by norm_num) ha.ne_zero)
    unfold discrim at hs
    linear_combination hs - hprod
omit [CharZero K] in
private theorem branch_first {a b t h : K⟦X⟧} (ha1 : coeff 1 a = 0) (hb1 : coeff 1 b = 0)
    (he : 2*a*h = t - b) : 2 * constantCoeff a * coeff 1 h = coeff 1 t := by
  rw [two_mul] at he ⊢
  simpa [coeff_one_mul, ha1, hb1, mul_comm] using congrArg (coeff 1) he
private theorem branch_residue {a b t h : K⟦X⟧} (ha0 : constantCoeff a ≠ 0)
    (ht0 : constantCoeff t = 0) (he : 2*a*h = t - b) :
    constantCoeff h = -(constantCoeff b / (2 * constantCoeff a)) := by
  rw [← neg_div, eq_div_iff (mul_ne_zero two_ne_zero ha0), mul_comm]
  simpa [map_ofNat, ht0] using congrArg constantCoeff he
variable [IsAlgClosed K]
theorem exists_sqrt_unit {T : K⟦X⟧} (hT0 : constantCoeff T ≠ 0) :
    ∃ u : K⟦X⟧, u^2 = T ∧ constantCoeff u ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff T) zero_lt_two
  have hr0 : r ≠ 0 := fun h => hT0 (by simp [← hr, h])
  obtain ⟨u, hu, hur⟩ := exists_sqrt_lift hr hr0
  exact ⟨u, hu, hur ▸ hr0⟩
theorem simple {a b c : K⟦X⟧} (ha0 : constantCoeff a ≠ 0)
    (ha1 : coeff 1 a = 0) (hb1 : coeff 1 b = 0)
    (hD0 : constantCoeff (discrim a b c) ≠ 0) (hD1 : coeff 1 (discrim a b c) = 0) :
    ∃ p m : K⟦X⟧, SplitPair a b c p m ∧ coeff 1 p = 0 ∧ coeff 1 m = 0 := by
  obtain ⟨s, hs, hs0⟩ := exists_sqrt_unit hD0
  have hs1 : coeff 1 s = 0 := by
    simpa [coeff_one_pow, hD1, hs0, mul_eq_zero] using congrArg (coeff 1) hs
  obtain ⟨p, m, H, hp, hm⟩ := split_of_discrim_sq ha0 hs
  exact ⟨p, m, H, by simpa [hs1, ha0, mul_eq_zero] using branch_first ha1 hb1 hp,
    by simpa [hs1, ha0, mul_eq_zero] using branch_first ha1 hb1 hm⟩
theorem fold {a b c T : K⟦X⟧} (ha0 : constantCoeff a ≠ 0)
    (ha1 : coeff 1 a = 0) (hb1 : coeff 1 b = 0)
    (hD : discrim a b c = X^2 * T) (hT0 : constantCoeff T ≠ 0) :
    ∃ p m : K⟦X⟧, SplitPair a b c p m ∧ coeff 1 p ≠ 0 ∧ coeff 1 m ≠ 0 ∧
      constantCoeff p = -(constantCoeff b / (2 * constantCoeff a)) ∧
      constantCoeff m = -(constantCoeff b / (2 * constantCoeff a)) := by
  obtain ⟨u, hu, hu0⟩ := exists_sqrt_unit hT0
  have hs : (X * u)^2 = discrim a b c := by rw [hD, mul_pow, hu]
  obtain ⟨p, m, H, hp, hm⟩ := split_of_discrim_sq ha0 hs
  have hs1 : coeff 1 (X * u) = constantCoeff u := by simp
  refine ⟨p, m, H, ?_, ?_, branch_residue ha0 (by simp) hp, branch_residue ha0 (by simp) hm⟩
  · intro h
    exact hu0 (by simpa [hs1, h] using (branch_first ha1 hb1 hp).symm)
  · intro h
    exact hu0 (by simpa [hs1, h] using (branch_first ha1 hb1 hm).symm)
end Erdos104.ClineJet
