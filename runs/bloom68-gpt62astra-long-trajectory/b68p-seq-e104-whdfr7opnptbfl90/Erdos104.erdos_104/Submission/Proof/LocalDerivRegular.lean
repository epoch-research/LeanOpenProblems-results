import Submission.Proof.LocalDerivBound
import Submission.Proof.LocalDerivResidue

/-!
# Derivatives at a normalized place

For an integral `f`, peel off its residue: `f = c + x*g`. If derivatives
on the valuation ring have pole at most `n+1`, this identity improves the bound
to `n`. Iterating down from the bound on the normalization proves regularity
without any hypothesis of continuity or formal-series model.
-/

namespace Audit104.LocalDeriv
noncomputable section
open Audit104.Height
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)
variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

/-- Regularity for any derivation whose value on an order-one parameter is integral. -/
theorem deriv_mem_integers {x : F} (hx : P.ord x = 1) (d : Derivation k F F)
    (hd : d x ∈ P.integers) {f : F} (hf : f ∈ P.integers) : d f ∈ P.integers := by
  obtain ⟨N, hN⟩ := exists_pole_bound P hx d hd
  induction N with
  | zero =>
    have h := hN f hf
    apply P.mem_integers_iff_ord_nonneg.mpr
    unfold Place.pole at h; omega
  | succ n ih =>
    apply ih
    intro a ha
    obtain ⟨c, g, hg, rfl⟩ := exists_const_add_uniformizer_mul P hx ha
    simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
    apply (P.pole_add_le_max _ _).trans (max_le ?_ ?_)
    · rcases eq_or_ne (d g) 0 with he | he
      · simp [he]
      · have hx₀ : x ≠ 0 := fun h ↦ by simp [h] at hx
        have h := hN g hg
        unfold Place.pole at *
        rw [P.ord_mul hx₀ he, hx]; omega
    · have h := P.mem_integers_iff_ord_nonneg.mp (mul_mem hg hd : g * d x ∈ P.integers)
      unfold Place.pole; omega

/-- The normalized derivative in the chosen uniformizer preserves the valuation ring. -/
theorem localDeriv_mem_integers {f : F} (hf : f ∈ P.integers) : localDeriv k P f ∈ P.integers :=
  deriv_mem_integers P (ord_uniformizer P) _ (by simp [localDeriv]) hf

/-- The leading term has coefficient `ord f` times a unit, also for *negative* order.
Nonvanishing of the derivative is included: `Place.ord 0` is totalized by zero. -/
theorem deriv_ne_zero_and_ord {x : F} (hx : P.ord x = 1) (d : Derivation k F F) (hd : d x = 1)
    {f : F} (hm : P.ord f ≠ 0) : d f ≠ 0 ∧ P.ord (d f) = P.ord f - 1 := by
  have hf₀ : f ≠ 0 := fun h ↦ hm (h ▸ P.ord_zero)
  have hx₀ : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hp (j : ℤ) : P.ord (x ^ j) = j :=
    (Height.Valuation.ord_zpow P.valuation x j).trans (by change j * P.ord x = j; simp [hx])
  let m := P.ord f
  let u := f / x ^ m
  have hu₀ : u ≠ 0 := div_ne_zero hf₀ (zpow_ne_zero _ hx₀)
  have hu : P.ord u = 0 := by
    dsimp only [u]
    rw [P.ord_div hf₀ (zpow_ne_zero _ hx₀), hp, ← show m = P.ord f from rfl, sub_self]
  have hdu := deriv_mem_integers P hx d (hd ▸ P.integers.one_mem)
    (P.mem_integers_iff_ord_nonneg.mpr hu.ge)
  have hvx := (P.valuation_lt_one_iff_ord_pos hx₀).2 (show 0 < P.ord x by omega)
  have hvdu : P.valuation (x * d u) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (P.mem_integers_iff.mp hdu)).trans_lt hvx
  have hvm : P.valuation (m : F) = 1 := by
    simpa only [map_intCast] using P.isTrivialOn.eq_one (m : k) (Int.cast_ne_zero.mpr hm)
  have hvu : P.valuation ((m : F) * u) = 1 := by
    rw [map_mul, hvm, (P.ord_eq_zero_iff hu₀).1 hu, one_mul]
  let w := (m : F) * u + x * d u
  have hw : P.valuation w = 1 :=
    (P.valuation.map_add_eq_of_lt_left (hvu ▸ hvdu)).trans hvu
  have hw₀ : w ≠ 0 := P.valuation.ne_zero_iff.mp (hw ▸ one_ne_zero)
  have hfu : f = x ^ m * u := by dsimp only [u]; field_simp
  have hdf : d f = x ^ (m - 1) * w := by
    conv_lhs => rw [hfu]
    simp only [d.leibniz, d.leibniz_zpow, hd, smul_eq_mul, mul_one, zsmul_eq_mul, w]
    rw [show x ^ m = x ^ (m - 1) * x by rw [← zpow_add_one₀ hx₀, sub_add_cancel]]
    ring
  rw [hdf]
  refine ⟨mul_ne_zero (zpow_ne_zero _ hx₀) hw₀, ?_⟩
  rw [P.ord_mul (zpow_ne_zero _ hx₀) hw₀, hp, (P.ord_eq_zero_iff hw₀).2 hw, add_zero]

theorem localDeriv_ne_zero_and_ord {f : F} (hm : P.ord f ≠ 0) :
    localDeriv k P f ≠ 0 ∧ P.ord (localDeriv k P f) = P.ord f - 1 :=
  deriv_ne_zero_and_ord P (ord_uniformizer P) _ (paramDeriv_self k _) hm

/-- In a uniformizer there are no new poles on the integral chart; a pole
acquires exactly one additional order. -/
theorem localDeriv_pole (f : F) :
    P.pole (localDeriv k P f) = if P.pole f = 0 then 0 else P.pole f + 1 := by
  split_ifs with h
  · have hf : f ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by
      unfold Place.pole at h; omega)
    have := P.mem_integers_iff_ord_nonneg.mp (localDeriv_mem_integers P hf)
    unfold Place.pole; omega
  · have hf := (P.pole_pos_iff f).mp (Nat.pos_of_ne_zero h)
    have := (localDeriv_ne_zero_and_ord P hf.ne).2
    unfold Place.pole; omega

/-- At positive finite-chart contact, the difference of the uniformizer derivatives
is nonzero and has order exactly one less than the scalar contact. -/
theorem localDeriv_difference_of_contact {f g : F} (hf : f ∈ P.integers) (hg : g ∈ P.integers)
    (hc : 0 < P.contact f g) : localDeriv k P f ≠ localDeriv k P g ∧
    P.ord (localDeriv k P f - localDeriv k P g) = (P.contact f g : ℤ) - 1 := by
  have he := P.cast_contact_of_integral (show f ≠ g from fun h ↦ by simp [h] at hc)
    (P.mem_integers_iff_ord_nonneg.mp hf) (P.mem_integers_iff_ord_nonneg.mp hg)
  have h := localDeriv_ne_zero_and_ord P (show P.ord (f - g) ≠ 0 by omega)
  rwa [map_sub, ne_eq, sub_eq_zero, ← he] at h

end
end Audit104.LocalDeriv
