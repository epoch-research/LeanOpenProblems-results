import Submission.WeakSMT.FuchsContact

namespace Erdos104.Disc
open LaurentSeries HahnSeries
variable {C : Type*} [Field C]
local notation "R" => PowerSeries C
local notation "L" => LaurentSeries C
local notation "emb" => HahnSeries.ofPowerSeries ℤ C
local notation "Δ" => LaurentSeries.derivative C
local notation "π" => (PowerSeries.X : R)

lemma coeff_neg_coe (u : R) {i : ℤ} (hi : i < 0) : (emb u).coeff i = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨n,h⟩
  change (n : ℤ) = i at h
  omega

lemma coe_deriv (u : R) : Δ (emb u) = emb (PowerSeries.derivative C u) := by
  ext i
  rw [derivative_apply, hasseDeriv_coeff, Ring.choose_one_right]
  rcases le_or_gt 0 i with h|h
  · lift i to ℕ using h
    norm_num only [Nat.cast_one]
    rw [← Int.natCast_add_one, ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_derivative]
    simp [zsmul_eq_mul, mul_comm]
  · rw [coeff_neg_coe _ h]
    rcases eq_or_ne i (-1) with rfl|hn
    · simp
    · rw [coeff_neg_coe u (by omega), smul_zero]

lemma positive_part {x : L} (hm : 0 ≤ x.order) :
    x = emb (π^x.order.toNat*x.powerSeriesPart) := by
  symm
  exact LaurentSeries.X_order_mul_powerSeriesPart (by exact_mod_cast Int.toNat_of_nonneg hm)

lemma const_part_ne {x : L} (hx : x ≠ 0) : PowerSeries.constantCoeff x.powerSeriesPart ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff, Nat.cast_zero, add_zero]
  exact HahnSeries.coeff_order_eq_zero.not.mpr hx

lemma scale_order_mul {x : L} (hx : x≠0) (k : ℕ) :
    (emb (π^k)*x).order = (k : ℤ)+x.order := by
  rw [ofPowerSeries_X_pow, HahnSeries.order_mul (by simp) hx, order_single one_ne_zero]

lemma emb_order_nonneg (u : R) : (0:ℤ) ≤ (emb u).order := by
  by_contra! h
  have hu := coeff_neg_coe u h
  rw [HahnSeries.coeff_order_eq_zero] at hu
  simp [hu] at h

lemma order_of_dvd {x : L} (hx : x≠0) {q : R} {k N : ℕ}
    (he : emb q = emb (π^N)*x) (hd : π^k ∣ q) : k ≤ N+x.order.toNat := by
  obtain ⟨r,rfl⟩ := hd
  have hr : emb r ≠ 0 := by
    intro hr
    rw [map_mul, hr, mul_zero] at he
    exact (mul_ne_zero (by rw [ofPowerSeries_X_pow]; simp : emb (π^N)≠0) hx) he.symm
  rw [map_mul] at he
  have ho := congrArg HahnSeries.order he
  rw [scale_order_mul hr,scale_order_mul hx] at ho
  have h := emb_order_nonneg r
  omega

end Erdos104.Disc
