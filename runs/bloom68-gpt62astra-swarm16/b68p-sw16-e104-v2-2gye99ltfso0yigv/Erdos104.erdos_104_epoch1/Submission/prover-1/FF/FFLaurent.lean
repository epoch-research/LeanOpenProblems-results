import Submission.FF.FFHeight
import Submission.FF.FFTaylor
import Submission.WeakSMT.DiscTools

/-! Local differential Laurent charts for a fixed one-dimensional function field. -/

namespace Erdos104.FFLaurent
open TauCeti
open Erdos104.FFAtlas Erdos104.FFTaylor
open scoped WithZero LaurentSeries PowerSeries

variable {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed k]
variable (hF : IsFunctionField k F) (D : Derivation k F F) (hD : D ≠ 0) (P : Place k F)

noncomputable def π : F := (P.exists_ne_zero_ord_eq 1).choose

omit [CharZero k] [IsAlgClosed k] in
@[simp] theorem ord_π : P.ord (π P) = 1 := (P.exists_ne_zero_ord_eq 1).choose_spec.2

omit [CharZero k] [IsAlgClosed k] in
theorem π_ne_zero : π P ≠ 0 := (P.exists_ne_zero_ord_eq 1).choose_spec.1

include hF hD in
theorem dπ_ne_zero : D (π P) ≠ 0 := deriv_uniformizer_ne_zero hF P (ord_π P) D hD

noncomputable def parameter : P.integers :=
  ⟨π P, P.mem_integers_iff_ord_nonneg.mpr (by rw [ord_π]; decide)⟩

noncomputable def localD : Derivation k P.integers P.integers where
  toFun x := ⟨(D (π P))⁻¹ * D (x : F), normalized_regular hF P (ord_π P) D hD x.property⟩
  map_add' x y := Subtype.ext (by change _*D ((x:F)+(y:F)) = _+_; rw [map_add]; ring)
  map_smul' t x := Subtype.ext (by
    change _*D ((algebraMap k F t)*(x:F)) = (algebraMap k F t)*(_*_)
    rw [D.leibniz, D.map_algebraMap, smul_eq_mul, smul_eq_mul]; ring)
  map_one_eq_zero' := Subtype.ext (by change _*D 1=0; simp)
  leibniz' x y := Subtype.ext (by
    change _*D ((x:F)*(y:F)) = (x:F)*(_*_)+(y:F)*(_*_)
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring)

@[simp] theorem localD_parameter : localD hF D hD P (parameter P) = 1 := by
  apply Subtype.ext; change (D (π P))⁻¹ * D (π P) = 1
  exact inv_mul_cancel₀ (dπ_ne_zero hF D hD P)

noncomputable def localRes : P.integers →ₐ[k] k :=
  (P.residueFieldEquivOfDegreeEqOne (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k P.integers P.ResidueField)

omit [CharZero k] in
@[simp] theorem localRes_parameter : localRes hF P (parameter P) = 0 := by
  have hz : IsLocalRing.residue P.integers (parameter P) = 0 :=
    (P.residue_eq_zero_iff_ord_pos (π_ne_zero P)).mpr (by change 0 < P.ord (π P); rw [ord_π]; decide)
  simp only [localRes, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    IsLocalRing.ResidueField.algebraMap_eq, hz, map_zero]

noncomputable def inside : P.integers →ₐ[k] k⟦X⟧ :=
  Taylor (localD hF D hD P) (localRes hF P)

@[simp] theorem inside_parameter : inside hF D hD P (parameter P) = PowerSeries.X :=
  Taylor_eq_X _ _ (localRes_parameter hF P) (localD_parameter hF D hD P)

lemma inside_injective : Function.Injective (inside hF D hD P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hh
  have x0 : (x : F) ≠ 0 := by intro h; exact hh (Subtype.ext h)
  obtain ⟨u,hu⟩ := P.exists_eq_zpow_mul_unit (P.isUniformizer_iff_ord_eq_one.mpr (ord_π P)) x0
  have hg : 0 ≤ P.ord (x : F) := P.mem_integers_iff_ord_nonneg.mp x.property
  have hw : x = (parameter P)^(P.ord (x:F)).toNat * (u : P.integers) := by
    apply Subtype.ext
    change (x:F) = π P ^ (P.ord (x:F)).toNat * (u:F)
    rwa [← zpow_natCast, Int.toNat_of_nonneg hg]
  rw [hw, map_mul, map_pow, inside_parameter] at hx
  exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) ((u.isUnit.map (inside hF D hD P)).ne_zero) hx

noncomputable def localEmb : F →+* k⸨X⸩ :=
  IsFractionRing.lift (g := (HahnSeries.ofPowerSeries ℤ k).comp (inside hF D hD P).toRingHom)
    (HahnSeries.ofPowerSeries_injective.comp (inside_injective hF D hD P))

@[simp] theorem localEmb_val (x : P.integers) :
    localEmb hF D hD P (x : F) = (inside hF D hD P x : k⸨X⸩) :=
  IsFractionRing.lift_algebraMap _ x

@[simp] theorem localEmb_π : localEmb hF D hD P (π P) = HahnSeries.single 1 1 := by
  change localEmb hF D hD P ((parameter P : P.integers) : F) = _
  rw [localEmb_val, inside_parameter]; exact HahnSeries.ofPowerSeries_X

open HahnSeries

@[simp] theorem order_localEmb (x : F) : (localEmb hF D hD P x).order = P.ord x := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [map_zero, order_zero, P.ord_zero]
  obtain ⟨u, hu⟩ := P.exists_eq_zpow_mul_unit (P.isUniformizer_iff_ord_eq_one.mpr (ord_π P)) hx
  have hu' : (localEmb hF D hD P ((u : P.integers) : F)).order = 0 := by
    rw [localEmb_val]
    apply le_antisymm _ (Disc.emb_order_nonneg _)
    apply order_le_of_coeff_ne_zero
    rw [show (0 : ℤ) = ↑(0:ℕ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, inside, constantCoeff_Taylor]
    exact (u.isUnit.map (localRes hF P)).ne_zero
  conv_lhs => rw [hu, map_mul, map_zpow₀, localEmb_π, ← RatFunc.single_zpow]
  have hn : ((u : P.integers) : F) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  rw [order_mul (single_ne_zero one_ne_zero) ((map_ne_zero _).mpr hn),
    order_single one_ne_zero, hu', add_zero]

omit [CharZero k] [IsAlgClosed k] in
private lemma diff_shift (n : ℤ) (f : k⸨X⸩) :
    LaurentSeries.derivative k (single n 1 * f) =
    (n : k⸨X⸩) * (single (n-1) 1 * f) + single n 1 * LaurentSeries.derivative k f := by
  rw [← zsmul_eq_mul]
  ext i
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right, Nat.cast_one, coeff_add', Pi.add_apply, coeff_smul,
    coeff_single_mul, one_mul]
  rw [show i-(n-1) = i+1-n by ring, show i-n+1 = i+1-n by ring]
  simp only [zsmul_eq_mul]; push_cast
  ring

theorem localEmb_deriv_int (u : P.integers) : localEmb hF D hD P (D (u:F)) =
    localEmb hF D hD P (D (π P)) * LaurentSeries.derivative k (localEmb hF D hD P (u:F)) := by
  have h : (D (u : F)) = D (π P) * (localD hF D hD P u : F) := by
    change _ = _ * (_⁻¹ * _); rw [← mul_assoc, mul_inv_cancel₀ (dπ_ne_zero hF D hD P), one_mul]
  rw [h, map_mul, localEmb_val, localEmb_val, Disc.coe_deriv]
  simp [inside]

theorem localEmb_deriv (x : F) : localEmb hF D hD P (D x) =
    localEmb hF D hD P (D (π P)) * LaurentSeries.derivative k (localEmb hF D hD P x) := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [map_zero, map_zero, map_zero, mul_zero]
  obtain ⟨u, hu⟩ := P.exists_eq_zpow_mul_unit (P.isUniformizer_iff_ord_eq_one.mpr (ord_π P)) hx
  let n := P.ord x
  change x = π P ^ n * ((u : P.integers) : F) at hu
  rw [hu, D.leibniz, D.leibniz_zpow]
  simp only [smul_eq_mul, zsmul_eq_mul, map_add, map_mul, map_zpow₀, map_intCast, localEmb_π,
    ← RatFunc.single_zpow, localEmb_deriv_int, diff_shift]
  ring

end Erdos104.FFLaurent
