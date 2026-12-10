import FormalConjecturesUtil

/-! # Laurent chart of a discrete place with residue coefficient field

Constructs the formal expansion directly by repeated residue, subtraction of its
constant lift, and exact uniformizer division. No completeness, algebraicity of
the fraction field, or coefficient section on its completion is assumed.
-/

open scoped PowerSeries LaurentSeries
namespace Erdos104.PlaceChart

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]

/-- A uniformizer and a coefficient-field retraction whose kernel it generates. -/
structure Data (k R : Type*) [Field k] [CommRing R] [Algebra k R] where
  π : R
  ne : π ≠ 0
  res : R →ₐ[k] k
  res_uni : res π = 0
  dvd_of_res_zero : ∀ x : R, res x = 0 → π ∣ x

namespace Data
variable (d : Data k R)

omit [IsDomain R] in
lemma dvd_diff (x : R) : d.π ∣ x - algebraMap k R (d.res x) := by
  apply d.dvd_of_res_zero; simp

noncomputable def tail (x : R) : R := Classical.choose (d.dvd_diff x)

omit [IsDomain R] in
lemma mul_tail (x : R) : d.π * d.tail x = x - algebraMap k R (d.res x) :=
  (Classical.choose_spec (d.dvd_diff x)).symm

lemma tail_const (c : k) : d.tail (algebraMap k R c) = 0 := by
  apply mul_left_cancel₀ d.ne; rw [d.mul_tail]; simp

lemma tail_zero : d.tail 0 = 0 := by simpa using d.tail_const 0

lemma tail_uni : d.tail d.π = 1 := by
  apply mul_left_cancel₀ d.ne; rw [d.mul_tail,d.res_uni]; simp

lemma tail_add (x y : R) : d.tail (x+y) = d.tail x + d.tail y := by
  apply mul_left_cancel₀ d.ne; rw [d.mul_tail,mul_add,d.mul_tail,d.mul_tail,map_add,map_add]; ring

lemma tail_scale (a : k) (x : R) : d.tail (algebraMap k R a * x) = algebraMap k R a * d.tail x := by
  apply mul_left_cancel₀ d.ne; rw [d.mul_tail,mul_left_comm,d.mul_tail]; simp; ring

lemma tail_mul (x y : R) : d.tail (x*y) = algebraMap k R (d.res x) * d.tail y + y*d.tail x := by
  apply mul_left_cancel₀ d.ne
  rw [d.mul_tail,mul_add,mul_left_comm _ (algebraMap k R _),mul_left_comm _ y,d.mul_tail,d.mul_tail,
    map_mul,map_mul]; ring

noncomputable def digit : ℕ → R → k
  | 0,x => d.res x
  | n+1,x => digit n (d.tail x)

lemma digit_add (n : ℕ) (x y : R) : d.digit n (x+y) = d.digit n x + d.digit n y := by
  induction n generalizing x y with
  | zero => exact map_add _ _ _
  | succ n ih => simpa only [digit,d.tail_add] using ih (d.tail x) (d.tail y)

lemma digit_zero (n : ℕ) : d.digit n 0 = 0 := by
  have h := d.digit_add n 0 0; rw [add_zero] at h; linear_combination -h

lemma digit_scale (n : ℕ) (a : k) (x : R) : d.digit n (algebraMap k R a * x) = a * d.digit n x := by
  induction n generalizing x with
  | zero => simp [digit]
  | succ n ih => simpa only [digit,d.tail_scale] using ih (d.tail x)

noncomputable def series (x : R) : PowerSeries k := PowerSeries.mk fun n => d.digit n x

omit [IsDomain R] in
lemma coeff_series (x : R) (n : ℕ) : PowerSeries.coeff n (d.series x) = d.digit n x := by
  simp [series]

omit [IsDomain R] in
lemma series_split (x : R) : d.series x = PowerSeries.C (d.res x) + d.series (d.tail x)*PowerSeries.X := by
  ext n; cases n <;> simp [coeff_series,digit]

lemma series_add (x y : R) : d.series (x+y) = d.series x + d.series y := by
  ext n; simp [coeff_series,d.digit_add]

lemma series_scale (a : k) (x : R) : d.series (algebraMap k R a*x) = PowerSeries.C a*d.series x := by
  ext n; simp [coeff_series,d.digit_scale]

lemma series_const (a : k) : d.series (algebraMap k R a) = PowerSeries.C a := by
  ext n; cases n <;> simp [coeff_series,digit,d.tail_const,d.digit_zero]

lemma series_uni : d.series d.π = PowerSeries.X := by
  rw [d.series_split,d.res_uni,d.tail_uni,← map_one (algebraMap k R),d.series_const]; simp

lemma series_mul (x y : R) : d.series (x*y) = d.series x * d.series y := by
  ext n
  induction n generalizing x y with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,d.coeff_series,digit,map_mul]
  | succ n ih =>
    have h := congrArg (PowerSeries.coeff (n+1)) (d.series_split (x*y))
    rw [h,d.tail_mul,d.series_add,d.series_scale,mul_comm y (d.tail x)]
    conv_rhs => rw [d.series_split x,add_mul,show (d.series (d.tail x)*PowerSeries.X)*d.series y = (d.series (d.tail x)*d.series y)*PowerSeries.X by ring]
    simp only [map_add,PowerSeries.coeff_C,if_neg (Nat.succ_ne_zero _),zero_add,
      PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_C_mul]
    rw [ih,d.coeff_series,d.coeff_series]; rfl

noncomputable def expand : R →ₐ[k] PowerSeries k where
  toFun := d.series
  commutes' a := d.series_const a
  map_zero' := by simpa using d.series_const 0
  map_one' := by simpa using d.series_const 1
  map_add' := d.series_add
  map_mul' := d.series_mul

/-- Expansion as a germ, with nonnegative integral exponents on `R`. -/
noncomputable def germ : R →ₐ[k] LaurentSeries k where
  toRingHom := (HahnSeries.ofPowerSeries ℤ k).comp d.expand.toRingHom
  commutes' c := by
    change HahnSeries.ofPowerSeries ℤ k (d.series (algebraMap k R c)) = _
    rw [d.series_const,HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

lemma germ_coeff (x : R) (i : ℤ) : (d.germ x).coeff i =
    if i < 0 then 0 else d.digit i.natAbs x := by
  change ((d.series x : PowerSeries k) : LaurentSeries k).coeff i = _
  rw [PowerSeries.coeff_coe,d.coeff_series]

lemma germ_uni : d.germ d.π = HahnSeries.single (1:ℤ) 1 := by
  change HahnSeries.ofPowerSeries ℤ k (d.series d.π) = _
  rw [d.series_uni,HahnSeries.ofPowerSeries_X]

lemma germ_nonneg (x : R) : 0 ≤ (d.germ x).order := by
  rcases eq_or_ne (d.germ x) 0 with h|h
  · simp [h]
  apply (HahnSeries.le_order_iff_forall h).mpr
  intro i hi; simp [d.germ_coeff,hi]

lemma germ_unit_order (u : Rˣ) : (d.germ (u:R)).order = 0 := by
  apply le_antisymm _ (d.germ_nonneg _)
  apply HahnSeries.order_le_of_coeff_ne_zero
  simpa [d.germ_coeff,digit] using ((Units.isUnit u).map d.res).ne_zero

section DVR
variable [IsDiscreteValuationRing R] (hπ : Irreducible d.π)
include hπ

/-- Nonnegative Laurent charts are faithful without completing `R`. -/
lemma germ_injective : Function.Injective d.germ := by
  intro x y he
  by_contra hn
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (sub_ne_zero.mpr hn) hπ
  have H := congrArg d.germ hu
  rw [map_sub,he,sub_self,map_mul,map_pow,d.germ_uni] at H
  exact mul_ne_zero ((Units.isUnit u).map d.germ).ne_zero
    (pow_ne_zero n (HahnSeries.single_ne_zero one_ne_zero)) H.symm

variable {F : Type*} [Field F] [Algebra k F] [Algebra R F] [IsFractionRing R F] [IsScalarTower k R F]

/-- A coefficient-preserving field chart at the discrete place. -/
noncomputable def fieldChart : F →ₐ[k] LaurentSeries k := IsFractionRing.liftAlgHom (d.germ_injective hπ)

@[simp] lemma fieldChart_ring (x : R) : d.fieldChart hπ (algebraMap R F x) = d.germ x :=
  IsFractionRing.lift_algebraMap (d.germ_injective hπ) x

lemma fieldChart_top (x : R) : (d.fieldChart hπ (algebraMap R F x)).orderTop =
    WithTop.map ((↑):ℕ→ℤ) (IsDiscreteValuationRing.addVal R x) := by
  rw [d.fieldChart_ring]
  rcases eq_or_ne x 0 with rfl | hx
  · simp; rfl
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  have hu := ((Units.isUnit u).map d.germ).ne_zero
  have hpow : (HahnSeries.single (1:ℤ) (1:k)) ^ n ≠ 0 := pow_ne_zero n (HahnSeries.single_ne_zero one_ne_zero)
  rw [map_mul,map_pow,d.germ_uni,← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hu hpow),
    HahnSeries.order_mul hu hpow,d.germ_unit_order,HahnSeries.order_pow,HahnSeries.order_single one_ne_zero,
    IsDiscreteValuationRing.addVal_def' u hπ n]
  simp; rfl

lemma fieldChart_order {x : F} {u : Rˣ} {m : ℤ} (hx : x = u • (algebraMap R F d.π)^m) :
    (d.fieldChart hπ x).order = m := by
  rw [hx,Units.smul_def,Algebra.smul_def,map_mul,map_zpow₀,d.fieldChart_ring,d.fieldChart_ring,d.germ_uni]
  have hu := ((Units.isUnit u).map d.germ).ne_zero
  let X : LaurentSeries k := HahnSeries.single (1:ℤ) 1
  have hX : X ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  rw [HahnSeries.order_mul hu (zpow_ne_zero m hX),d.germ_unit_order,zero_add]
  have ho : X.order = 1 := HahnSeries.order_single one_ne_zero
  rcases m with m|m
  · simp [HahnSeries.order_pow,ho]
  · rw [zpow_negSucc]
    have hi := HahnSeries.order_mul (inv_ne_zero (pow_ne_zero (m+1) hX)) (pow_ne_zero (m+1) hX)
    rw [inv_mul_cancel₀ (pow_ne_zero _ hX),HahnSeries.order_one,HahnSeries.order_pow] at hi
    rw [ho,nsmul_eq_mul,mul_one] at hi
    change (((X ^ (m+1))⁻¹).order : ℤ) = _; omega

/-- Comparison with any normalized place order (with the usual choice `v 0 = 0`).
The three valuation laws suffice since every fraction is a unit times `π^m`. -/
theorem fieldChart_order_eq (v : F → ℤ) (h0 : v 0 = 0)
    (hmul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hunit : ∀ u : Rˣ, v (algebraMap R F (u:R)) = 0)
    (hpow : ∀ m : ℤ, v ((algebraMap R F d.π)^m) = m) (f : F) :
    (d.fieldChart hπ f).order = v f := by
  rcases eq_or_ne f 0 with rfl|hf
  · simp [h0]
  obtain ⟨m,u,he⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hf
  rw [d.fieldChart_order hπ he,he,Units.smul_def,Algebra.smul_def,
    hmul (((Units.isUnit u).map (algebraMap R F)).ne_zero)
      (zpow_ne_zero m (by simpa using (IsFractionRing.injective R F).ne d.ne)), hunit, hpow, zero_add]

end DVR

/-- Specialize to an arbitrary actual DVR: the quotient map is a coefficient-field
retraction as soon as the residue extension has degree one (e.g. finite extension
of algebraically closed constants). No choice of residue map or chosen value
map is needed from the caller. -/
noncomputable def ofUniformizer [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π)
    (hres : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R))) : Data k R := by
  let e : k ≃ₐ[k] IsLocalRing.ResidueField R := AlgEquiv.ofBijective (Algebra.ofId _ _) hres
  let ρ : R →ₐ[k] k := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R))
  have hr (x : R) : ρ x = 0 ↔ x ∈ IsLocalRing.maximalIdeal R := by
    change e.symm (IsLocalRing.residue R x) = 0 ↔ _
    rw [map_eq_zero,IsLocalRing.residue_eq_zero_iff]
  have huni := hπ.maximalIdeal_eq
  refine ⟨π,hπ.ne_zero,ρ,(hr _).mpr (huni ▸ Ideal.subset_span (Set.mem_singleton π)),?_⟩
  intro x hx
  exact Ideal.mem_span_singleton.mp (huni ▸ (hr x).mp hx)

attribute [local instance 2000] Algebra.toModule

/-- Place chart over algebraically closed constants and finite residue extension. -/
theorem exists_fieldChart [IsAlgClosed k] [IsDiscreteValuationRing R]
    [FiniteDimensional k (IsLocalRing.ResidueField R)]
    {F : Type*} [Field F] [Algebra k F] [Algebra R F] [IsFractionRing R F] [IsScalarTower k R F]
    (π : R) (hπ : Irreducible π) (v : F → ℤ) (h0 : v 0 = 0)
    (hmul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hunit : ∀ u : Rˣ, v (algebraMap R F (u:R)) = 0)
    (hpow : ∀ m : ℤ, v ((algebraMap R F π)^m) = m) :
    ∃ φ : F →ₐ[k] LaurentSeries k, φ (algebraMap R F π) = HahnSeries.single (1:ℤ) 1 ∧
      ∀ f, (φ f).order = v f := by
  let : Algebra.IsIntegral k (IsLocalRing.ResidueField R) := Algebra.IsIntegral.of_finite _ _
  let d := ofUniformizer π hπ (k:=k) IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hπ' : Irreducible d.π := hπ
  refine ⟨d.fieldChart hπ',?_,d.fieldChart_order_eq hπ' v h0 hmul hunit hpow⟩
  rw [d.fieldChart_ring]; exact d.germ_uni

/-- The version using only the standard normalized-order descriptions of the
valuation ring: no irreducibility proof from the caller is required. -/
theorem exists_normalized_chart [IsAlgClosed k] [IsDiscreteValuationRing R]
    [FiniteDimensional k (IsLocalRing.ResidueField R)]
    {F : Type*} [Field F] [Algebra k F] [Algebra R F] [IsFractionRing R F] [IsScalarTower k R F]
    (v : F → ℤ) (h0 : v 0 = 0)
    (hmul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hnn : ∀ x : R, 0 ≤ v (algebraMap R F x))
    (hunit : ∀ {x : R}, x ≠ 0 → (IsUnit x ↔ v (algebraMap R F x) = 0))
    (π : R) (hπ : v (algebraMap R F π) = 1)
    (hpow : ∀ m : ℤ, v ((algebraMap R F π)^m) = m * v (algebraMap R F π)) :
    ∃ φ : F →ₐ[k] LaurentSeries k, φ (algebraMap R F π) = HahnSeries.single (1:ℤ) 1 ∧
      ∀ f, (φ f).order = v f := by
  have hne : π ≠ 0 := by rintro rfl; simp [h0] at hπ
  have hirr : Irreducible π := by
    refine ⟨fun h => by have := (hunit hne).mp h; omega,?_⟩
    intro a b he
    obtain ⟨ha,hb⟩ : a ≠ 0 ∧ b ≠ 0 := mul_ne_zero_iff.mp (he ▸ hne)
    have h1 : v (algebraMap R F a) + v (algebraMap R F b) = 1 := by
      rwa [← hmul (by simpa using ha) (by simpa using hb),← map_mul,←he]
    rw [hunit ha,hunit hb]; have := hnn a; have := hnn b; omega
  exact exists_fieldChart π hirr v h0 hmul (fun u => (hunit u.ne_zero).mp u.isUnit)
    (fun m => by simpa [hπ] using hpow m)

end Data
end Erdos104.PlaceChart
