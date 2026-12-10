import FormalConjecturesUtil

/-! Taylor charts for a generic product of differential fields.

Let `L` carry a characteristic-zero derivation whose constants are precisely the base field.
Starting at any `k`-embedding of `L` in `F`, its formal flow gives an embedding in `F⟦X⟧`.
This flow separates `L` from all constant coefficients, even if the original embeddings
satisfied algebraic incidences.
-/

namespace Erdos104.TaylorChart

noncomputable section

open PowerSeries
open scoped TensorProduct

variable {k L F : Type*} [Field k] [Field L] [Field F] [CharZero F]
    [Algebra k L] [Algebra k F]
variable (D : Derivation k L L) (σ : L →ₐ[k] F)

/-- The Taylor series at `σ`, using the divided iterates of `D`. -/
def series (x : L) : F⟦X⟧ :=
  PowerSeries.mk fun n => σ ((D : L → L)^[n] x) / n.factorial

omit [CharZero F] in
@[simp] theorem coeff_series (x : L) (n : ℕ) :
    coeff n (series D σ x) = σ ((D : L → L)^[n] x) / n.factorial :=
  coeff_mk ..

omit [CharZero F] in
@[simp] theorem constantCoeff_series (x : L) : constantCoeff (series D σ x) = σ x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_series]; simp

@[simp] theorem deriv_series (x : L) : derivative F (series D σ x) = series D σ (D x) := by
  ext n
  rw [coeff_derivative, coeff_series, coeff_series, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

omit [CharZero F] in
@[simp] theorem series_add (x y : L) : series D σ (x+y) = series D σ x + series D σ y := by
  ext n
  simp [add_div]

private lemma coeff_series_mul (n : ℕ) (x y : L) :
    coeff n (series D σ (x*y)) = coeff n (series D σ x * series D σ y) := by
  induction n generalizing x y with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have h : (n : F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_right_cancel₀ h
    rw [← coeff_derivative, ← coeff_derivative, deriv_series, D.leibniz,
      smul_eq_mul, smul_eq_mul, series_add, map_add, ih, ih,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_series, deriv_series, map_add]

@[simp] theorem series_mul (x y : L) : series D σ (x*y) = series D σ x * series D σ y :=
  PowerSeries.ext fun n => coeff_series_mul D σ n x y

omit [CharZero F] in
@[simp] theorem series_zero : series D σ 0 = 0 := by
  ext n; simp

theorem series_of_zero {x : L} (hx : D x = 0) : series D σ x = C (σ x) := by
  apply PowerSeries.derivative.ext
  · simp [hx]
  · simp

/-- The Taylor homomorphism. -/
def taylor : L →ₐ[k] F⟦X⟧ where
  toFun := series D σ
  map_zero' := series_zero D σ
  map_one' := by simpa using series_of_zero D σ (x := 1) (by simp)
  map_add' := series_add D σ
  map_mul' := series_mul D σ
  commutes' a := by rw [series_of_zero D σ (D.map_algebraMap a), σ.commutes, PowerSeries.algebraMap_apply]

@[simp] theorem deriv_taylor (x : L) : derivative F (taylor D σ x) = taylor D σ (D x) :=
  deriv_series D σ x

@[simp] theorem constantCoeff_taylor (x : L) : constantCoeff (taylor D σ x) = σ x :=
  constantCoeff_series D σ x

/-- No finite dependence over a Taylor field between linearly independent constants.
Normalize one coefficient to `1`, then differentiation shortens the putative dependence. -/
theorem relation {ι : Type*} {v : ι → F} (hv : LinearIndependent k v)
    (hD : ∀ b, D b = 0 → ∃ r, algebraMap k L r = b) (s : Finset ι) (g : ι → L)
    (hg : ∑ j ∈ s, C (v j) * taylor D σ (g j) = 0) : ∀ j ∈ s, g j = 0 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hgi : g i = 0
    · have hh : ∑ j ∈ s, C (v j) * taylor D σ (g j) = 0 := by simpa [hi,hgi] using hg
      exact fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h ▸ hgi) (ih g hh j)
    let u := fun j => g j * (g i)⁻¹
    have hui : u i = 1 := mul_inv_cancel₀ hgi
    have hrel : ∑ j ∈ insert i s, C (v j) * taylor D σ (u j) = 0 := by
      simp only [u, map_mul, ← mul_assoc, ← Finset.sum_mul, hg, zero_mul]
    have hrel' := congrArg (derivative F) hrel
    have hnull : ∑ j ∈ s, C (v j) * taylor D σ (D (u j)) = 0 := by
      simpa only [Finset.sum_insert hi, hui, map_one, mul_one, map_add, map_sum, Derivation.leibniz,smul_eq_mul,derivative_C, mul_zero,add_zero,
        deriv_taylor, map_zero, Finset.sum_insert hi, hui, Derivation.map_one_eq_zero,
        mul_zero, zero_add] using hrel'
    have hc (j) (hj : j ∈ insert i s) : ∃ r, algebraMap k L r = u j := by
      apply hD
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hui]
      · exact ih _ hnull _ hj
    let r (j : ι) := if hj : j ∈ insert i s then (hc j hj).choose else 0
    have hr (j) (hj : j ∈ insert i s) : algebraMap k L (r j) = u j := by
      simpa only [r, dif_pos hj] using (hc j hj).choose_spec
    have hind : ∑ j ∈ insert i s, r j • v j = 0 := by
      have hf := congrArg (constantCoeff : F⟦X⟧ →+* F) hrel
      simp only [map_sum, map_mul, constantCoeff_C, constantCoeff_taylor, map_zero] at hf
      convert hf using 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [← hr j hj, σ.commutes, Algebra.smul_def, mul_comm]
    have hii := Finset.mem_insert_self i s
    have hz := linearIndependent_iff'.mp hv _ _ hind i hii
    have hvv := hr i hii
    simp [hz,hui] at hvv

variable {A : Type*} [Field A] [Algebra k A]

/-- Taylor embedding of one product factor and constant embedding of the other. -/
def chart (φ : A →ₐ[k] F) : A ⊗[k] L →ₐ[k] F⟦X⟧ :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k F F⟦X⟧).comp φ)
    (taylor D σ) (fun _ _ => Commute.all ..)

@[simp] theorem chart_tmul (φ : A →ₐ[k] F) (x : A) (y : L) :
    chart D σ φ (x ⊗ₜ[k] y) = C (φ x) * taylor D σ y := rfl

theorem chart_injective (φ : A →ₐ[k] F)
    (hD : ∀ b, D b = 0 → ∃ r, algebraMap k L r = b) : Function.Injective (chart D σ φ) := by
  classical
  suffices H : ∀ x, chart D σ φ x = 0 → x = 0 by
    intro a b hab
    exact sub_eq_zero.mp (H _ (by rw [map_sub, hab, sub_self]))
  intro x hx
  let b := Module.Free.chooseBasis k A
  obtain ⟨g, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  simp only [Finsupp.sum, map_sum, chart_tmul] at hx
  have lin : LinearIndependent k (fun j => φ (b j)) :=
    b.linearIndependent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)
  have H := relation D σ lin hD g.support g hx
  have : g = 0 := by
    ext j
    by_cases hj : j ∈ g.support
    · exact H j hj
    · exact Finsupp.notMem_support_iff.mp hj
  simp [this]

omit [CharZero F] in
/-- A square in a fraction field gives an even-order identity after clearing denominators. -/
theorem not_square_of_chart_order_one {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (f : R →+* F⟦X⟧) (hf : Function.Injective f)
    (d : R) (hd : (f d).order = 1) : ¬IsSquare (algebraMap R K d) := by
  rintro ⟨q,hq⟩
  let : IsDomain R := hf.isDomain _
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R q
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  have hR : d * (b*b) = a*a := by
    apply IsFractionRing.injective R K
    simp only [map_mul]
    rw [hq]; field_simp
  have hbF : f b ≠ 0 := (map_ne_zero_iff _ hf).mpr hb0
  have hdF : f d ≠ 0 := fun h => by simp [h] at hd
  have heq := congrArg f hR
  simp only [map_mul] at heq
  have haF : f a ≠ 0 := fun h => by simp [h, hbF, hdF] at heq
  have hval := congrArg order heq
  simp only [order_mul,hd] at hval
  have A := ENat.natCast_toNat (order_eq_top.not.mpr haF)
  have B := ENat.natCast_toNat (order_eq_top.not.mpr hbF)
  rw [← A, ← B] at hval
  have H : 1 + ((f b).order.toNat + (f b).order.toNat) = (f a).order.toNat + (f a).order.toNat :=
    by exact_mod_cast hval
  omega

variable (φ : A →ₐ[k] F)

/-- Difference of two coordinates on the two independent factors. -/
def gap (x : A) (y : L) : A ⊗[k] L := x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] y

@[simp] theorem chart_gap (x : A) (y : L) :
    chart D σ φ (gap x y) = C (φ x) - taylor D σ y := by simp [gap]

/-- The split chord discriminant in the tensor product, before passing to fractions. -/
def disc (a b : A) (c d : L) : A ⊗[k] L :=
  let δ := gap a c * gap b d
  δ * (4 - δ)

/-- At an aligned specialization of the first coordinates, a mismatch of the other
coordinates and a nonzero tangent give an order-one discriminant. -/
theorem disc_order {a b : A} {c d : L} (hz : φ a = σ c) (hw : φ b ≠ σ d) (hc : D c ≠ 0) :
    (chart D σ φ (disc a b c d)).order = 1 := by
  let x := chart D σ φ (gap a c)
  let y := chart D σ φ (gap b d)
  have hx : constantCoeff x = 0 := by simp [x,hz]
  have hy : constantCoeff y ≠ 0 := by simpa [y] using sub_ne_zero.mpr hw
  have ox : x.order = 1 := by
    apply (order_eq_nat (n := 1)).mpr
    refine ⟨?_, fun i hi => ?_⟩
    · have h : σ (D c) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hc
      simp [x, taylor, h]
    · obtain rfl : i = 0 := by omega
      simpa only [coeff_zero_eq_constantCoeff_apply] using hx
  have oy : y.order = 0 := by
    exact (order_eq_nat (n := 0)).mpr ⟨by simpa only [coeff_zero_eq_constantCoeff_apply] using hy,
      by simp⟩
  have hfour : (constantCoeff : F⟦X⟧ →+* F) 4 = 4 := map_ofNat _ _
  have hrest : constantCoeff (4-x*y) ≠ 0 := by simp [hx, hfour]
  have orest : (4-x*y).order = 0 := by
    exact (order_eq_nat (n := 0)).mpr ⟨by simpa only [coeff_zero_eq_constantCoeff_apply] using hrest,
      by simp⟩
  change (chart D σ φ ((gap a c * gap b d) * (4-gap a c*gap b d))).order = 1
  rw [map_mul, map_sub, map_ofNat, map_mul]
  change ((x*y)*(4-x*y)).order = 1
  simp only [order_mul, ox, oy, orest, add_zero]

/-- The square assumption forces the second coordinates to agree under EVERY
specialization to a common overfield aligning the first coordinates. -/
theorem matching_of_square {K : Type*} [Field K] [Algebra (A ⊗[k] L) K]
    [IsFractionRing (A ⊗[k] L) K] (hD : ∀ b, D b = 0 → ∃ r, algebraMap k L r = b)
    {a b : A} {c d : L} (hc : D c ≠ 0) (hz : φ a = σ c)
    (h : IsSquare (algebraMap (A ⊗[k] L) K (disc a b c d))) : φ b = σ d := by
  by_contra hw
  exact not_square_of_chart_order_one (chart D σ φ).toRingHom (chart_injective D σ φ hD)
    _ (disc_order D σ φ hz hw hc) h

end
end Erdos104.TaylorChart
