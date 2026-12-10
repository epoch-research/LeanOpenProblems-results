import FormalConjecturesUtil

/-!
# Formal Taylor deformations and the simple-zero square obstruction

The left role is held constant in the ambient field; a derivation deforms the right role.
All series are formal. In particular, no convergence or extension of a derivation to the
ambient field is required.
-/

noncomputable section

namespace Erdos104.SquareTaylor

open PowerSeries

section Taylor

variable {k L K : Type*} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
variable (σ : L →ₐ[k] K) (D : Derivation k L L)

private def series (a : L) : K⟦X⟧ :=
  PowerSeries.mk fun n => σ ((D^[n] a) / n.factorial)

private theorem coeff_series (n : ℕ) (a : L) :
    coeff n (series σ D a) = σ ((D^[n] a) / n.factorial) := coeff_mk _ _

private theorem const_series (a : L) : constantCoeff (series σ D a) = σ a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_series]; simp

private theorem series_add (a b : L) : series σ D (a + b) = series σ D a + series σ D b := by
  ext n
  simp only [map_add, coeff_series, iterate_map_add, add_div]

private theorem series_of_deriv_zero {a : L} (h : D a = 0) : series σ D a = C (σ a) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, const_series]
  | succ n => simp [coeff_series, Function.iterate_succ_apply, h, iterate_map_zero]

variable [CharZero k]

private theorem derivative_series (a : L) : derivative K (series σ D a) = series σ D (D a) := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  ext n
  rw [coeff_derivative, coeff_series, coeff_series, Function.iterate_succ_apply, Nat.factorial_succ]
  simp only [map_div₀, map_natCast, Nat.cast_mul, Nat.cast_succ, map_mul, map_add, map_one]
  have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp

private theorem series_mul (a b : L) : series σ D (a * b) = series σ D a * series σ D b := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  ext n
  induction n generalizing a b with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, const_series]
  | succ n ih =>
    apply mul_right_cancel₀ (show (n : K) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero)
    rw [← coeff_derivative, ← coeff_derivative, derivative_series, D.leibniz, smul_eq_mul,
      smul_eq_mul, series_add, map_add, ih, ih, Derivation.leibniz]
    simp only [smul_eq_mul, derivative_series, map_add]

/-- Formal Taylor lift along `D`, with its coefficients embedded via `σ`. -/
def taylorAlgHom : L →ₐ[k] K⟦X⟧ where
  toFun := series σ D
  map_zero' := by simp [series_of_deriv_zero σ D (map_zero D)]
  map_one' := by simp [series_of_deriv_zero σ D D.map_one_eq_zero]
  map_add' := series_add σ D
  map_mul' := series_mul σ D
  commutes' r := by simp [series_of_deriv_zero σ D (D.map_algebraMap r), PowerSeries.algebraMap_apply]

/-- Coefficient formula, including the factorial in the source field. -/
theorem coeff_taylorAlgHom (n : ℕ) (a : L) :
    coeff n (taylorAlgHom σ D a) = σ ((D^[n] a) / n.factorial) := coeff_series ..

@[simp] theorem constantCoeff_taylorAlgHom (a : L) :
    constantCoeff (taylorAlgHom σ D a) = σ a := const_series ..

@[simp] theorem coeff_one_taylorAlgHom (a : L) : coeff 1 (taylorAlgHom σ D a) = σ (D a) := by
  simp [coeff_taylorAlgHom]

theorem taylorAlgHom_injective : Function.Injective (taylorAlgHom σ D) := (taylorAlgHom σ D).injective

/-- Formal differentiation intertwines the Taylor lift with the given derivation. -/
theorem derivative_taylorAlgHom (a : L) :
    derivative K (taylorAlgHom σ D a) = taylorAlgHom σ D (D a) := derivative_series ..

theorem taylorAlgHom_of_deriv_zero {a : L} (h : D a = 0) :
    taylorAlgHom σ D a = C (σ a) := series_of_deriv_zero _ _ h

theorem taylorAlgHom_of_deriv_one {a : L} (h : D a = 1) :
    taylorAlgHom σ D a = C (σ a) + PowerSeries.X := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  apply derivative.ext
  · simp [derivative_taylorAlgHom, h]
  · simp

end Taylor

section Parity

variable {R : Type*} [CommRing R] [IsDomain R]
variable {F : Type*} [Field F] [Algebra R⟦X⟧ F] [IsFractionRing R⟦X⟧ F]

/-- A nonzero regular element which is a square in the *fraction field* has even order.
No regularity at the origin of any proposed numerator/denominator presentation is assumed. -/
theorem even_order_of_isSquare_fraction {p : R⟦X⟧} (hp : p ≠ 0)
    (hs : IsSquare (algebraMap R⟦X⟧ F p)) : Even p.order.toNat := by
  obtain ⟨q, hq⟩ := hs.exists_sq
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R⟦X⟧ q
  have hb0 := nonZeroDivisors.ne_zero hb
  have hinj := IsFractionRing.injective R⟦X⟧ F
  have hbF := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) hb
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hbF)] at hq
  have he : p * b ^ 2 = a ^ 2 := hinj (by simpa only [map_mul, map_pow] using hq)
  have ha : a ≠ 0 := by
    intro ha
    exact mul_ne_zero hp (pow_ne_zero 2 hb0) (by simpa [ha] using he)
  have ho := congrArg PowerSeries.order he
  simp only [order_mul, order_pow, two_nsmul] at ho
  rw [← coe_toNat_order hp, ← coe_toNat_order hb0, ← coe_toNat_order ha] at ho
  have hnat : p.order.toNat + (b.order.toNat + b.order.toNat) = a.order.toNat + a.order.toNat :=
    by exact_mod_cast ho
  exact ⟨p.order.toNat / 2, by omega⟩

/-- The simple-zero test. `F` can in particular be either `FractionRing K⟦X⟧` or `LaurentSeries K`
over a field `K`. The square is in `F`, not assumed to be given in the power series ring. -/
theorem constantCoeff_eq_zero_of_simple_mul_isSquare {old fresh : R⟦X⟧}
    (h0 : constantCoeff old = 0) (h1 : coeff 1 old ≠ 0)
    (hs : IsSquare (algebraMap R⟦X⟧ F (old * fresh))) : constantCoeff fresh = 0 := by
  by_contra h
  have hold : old.order = 1 := le_antisymm (order_le 1 h1) (one_le_order_iff_constCoeff_eq_zero.2 h0)
  have hfresh : fresh.order = 0 := by_contra fun hn => h (order_ne_zero_iff_constCoeff_eq_zero.1 hn)
  have hprod : (old * fresh).order = 1 := by rw [order_mul, hold, hfresh, add_zero]
  have hne : old * fresh ≠ 0 := by intro hz; simp [hz] at hprod
  obtain ⟨m, hm⟩ := even_order_of_isSquare_fraction hne hs
  rw [hprod] at hm
  norm_num at hm
  omega

end Parity

/-- Direct Laurent-series spelling for square identities written using the standard coercion. -/
theorem constantCoeff_eq_zero_of_laurent_square {K : Type*} [Field K] {old fresh : K⟦X⟧}
    {q : LaurentSeries K} (h0 : constantCoeff old = 0) (h1 : coeff 1 old ≠ 0)
    (he : q ^ 2 = (old : LaurentSeries K) * (fresh : LaurentSeries K)) : constantCoeff fresh = 0 := by
  apply constantCoeff_eq_zero_of_simple_mul_isSquare (F := LaurentSeries K) h0 h1
  exact (isSquare_iff_exists_sq _).2 ⟨q, (map_mul _ _ _).trans he.symm⟩

section Discriminant

/-- Split-coordinate distance parameter. -/
def splitD {A : Type*} [Ring A] (x y u v : A) : A := (x - u) * (y - v)

/-- The quadratic discriminant in the split distance parameter. -/
def disc {A : Type*} [Ring A] (d : A) : A := d * (d - 4)

theorem disc_eq_zero_iff {A : Type*} [Ring A] [NoZeroDivisors A] {d : A} :
    disc d = 0 ↔ d = 0 ∨ d = 4 := by simp [disc, sub_eq_zero]

theorem disc_splitD_eq_zero_iff {A : Type*} [Ring A] [NoZeroDivisors A] {x y u v : A} :
    disc (splitD x y u v) = 0 ↔ x = u ∨ y = v ∨ splitD x y u v = 4 := by
  rw [disc_eq_zero_iff]; simp [splitD, or_assoc, sub_eq_zero]

variable {K : Type*} [Field K]

@[simp] theorem constantCoeff_disc (d : K⟦X⟧) : constantCoeff (disc d) = disc (constantCoeff d) := by
  simp only [disc, map_mul, map_sub, map_ofNat]

theorem coeff_one_disc (d : K⟦X⟧) : coeff 1 (disc d) = (2 * constantCoeff d - 4) * coeff 1 d := by
  have hc : coeff 1 (4 : K⟦X⟧) = 0 := by
    rw [← map_ofNat (C : K →+* K⟦X⟧) 4]; simp
  simp only [disc, coeff_one_mul, map_sub, map_ofNat, hc, sub_zero]
  ring

variable {F : Type*} [Field F] [Algebra K⟦X⟧ F] [IsFractionRing K⟦X⟧ F]

/-- Transversality of the old split distance to either branch value forces vanishing of the
other discriminant. The two branch values must be distinct. -/
theorem constantCoeff_eq_zero_of_disc_mul_isSquare {d fresh : K⟦X⟧} (h4 : (4 : K) ≠ 0)
    (hbranch : constantCoeff d = 0 ∨ constantCoeff d = 4) (hreg : coeff 1 d ≠ 0)
    (hs : IsSquare (algebraMap K⟦X⟧ F (disc d * fresh))) : constantCoeff fresh = 0 := by
  apply constantCoeff_eq_zero_of_simple_mul_isSquare (old := disc d) _ _ hs
  · exact (constantCoeff_disc d).trans (disc_eq_zero_iff.2 hbranch)
  · rw [coeff_one_disc]
    apply mul_ne_zero _ hreg
    rcases hbranch with h | h
    · simpa [h] using h4
    · simpa [h, two_mul] using h4

end Discriminant

section DeformedDistance

variable {k L K : Type*} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K] [CharZero k]
variable (σ : L →ₐ[k] K) (D : Derivation k L L)

/-- Split distance of a constant endpoint to a Taylor-deformed endpoint. -/
def taylorD (x y : K) (u v : L) : K⟦X⟧ :=
  splitD (C x) (C y) (taylorAlgHom σ D u) (taylorAlgHom σ D v)

@[simp] theorem constantCoeff_taylorD (x y : K) (u v : L) :
    constantCoeff (taylorD σ D x y u v) = splitD x y (σ u) (σ v) := by simp [taylorD, splitD]

theorem coeff_one_taylorD (x y : K) (u v : L) : coeff 1 (taylorD σ D x y u v) =
    -(σ (D u) * (y - σ v) + σ (D v) * (x - σ u)) := by
  simp [taylorD, splitD, coeff_one_mul]; ring

variable {F : Type*} [Field F] [Algebra K⟦X⟧ F] [IsFractionRing K⟦X⟧ F]
variable {σ D} {x y x' y' : K} {u v u' v' : L}

/-- The necessary new-time equation at a transverse old-time collision or diameter. -/
theorem disc_eq_zero_of_taylor_square
    (hbranch : splitD x y (σ u) (σ v) = 0 ∨ splitD x y (σ u) (σ v) = 4)
    (hreg : σ (D u) * (y - σ v) + σ (D v) * (x - σ u) ≠ 0)
    (hs : IsSquare (algebraMap K⟦X⟧ F
      (disc (taylorD σ D x y u v) * disc (taylorD σ D x' y' u' v')))) :
    disc (splitD x' y' (σ u') (σ v')) = 0 := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  have h := constantCoeff_eq_zero_of_disc_mul_isSquare (by norm_num : (4 : K) ≠ 0)
    (by simpa only [constantCoeff_taylorD] using hbranch)
    (by simpa only [coeff_one_taylorD, neg_ne_zero] using hreg) hs
  simpa only [constantCoeff_disc, constantCoeff_taylorD] using h

/-- Move `u` at unit speed, holding `v` fixed. At a collision in `x`, only `y ≠ σ v` is
needed; at a diameter this nondegeneracy is automatic. -/
theorem disc_eq_zero_of_x_direction (hu : D u = 1) (hv : D v = 0)
    (h : (x = σ u ∧ y ≠ σ v) ∨ splitD x y (σ u) (σ v) = 4)
    (hs : IsSquare (algebraMap K⟦X⟧ F
      (disc (taylorD σ D x y u v) * disc (taylorD σ D x' y' u' v')))) :
    disc (splitD x' y' (σ u') (σ v')) = 0 := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  apply disc_eq_zero_of_taylor_square _ _ hs
  · rcases h with ⟨hx, _⟩ | h4
    · exact Or.inl (by simp [splitD, hx])
    · exact Or.inr h4
  · simp only [hu, hv, map_one, map_zero, one_mul, zero_mul, add_zero, sub_ne_zero]
    rcases h with ⟨_, hy⟩ | h4
    · exact hy
    · rintro rfl; norm_num [splitD] at h4

/-- Symmetric version moving the second split coordinate. -/
theorem disc_eq_zero_of_y_direction (hu : D u = 0) (hv : D v = 1)
    (h : (y = σ v ∧ x ≠ σ u) ∨ splitD x y (σ u) (σ v) = 4)
    (hs : IsSquare (algebraMap K⟦X⟧ F
      (disc (taylorD σ D x y u v) * disc (taylorD σ D x' y' u' v')))) :
    disc (splitD x' y' (σ u') (σ v')) = 0 := by
  let : CharZero K := Algebra.charZero_of_charZero k K
  apply disc_eq_zero_of_taylor_square _ _ hs
  · rcases h with ⟨hy, _⟩ | h4
    · exact Or.inl (by simp [splitD, hy])
    · exact Or.inr h4
  · simp only [hu, hv, map_one, map_zero, one_mul, zero_mul, zero_add, sub_ne_zero]
    rcases h with ⟨_, hx⟩ | h4
    · exact hx
    · rintro rfl; norm_num [splitD] at h4

end DeformedDistance

section Tensor

open scoped TensorProduct

variable {k E L K : Type*} [Field k] [Field E] [Field L] [Field K]
variable [Algebra k E] [Algebra k L] [Algebra k K] [CharZero k]
variable (ε : E →ₐ[k] K) (σ : L →ₐ[k] K) (D : Derivation k L L)

/-- Send the left role to constants and the right role by its Taylor expansion. -/
def tensorTaylor : E ⊗[k] L →ₐ[k] K⟦X⟧ :=
  Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k K K⟦X⟧).comp ε) (taylorAlgHom σ D)

@[simp] theorem tensorTaylor_tmul (a : E) (b : L) :
    tensorTaylor ε σ D (a ⊗ₜ[k] b) = C (ε a) * taylorAlgHom σ D b := rfl

@[simp] theorem constantCoeff_tensorTaylor (z : E ⊗[k] L) :
    constantCoeff (tensorTaylor ε σ D z) = Algebra.TensorProduct.productMap ε σ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul => simp
  | add z w hz hw => simp [hz, hw]

/-- The split distance in the original tensor ring (before deforming). -/
def tensorD (k : Type*) [Field k] {E L : Type*} [Field E] [Field L] [Algebra k E] [Algebra k L]
    (x y : E) (u v : L) : E ⊗[k] L :=
  splitD (x ⊗ₜ[k] 1) (y ⊗ₜ[k] 1) (1 ⊗ₜ[k] u) (1 ⊗ₜ[k] v)

@[simp] theorem tensorTaylor_tensorD (x y : E) (u v : L) :
    tensorTaylor ε σ D (tensorD k x y u v) = taylorD σ D (ε x) (ε y) u v := by
  simp [tensorD, taylorD, splitD]

@[simp] theorem tensorTaylor_disc (z : E ⊗[k] L) :
    tensorTaylor ε σ D (disc z) = disc (tensorTaylor ε σ D z) := by
  simp only [disc, map_mul, map_sub, map_ofNat]

end Tensor

section Transport

variable {A B Q F : Type*} [CommRing A] [CommRing B]
variable [Field Q] [Algebra A Q] [IsFractionRing A Q] [Field F] [Algebra B F] [IsFractionRing B F]

/-- Transport a generic square along an embedding of domains; neither chosen fraction field has
to be the `FractionRing` type. Applied to `tensorTaylor`, injectivity is an input about the
*deformed tensor map*, not injectivity of the two endpoint field maps in isolation. -/
theorem isSquare_map_fraction (f : A →+* B) (hf : Function.Injective f) {z : A}
    (hs : IsSquare (algebraMap A Q z)) : IsSquare (algebraMap B F (f z)) := by
  let g := (algebraMap B F).comp f
  have hg : Function.Injective g := (IsFractionRing.injective B F).comp hf
  simpa only [IsFractionRing.lift_algebraMap, RingHom.comp_apply, g] using
    (hs.map (IsFractionRing.lift hg : Q →+* F))

/-- A cleared square may also be transported through a noninjective evaluation, as long as
its particular denominator does not vanish *identically* after evaluating. A zero constant
coefficient of that denominator is harmless. -/
theorem isSquare_map_of_cleared (f : A →+* B) {p q z : A} (hq : f q ≠ 0)
    (he : z * q ^ 2 = p ^ 2) : IsSquare (algebraMap B F (f z)) := by
  let g := (algebraMap B F).comp f
  have hqF : g q ≠ 0 := fun h => hq ((IsFractionRing.injective B F) (h.trans (map_zero _).symm))
  apply (isSquare_iff_exists_sq _).2
  use g p / g q
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hqF)]
  exact (show g z * g q ^ 2 = g p ^ 2 by simpa only [map_mul, map_pow] using congrArg g he)

/-- In a normal source ring the denominator issue disappears, even for a noninjective
specialization: a fraction whose square belongs to the ring itself belongs to the ring. -/
theorem isSquare_of_isSquare_fraction [IsIntegrallyClosed A] {z : A}
    (hs : IsSquare (algebraMap A Q z)) : IsSquare z := by
  obtain ⟨q, hq⟩ := hs.exists_sq
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := A) (x := q) (by decide : 0 < 2) (hq ▸ isIntegral_algebraMap (A := Q) (x := z))
  exact (isSquare_iff_exists_sq _).2 ⟨p, (IsFractionRing.injective A Q) (by rw [map_pow, hp, hq])⟩

end Transport

end Erdos104.SquareTaylor
