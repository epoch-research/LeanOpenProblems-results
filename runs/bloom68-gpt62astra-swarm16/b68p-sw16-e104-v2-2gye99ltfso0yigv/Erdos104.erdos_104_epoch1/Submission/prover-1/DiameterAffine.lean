import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Affine rigidity on the generic split diameter

The variables and all the correspondences live inside a single ambient field.
The auxiliary derivations used to prove rigidity are constructed, not postulated.
`exists_slope` differentiates a one-variable algebraic correspondence using its
separable minimal polynomial. Differentiating the diameter product in the `x`
and `y` directions gives equal slopes on paired inputs. The `s` direction
separates these inputs, forcing the common slopes to be constants. The resulting
quadratic identity in the transcendental `s` aligns the affine parameters.
-/

namespace Erdos104.DiameterAffine

open IntermediateField Polynomial
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `z` is an algebraic function of the single input `x` over `k`. -/
abbrev Univariate (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (x z : K) : Prop := IsAlgebraic k⟮x⟯ z

/-- A derivation on a formally étale algebra is uniquely determined by its restriction;
this is the existence direction, for a derivation already valued in the target algebra. -/
theorem extend_derivation_formallyEtale {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallyEtale S T] (d : Derivation R S T) :
    ∃ D : Derivation R T T, ∀ a, D (algebraMap S T a) = d a := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  let L := (d.liftKaehlerDifferential.liftBaseChange T).comp e.symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D R T), fun a ↦ ?_⟩
  change (d.liftKaehlerDifferential.liftBaseChange T) (e.symm
    (KaehlerDifferential.D R T (algebraMap S T a))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

private theorem derivation_on_basis [CharZero k] {ι : Type*} {b : ι → K}
    (hb : IsTranscendenceBasis k b) (v : ι → K) :
    ∃ D : Derivation k K K, ∀ i, D (b i) = v i := by
  let R := Algebra.adjoin k (Set.range b)
  let F := IntermediateField.adjoin k (Set.range b)
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsAlgebraic F K := hb.isAlgebraic_field
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale R K := Algebra.FormallyEtale.comp R F K
  let e := hb.1.aevalEquiv
  let : Algebra (MvPolynomial ι k) K := (MvPolynomial.aeval b).toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) K := .of_algebraMap_eq fun r ↦
    (MvPolynomial.aeval_C b r).symm
  let d := MvPolynomial.mkDerivation k v
  let dR : Derivation k R K := Derivation.mk' (d.toLinearMap.comp e.symm.toLinearMap) (by
    intro p q
    change d (e.symm (p * q)) = p • d (e.symm q) + q • d (e.symm p)
    rw [map_mul, Derivation.leibniz]
    simp only [Algebra.smul_def]
    change MvPolynomial.aeval b (hb.1.repr p) * _ + MvPolynomial.aeval b (hb.1.repr q) * _ = _
    rw [hb.1.aeval_repr, hb.1.aeval_repr]
    rfl)
  obtain ⟨D, hD⟩ := extend_derivation_formallyEtale dR
  refine ⟨D, fun i ↦ ?_⟩
  have h := hD (e (MvPolynomial.X i))
  change D (MvPolynomial.aeval b (MvPolynomial.X i)) = d (e.symm (e (MvPolynomial.X i))) at h
  simpa [d] using h

/-- Prescribe arbitrary ambient-field values of a derivation on any algebraically
independent family, even if the whole ambient extension is not finitely generated. -/
theorem exists_derivation [CharZero k] {ι : Type*} {t : ι → K}
    (ht : AlgebraicIndependent k t) (v : ι → K) :
    ∃ D : Derivation k K K, ∀ i, D (t i) = v i := by
  classical
  obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset ht.coe_range
  let f : ι → B := fun i ↦ ⟨t i, hsub ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h ↦ ht.injective (congrArg Subtype.val h)
  obtain ⟨D, hD⟩ := derivation_on_basis hB (Function.extend f v (fun _ ↦ 0))
  exact ⟨D, fun i ↦ (hD (f i)).trans (hf.extend_apply ..)⟩

/-- The chain rule, including rational expressions with inverses. -/
private theorem rational_slope {x a : K} (ha : a ∈ k⟮x⟯) :
    ∃ m ∈ k⟮x⟯, ∀ D : Derivation k K K, D a = m * D x := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain rfl : a = x := Set.mem_singleton_iff.mp ha
    exact ⟨1, one_mem _, fun _ ↦ (one_mul _).symm⟩
  | algebraMap a => exact ⟨0, zero_mem _, fun _ ↦ by simp⟩
  | add a b _ _ ia ib =>
    obtain ⟨m, hm, hma⟩ := ia
    obtain ⟨n, hn, hnb⟩ := ib
    exact ⟨m + n, add_mem hm hn, fun D ↦ by rw [map_add, hma, hnb, add_mul]⟩
  | inv a ha ia =>
    obtain ⟨m, hm, hma⟩ := ia
    exact ⟨-a⁻¹ ^ 2 * m, mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hm,
      fun D ↦ by rw [D.leibniz_inv, smul_eq_mul, hma, mul_assoc]⟩
  | mul a b ha hb ia ib =>
    obtain ⟨m, hm, hma⟩ := ia
    obtain ⟨n, hn, hnb⟩ := ib
    exact ⟨a * n + b * m, add_mem (mul_mem ha hn) (mul_mem hb hm),
      fun D ↦ by rw [D.leibniz, hma, hnb, smul_eq_mul, smul_eq_mul]; ring⟩

/-- Implicit differentiation for an algebraic correspondence in one variable.  A
single slope in the relative algebraic closure works for *all* ambient derivations. -/
theorem exists_slope [CharZero k] {x z : K} (hz : Univariate k x z) :
    ∃ m, Univariate k x m ∧ ∀ D : Derivation k K K, D z = m * D x := by
  let F := k⟮x⟯
  let E := algebraicClosure F K
  have hzE : z ∈ E := mem_algebraicClosure_iff.mpr hz
  have hF {a : K} (ha : a ∈ F) : a ∈ E := E.algebraMap_mem (⟨a, ha⟩ : F)
  have H (p : Polynomial F) : ∃ c ∈ E, ∀ D : Derivation k K K,
      D (aeval z p) = c * D x + aeval z p.derivative * D z := by
    induction p using Polynomial.induction_on' with
    | add p q ip iq =>
      obtain ⟨a, ha, da⟩ := ip
      obtain ⟨b, hb, db⟩ := iq
      refine ⟨a + b, add_mem ha hb, fun D ↦ ?_⟩
      rw [map_add, map_add, da, db, derivative_add, map_add]; ring
    | monomial n a =>
      obtain ⟨b, hb, db⟩ := rational_slope (k := k) a.property
      refine ⟨z ^ n * b, E.mul_mem (pow_mem hzE n) (hF hb), fun D ↦ ?_⟩
      simp only [aeval_monomial, derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, IntermediateField.algebraMap_apply, db]
      ring
  let p := minpoly F z
  have hr : aeval z p = 0 := minpoly.aeval F z
  have hne : aeval z p.derivative ≠ 0 :=
    (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero hr
  have he : aeval z p.derivative ∈ E := by
    exact Algebra.adjoin_le (S := E.toSubalgebra) (Set.singleton_subset_iff.mpr hzE)
      (Polynomial.aeval_mem_adjoin_singleton F z)
  obtain ⟨c, hc, h⟩ := H p
  refine ⟨-c / aeval z p.derivative, mem_algebraicClosure_iff.mp (E.div_mem (E.neg_mem hc) he),
    fun D ↦ ?_⟩
  have eq := h D
  rw [hr, map_zero] at eq
  field_simp [hne]
  linear_combination -eq

/-- Exchange for elements algebraic over a one-variable field. -/
theorem univariate_exchange {x z : K} (hz : Univariate k x z) (htr : Transcendental k z) :
    Univariate k z x := by
  let M := AlgebraicIndependent.matroid k K
  have hcl (S : Set K) (a : K) : a ∈ M.closure S ↔ IsAlgebraic (Algebra.adjoin k S) a := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rfl
  have hne : z ∉ M.closure ∅ := by
    intro h
    have halg := (hcl ∅ z).mp h
    rw [Algebra.adjoin_empty] at halg
    exact htr (Subalgebra.isAlgebraic_of_isAlgebraic_bot halg)
  have hzx : z ∈ M.closure (insert x ∅) := by
    simpa using (hcl {x} z).mpr (IntermediateField.isAlgebraic_adjoin_iff.mp hz)
  exact IntermediateField.isAlgebraic_adjoin_iff.mpr ((hcl _ _).mp (by
    simpa using (M.closure_exchange ⟨hzx, hne⟩).1))

/-- A moving input cannot have a nonconstant algebraic function with zero derivative. -/
theorem isAlgebraic_of_deriv_zero [CharZero k] (D : Derivation k K K) {x z : K}
    (hz : Univariate k x z) (hx : D x ≠ 0) (h0 : D z = 0) : IsAlgebraic k z := by
  by_contra htr
  obtain ⟨m, _, he⟩ := exists_slope (univariate_exchange hz htr)
  exact hx (by rw [he D, h0, mul_zero])

/-- Separate two independent inputs by a derivation: their relative one-variable
algebraic closures only share elements algebraic over the base. -/
theorem isAlgebraic_of_two_inputs [CharZero k] (D : Derivation k K K) {x u z : K}
    (hx : D x = 0) (hu : D u ≠ 0) (hzx : Univariate k x z) (hzu : Univariate k u z) :
    IsAlgebraic k z := by
  obtain ⟨_, _, he⟩ := exists_slope hzx
  exact isAlgebraic_of_deriv_zero D hzu hu (by rw [he D, hx, mul_zero])

/-- Relative algebraic constants are actual base-field elements if `k` is algebraically closed. -/
theorem mem_constants [IsAlgClosed k] {z : K} (hz : IsAlgebraic k z) :
    z ∈ Set.range (algebraMap k K) := by
  have h := mem_algebraicClosure_iff.mpr hz
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K),
    IntermediateField.mem_bot] at h

/-- In particular the two-input intersection conclusion needs only independence of the pair. -/
theorem isAlgebraic_of_independent_inputs [CharZero k] {x u z : K}
    (hxu : AlgebraicIndependent k ![x, u]) (hzx : Univariate k x z) (hzu : Univariate k u z) :
    IsAlgebraic k z := by
  obtain ⟨D, hD⟩ := exists_derivation hxu ![0, 1]
  exact isAlgebraic_of_two_inputs D (hD 0) (by rw [show D u = 1 from hD 1]; exact one_ne_zero)
    hzx hzu

private theorem affine_of_deriv [CharZero k] [IsAlgClosed k] (D : Derivation k K K)
    {x X : K} {a : k} (hX : Univariate k x X) (hx : D x = 1) (ha : D X = algebraMap k K a) :
    ∃ b : k, X = algebraMap k K a * x + algebraMap k K b := by
  have hmem : algebraMap k K a * x ∈ k⟮x⟯ :=
    mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k x)
  have halg : Univariate k x (X - algebraMap k K a * x) := hX.sub
    (isAlgebraic_algebraMap (⟨_, hmem⟩ : k⟮x⟯))
  have h0 : D (X - algebraMap k K a * x) = 0 := by simp [ha, hx]
  obtain ⟨b, hb⟩ := mem_constants
    (isAlgebraic_of_deriv_zero D halg (by rw [hx]; exact one_ne_zero) h0)
  exact ⟨b, by rw [hb]; ring⟩

private theorem affine_pair [CharZero k] [IsAlgClosed k] (D T : Derivation k K K)
    {x u X U : K} (hX : Univariate k x X) (hU : Univariate k u U)
    (hx : D x = 1) (hu : D u = 1) (htx : T x = 0) (htu : T u ≠ 0) (he : D X = D U) :
    ∃ a b b' : k, X = algebraMap k K a * x + algebraMap k K b ∧
      U = algebraMap k K a * u + algebraMap k K b' := by
  obtain ⟨m, hm, hmx⟩ := exists_slope hX
  obtain ⟨n, hn, hnu⟩ := exists_slope hU
  have h1 : D X = m := by rw [hmx D, hx, mul_one]
  have h2 : D U = n := by rw [hnu D, hu, mul_one]
  obtain ⟨a, ha⟩ := mem_constants (isAlgebraic_of_two_inputs T htx htu hm
    ((h1.symm.trans (he.trans h2)) ▸ hn))
  obtain ⟨b, hb⟩ := affine_of_deriv D hX hx (h1.trans ha.symm)
  obtain ⟨b', hb'⟩ := affine_of_deriv D hU hu (he.symm.trans (h1.trans ha.symm))
  exact ⟨a, b, b', hb, hb'⟩

private theorem align [CharZero k] {s : K} {r a b h c : k}
    (hs : Transcendental k s) (hr : r ≠ 0) (ha : a ≠ 0)
    (he : (algebraMap k K b - algebraMap k K a * s) *
      (algebraMap k K c - algebraMap k K h * (algebraMap k K r / s)) = algebraMap k K r) :
    b = 0 ∧ c = 0 ∧ h = a⁻¹ := by
  have hs0 : s ≠ 0 := by rintro rfl; exact hs isAlgebraic_zero
  let p : Polynomial k := (C b - C a * X) * (C c * X - C (h * r)) - C r * X
  have hp : p = 0 := (transcendental_iff_injective.mp hs) (by
    simp only [p, map_sub, map_mul, aeval_C, aeval_X, map_zero]
    have hh : algebraMap k K c * s - algebraMap k K h * algebraMap k K r =
        (algebraMap k K c - algebraMap k K h * (algebraMap k K r / s)) * s := by
      field_simp
    rw [hh, ← mul_assoc, he, sub_self])
  have eval (t : k) : (b - a * t) * (c * t - h * r) - r * t = 0 := by
    simpa [p] using congrArg (Polynomial.eval t) hp
  have hac : a * c = 0 := by linear_combination -(eval 1 + eval (-1) - 2 * (eval 0)) / 2
  have hc := (mul_eq_zero.mp hac).resolve_left ha
  subst c
  have hp' : (a * h - 1) * r = 0 := by linear_combination eval 1 - eval 0
  have hah := sub_eq_zero.mp ((mul_eq_zero.mp hp').resolve_right hr)
  have hh0 : h ≠ 0 := by rintro rfl; simp at hah
  have hbh : b * (h * r) = 0 := by linear_combination -(eval 0)
  refine ⟨(mul_eq_zero.mp hbh).resolve_right (mul_ne_zero hh0 hr), rfl, ?_⟩
  field_simp
  linear_combination hah

/-- A derivation fixing the input kills every algebraic function of that input. -/
theorem deriv_eq_zero [CharZero k] (D : Derivation k K K) {x z : K}
    (hz : Univariate k x z) (hx : D x = 0) : D z = 0 := by
  obtain ⟨m, _, h⟩ := exists_slope hz
  rw [h D, hx, mul_zero]

/-- Split diameter rigidity for an arbitrary nonzero diameter product `r`.
Nonconstancy of the first output alone suffices. The variables may belong to
arbitrary algebraic extensions of their respective one-variable fields. -/
theorem diameter_affine_of_ne_zero [CharZero k] [IsAlgClosed k] {r : k} (hr : r ≠ 0)
    {x y s X Y U V : K} (hind : AlgebraicIndependent k ![x, y, s])
    (hX : Univariate k x X) (hU : Univariate k (x + s) U)
    (hY : Univariate k y Y) (hV : Univariate k (y + algebraMap k K r / s) V)
    (hn : X ∉ Set.range (algebraMap k K)) (he : (X - U) * (Y - V) = algebraMap k K r) :
    ∃ A B C : k, A ≠ 0 ∧
      X = algebraMap k K A * x + algebraMap k K B ∧
      U = algebraMap k K A * (x + s) + algebraMap k K B ∧
      Y = algebraMap k K (A⁻¹) * y + algebraMap k K C ∧
      V = algebraMap k K (A⁻¹) * (y + algebraMap k K r / s) + algebraMap k K C := by
  let u := x + s
  let v := y + algebraMap k K r / s
  have hs : Transcendental k s := hind.transcendental 2
  have hs0 : s ≠ 0 := by rintro rfl; exact hs isAlgebraic_zero
  have hr0 : algebraMap k K r ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hr
  have hXU : X - U ≠ 0 := left_ne_zero_of_mul (he.trans_ne hr0)
  have hYV : Y - V ≠ 0 := right_ne_zero_of_mul (he.trans_ne hr0)
  have partials (a b c : K) : ∃ D : Derivation k K K, D x = a ∧ D y = b ∧ D s = c := by
    obtain ⟨D, hD⟩ := exists_derivation hind ![a, b, c]
    exact ⟨D, hD 0, hD 1, hD 2⟩
  obtain ⟨Dx, hxx, hxy, hxs⟩ := partials 1 0 0
  obtain ⟨Dy, hyx, hyy, hys⟩ := partials 0 1 0
  obtain ⟨T, htx, hty, hts⟩ := partials 0 0 1
  have hxu : Dx u = 1 := by simp [u, hxx, hxs]
  have hxv : Dx v = 0 := by simp [v, hxy, Dx.leibniz_div_const _ _ hxs]
  have hyu : Dy u = 0 := by simp [u, hyx, hys]
  have hyv : Dy v = 1 := by simp [v, hyy, Dy.leibniz_div_const _ _ hys]
  have htu : T u ≠ 0 := by simp [u, htx, hts]
  have htv : T v ≠ 0 := by simp [v, hty, hts, Derivation.leibniz_div, smul_eq_mul, hr0, hs0]
  have hxde : Dx X = Dx U := by
    have hd : (Y - V) * (Dx X - Dx U) = 0 := by
      simpa only [Derivation.leibniz, map_sub, deriv_eq_zero Dx hY hxy, deriv_eq_zero Dx hV hxv,
        sub_self, mul_zero, zero_add, smul_eq_mul, Derivation.map_algebraMap] using congrArg Dx he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hYV)
  have hyde : Dy Y = Dy V := by
    have hd : (X - U) * (Dy Y - Dy V) = 0 := by
      simpa only [Derivation.leibniz, map_sub, deriv_eq_zero Dy hX hyx, deriv_eq_zero Dy hU hyu,
        sub_self, mul_zero, add_zero, smul_eq_mul, Derivation.map_algebraMap] using congrArg Dy he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hXU)
  obtain ⟨a, b, b', hb, hb'⟩ := affine_pair Dx T hX hU hxx hxu htx htu hxde
  obtain ⟨h, c, c', hc, hc'⟩ := affine_pair Dy T hY hV hyy hyv hty htv hyde
  have ha : a ≠ 0 := by rintro rfl; exact hn ⟨b, by simpa using hb.symm⟩
  have hprod : (algebraMap k K (b - b') - algebraMap k K a * s) *
      (algebraMap k K (c - c') - algebraMap k K h * (algebraMap k K r / s)) = algebraMap k K r := by
    rw [hb, hb', hc, hc'] at he
    simp only [map_sub]
    linear_combination he
  obtain ⟨hB, hC, hh⟩ := align hs hr ha hprod
  obtain rfl := sub_eq_zero.mp hB
  obtain rfl := sub_eq_zero.mp hC
  subst h
  exact ⟨a, b, c, ha, hb, hb', hc, hc'⟩

/-- The split diameter `4`: the two old endpoints are `(x, y)` and `(x + s, y + 4 / s)`.
Their four univariate algebraic images satisfying the same diameter are obtained
by a single affine transformation with reciprocal coordinate slopes. -/
theorem diameter_affine [CharZero k] [IsAlgClosed k] {x y s X Y U V : K}
    (hind : AlgebraicIndependent k ![x, y, s])
    (hX : Univariate k x X) (hU : Univariate k (x + s) U)
    (hY : Univariate k y Y) (hV : Univariate k (y + 4 / s) V)
    (hn : X ∉ Set.range (algebraMap k K)) (he : (X - U) * (Y - V) = 4) :
    ∃ A B C : k, A ≠ 0 ∧
      X = algebraMap k K A * x + algebraMap k K B ∧
      U = algebraMap k K A * (x + s) + algebraMap k K B ∧
      Y = algebraMap k K (A⁻¹) * y + algebraMap k K C ∧
      V = algebraMap k K (A⁻¹) * (y + 4 / s) + algebraMap k K C := by
  simpa only [map_ofNat] using diameter_affine_of_ne_zero (r := (4 : k)) (by norm_num)
    hind hX hU hY (by simpa only [map_ofNat] using hV) hn (by simpa only [map_ofNat] using he)

end Erdos104.DiameterAffine
