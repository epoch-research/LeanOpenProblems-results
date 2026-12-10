import Mathlib

/-! # Coordinate derivations for a generic line

The slope and intercept form a transcendence basis of the common field. We work with
`Derivation`, not a global `Differential` instance, so both coordinate directions are
available simultaneously. The ground field need only be algebraically closed for the
identification of the joint constants with its image.
-/

namespace AbelCoords104

open IntermediateField Polynomial

noncomputable section

section Prescribe

-- The construction by formally étale base change follows `IndepDeriv` (board f-133).
open KaehlerDifferential

/-- Extend a derivation with values in a module along a formally étale algebra. -/
theorem exists_extension {R S T V : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup V] [Module R V] [Module S V] [Module T V]
    [IsScalarTower R S V] [IsScalarTower S T V] [IsScalarTower R T V] (d : Derivation R S V) :
    ∃ D : Derivation R T V, ∀ s, D (algebraMap S T s) = d s := by
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let f := d.liftKaehlerDifferential.liftBaseChange T
  refine ⟨(f.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D R T), fun s ↦ ?_⟩
  change f ((tensorKaehlerEquivOfFormallyEtale R S T).symm
    (KaehlerDifferential.D R T (algebraMap S T s))) = d s
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [f]

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] {t : ι → F}

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Values on a separating transcendence basis may be prescribed arbitrarily. -/
theorem exists_derivation_of_isSeparable (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (adjoin k (Set.range t)) F] (g : ι → F) :
    ∃ D : Derivation k F F, ∀ i, D (t i) = g i := by
  let P := MvPolynomial ι k
  let A := Algebra.adjoin k (Set.range t)
  let K := adjoin k (Set.range t)
  let : Algebra P F := (MvPolynomial.aeval (R := k) t).toRingHom.toAlgebra
  let : Algebra P K := ((algebraMap A K).comp ht.aevalEquiv.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower k P F := IsScalarTower.of_algebraMap_eq fun c ↦
    ((MvPolynomial.aeval (R := k) t).commutes c).symm
  have : IsScalarTower P K F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing P K := IsFractionRing.of_ringEquiv_left ht.aevalEquiv.toRingEquiv
    (fun _ ↦ rfl)
  have : Algebra.FormallyEtale P K := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale K F := .of_isSeparable K F
  have : Algebra.FormallyEtale P F := .comp P K F
  let d : Derivation k P F := MvPolynomial.mkDerivation k g
  obtain ⟨D, hD⟩ := exists_extension (T := F) d
  refine ⟨D, fun i ↦ ?_⟩
  have h := hD (MvPolynomial.X i)
  change D (MvPolynomial.aeval t (MvPolynomial.X i : P)) = d (MvPolynomial.X i) at h
  rw [MvPolynomial.aeval_X] at h
  exact h.trans (MvPolynomial.mkDerivation_X (R := k) g i)

/-- No spanning hypothesis is necessary for existence: complete the independent family
before prescribing the values. -/
theorem exists_derivation [CharZero k] (ht : AlgebraicIndependent k t) (g : ι → F) :
    ∃ D : Derivation k F F, ∀ i, D (t i) = g i := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨s, hsub, hs⟩ := exists_isTranscendenceBasis_superset ht.to_subtype_range
  have := hs.isAlgebraic_field
  obtain ⟨D, hD⟩ := exists_derivation_of_isSeparable hs.1
    (fun z : s ↦ Function.extend t g 0 z.val)
  exact ⟨D, fun i ↦ (hD ⟨t i, hsub ⟨i, rfl⟩⟩).trans (ht.injective.extend_apply g 0 i)⟩

end Prescribe

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

section Vanish

variable {V : Type*} [AddCommGroup V] [Module k V] [Module F V]

/-- If a derivation kills the coefficient field, it kills each separable algebraic
element, even for derivations taking values in a larger vector space. -/
theorem vanishes_of_isSeparable {K : Type*} [Field K] [Algebra K F]
    (D : Derivation k F V) (hK : ∀ a : K, D (algebraMap K F a) = 0)
    {z : F} (hz : IsSeparable K z) : D z = 0 := by
  let : Module K V := Module.compHom V (algebraMap K F)
  let d : Derivation K F V := {
    toFun := D
    map_add' := D.map_add
    map_smul' := fun c a ↦ by
      rw [Algebra.smul_def]
      change D (algebraMap K F c * a) = algebraMap K F c • D a
      simp [Derivation.leibniz, hK]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have h := d.map_aeval (minpoly K z) z
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hz.aeval_derivative_ne_zero (minpoly.aeval K z))

/-- Vanishing propagates across *field* adjunction (inverses included). -/
theorem vanishes_on_adjoin (D : Derivation k F V) {s : Set F} (hs : ∀ a ∈ s, D a = 0)
    {a : F} (ha : a ∈ adjoin k s) : D a = 0 := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact hs a ha
  | algebraMap a => exact D.map_algebraMap a
  | add a b _ _ ha hb => simp [ha, hb]
  | inv a _ ha => simp [Derivation.leibniz_inv, ha]
  | mul a b _ _ ha hb => simp [Derivation.leibniz, ha, hb]

/-- Vanishing on a set propagates through its relative algebraic closure. -/
theorem vanishes_of_isAlgebraic_adjoin [CharZero k] (D : Derivation k F V)
    {s : Set F} (hs : ∀ a ∈ s, D a = 0) {z : F} (hz : IsAlgebraic (adjoin k s) z) : D z = 0 := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  apply vanishes_of_isSeparable (K := adjoin k s) D (fun a ↦ vanishes_on_adjoin D hs a.2)
  exact (minpoly.irreducible hz.isIntegral).separable

/-- A derivation on an algebraic extension of a rational function field is determined by
its values on the named generators, also for derivations valued in an extension. -/
theorem ext_of_isAlgebraic_adjoin [CharZero k] {s : Set F}
    (halg : Algebra.IsAlgebraic (adjoin k s) F) {D E : Derivation k F V}
    (h : ∀ a ∈ s, D a = E a) : D = E := by
  apply Derivation.ext
  intro z
  exact sub_eq_zero.mp (vanishes_of_isAlgebraic_adjoin (D - E)
    (fun a ha ↦ sub_eq_zero.mpr (h a ha)) (halg.1 z))

end Vanish

/-- Package a pair of normalized directions. Commutation and the constants are theorems,
not extra fields a caller must supply. -/
@[ext] structure Coords (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F] (m b : F) where
  M : Derivation k F F
  B : Derivation k F F
  M_m : M m = 1
  B_m : B m = 0
  M_b : M b = 0
  B_b : B b = 1

attribute [simp] Coords.M_m Coords.B_m Coords.M_b Coords.B_b

variable [CharZero k] {m b : F}

/-- The normalized coordinate directions (unique when the pair is a basis). -/
def coordinates (h : AlgebraicIndependent k ![m,b]) : Coords k m b :=
  let hM := exists_derivation h (![1,0] : Fin 2 → F)
  let hB := exists_derivation h (![0,1] : Fin 2 → F)
  ⟨hM.choose, hB.choose, hM.choose_spec 0, hB.choose_spec 0, hM.choose_spec 1, hB.choose_spec 1⟩

omit [CharZero k] in
/-- Turn the raw field presentation into the basis used by the API. -/
theorem pair_basis (h : AlgebraicIndependent k ![m,b]) (halg : Algebra.IsAlgebraic (adjoin k {m,b}) F) :
    IsTranscendenceBasis k ![m,b] := by
  apply h.isTranscendenceBasis_iff_isAlgebraic.mpr
  refine ⟨fun z ↦ IntermediateField.isAlgebraic_adjoin_iff.mp ?_⟩
  have hr : Set.range ![m,b] = {m,b} := by ext a; simp [or_comm]
  rw [hr]
  exact halg.1 z

namespace Coords

variable (c : Coords k m b)

theorem derivation_ext {V : Type*} [AddCommGroup V] [Module k V] [Module F V]
    (h : IsTranscendenceBasis k ![m,b]) {D E : Derivation k F V}
    (hm : D m = E m) (hb : D b = E b) : D = E :=
  ext_of_isAlgebraic_adjoin h.isAlgebraic_field (by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption)

/-- The change-of-basis identity for every `k`-derivation of the common field. -/
theorem expand (h : IsTranscendenceBasis k ![m,b]) (D : Derivation k F F) :
    D = D m • c.M + D b • c.B :=
  derivation_ext h (by simp) (by simp)

/-- The commutator kills both coordinates, so vanishes on the common field. -/
theorem comm (h : IsTranscendenceBasis k ![m,b]) (z : F) : c.M (c.B z) = c.B (c.M z) := by
  have H : ⁅c.M, c.B⁆ = 0 := derivation_ext h (by simp [Derivation.commutator_apply])
    (by simp [Derivation.commutator_apply])
  exact sub_eq_zero.mp (Derivation.congr_fun H z)

/-- Over any characteristic-zero constants, the joint kernel is precisely the relative
algebraic closure. -/
theorem isAlgebraic_iff (h : IsTranscendenceBasis k ![m,b]) (z : F) :
    IsAlgebraic k z ↔ c.M z = 0 ∧ c.B z = 0 := by
  constructor
  · intro hz
    exact ⟨vanishes_of_isSeparable c.M c.M.map_algebraMap (minpoly.irreducible hz.isIntegral).separable,
      vanishes_of_isSeparable c.B c.B.map_algebraMap (minpoly.irreducible hz.isIntegral).separable⟩
  · rintro ⟨hM, hB⟩
    by_contra ht
    obtain ⟨D, hD⟩ := exists_derivation (algebraicIndependent_iff_transcendental.mpr ht)
      (fun _ ↦ (1 : F))
    have hone : D z = 1 := hD 0
    have hzero := Derivation.congr_fun (c.expand h D) z
    simp [hM, hB, hone] at hzero

/-- Joint constants in exactly the form needed for coefficient descent. -/
theorem mem_range_iff [IsAlgClosed k] (h : IsTranscendenceBasis k ![m,b]) (z : F) :
    z ∈ Set.range (algebraMap k F) ↔ c.M z = 0 ∧ c.B z = 0 := by
  rw [← c.isAlgebraic_iff h, ← mem_algebraicClosure_iff,
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F), mem_bot]

end Coords

/-- Any derivation that kills `x` kills all elements algebraic over `k(x)`. -/
theorem vanishes_unary {x v : F} (D : Derivation k F F) (hx : D x = 0)
    (hv : IsAlgebraic k⟮x⟯ v) : D v = 0 :=
  vanishes_of_isAlgebraic_adjoin D (by simpa using hx) hv

omit [CharZero k] in
/-- Independence of an ordered pair, in the sequential field-adjunction formulation. -/
theorem independent_pair_iff {x z : F} : AlgebraicIndependent k ![x,z] ↔
    Transcendental k x ∧ Transcendental k⟮x⟯ z := by
  let t : Option (Fin 1) → F := fun o ↦ o.elim z ![x]
  have he : t ∘ finSuccEquivLast = ![x,z] := by funext i; fin_cases i <;> rfl
  rw [algebraicIndependent_equiv' finSuccEquivLast he]
  change AlgebraicIndependent k (fun o : Option (Fin 1) ↦ o.elim z ![x]) ↔ _
  rw [AlgebraicIndependent.option_iff, algebraicIndependent_iff_transcendental,
    IntermediateField.transcendental_adjoin_iff]
  rw [show Set.range ![x] = {x} by ext; simp]

omit [CharZero k] in
/-- In a common field with a two-element basis, any independent pair is another basis. -/
theorem pair_basis_of_independent {u v : F} (h : IsTranscendenceBasis k ![m,b])
    (huv : AlgebraicIndependent k ![u,v]) : IsTranscendenceBasis k ![u,v] :=
  huv.isTranscendenceBasis_of_lift_trdeg_le_of_finite h.lift_cardinalMk_eq_trdeg.symm.le

/-- Converse unary test for extraction of curve differentials: the kernel of a nonzero
derivation annihilating a transcendental `x` is the relative algebraic closure of `k(x)`.
It is enough for the *ambient field* to have a two-element basis. -/
theorem unary_iff {x v : F} (h : IsTranscendenceBasis k ![m,b])
    (hx : Transcendental k x) {D : Derivation k F F} (hD : D ≠ 0) (hdx : D x = 0) :
    IsAlgebraic k⟮x⟯ v ↔ D v = 0 := by
  refine ⟨vanishes_unary D hdx, fun hv ↦ ?_⟩
  by_contra ht
  have h' := pair_basis_of_independent h (independent_pair_iff.2 ⟨hx, ht⟩)
  exact hD (Coords.derivation_ext h' hdx hv)

namespace Coords

variable (c : Coords k m b) {x y v : F}

/-- A unary slot on `y = m*x + b` moves nontrivially in the intercept direction
and has slope velocity `x * B x`. This needs only the four coordinate values. -/
theorem slot (hy : IsAlgebraic k⟮x⟯ y) (hline : y = m * x + b) :
    c.M x = x * c.B x ∧ c.B x ≠ 0 := by
  have hMy : c.M y = m * c.M x + x := by simp [hline, Derivation.leibniz]
  have hBy : c.B y = m * c.B x + 1 := by simp [hline, Derivation.leibniz]
  constructor
  · let D := c.B x • c.M - c.M x • c.B
    have hDx : D x = 0 := by simp [D, mul_comm]
    have hDy := vanishes_unary D hDx hy
    change c.B x * c.M y - c.M x * c.B y = 0 at hDy
    rw [hMy, hBy] at hDy
    linear_combination -hDy
  · intro hx
    have hDy := vanishes_unary c.B hx hy
    simp [hDy, hx] at hBy

/-- Every unary algebraic weight (or velocity) on this slot is transported by `M - x B`. -/
theorem slot_weight (hy : IsAlgebraic k⟮x⟯ y) (hline : y = m * x + b)
    (hv : IsAlgebraic k⟮x⟯ v) : (c.M - x • c.B) v = 0 :=
  vanishes_unary _ (sub_eq_zero.mpr (c.slot hy hline).1) hv

/-- The converse kernel test gives a way to *recognize* unary weights. -/
theorem slot_weight_iff (h : IsTranscendenceBasis k ![m,b]) (hx : Transcendental k x)
    (hy : IsAlgebraic k⟮x⟯ y) (hline : y = m * x + b) :
    IsAlgebraic k⟮x⟯ v ↔ (c.M - x • c.B) v = 0 := by
  apply unary_iff h hx _ (sub_eq_zero.mpr (c.slot hy hline).1)
  intro he
  simpa using Derivation.congr_fun he m

end Coords

section BaseChange

variable (L : Type*) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- Unique extension, with its pointwise compatibility, through *any* algebraic
extension in characteristic zero. In particular one may use `AlgebraicClosure F`. -/
theorem existsUnique_extension [Algebra.IsAlgebraic F L] (D : Derivation k F F) :
    ∃! d : Derivation k L L, ∀ z : F, d (algebraMap F L z) = algebraMap F L (D z) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.FormallyEtale F L := .of_isSeparable F L
  obtain ⟨d, hd⟩ := exists_extension (T := L) ((Algebra.linearMap F L).compDer D)
  refine ⟨d, hd, fun e he ↦ Derivation.ext fun z ↦ sub_eq_zero.mp ?_⟩
  exact vanishes_of_isSeparable (e - d) (fun a ↦ sub_eq_zero.mpr ((he a).trans (hd a).symm))
    (Algebra.IsSeparable.isSeparable F z)

/-- The unique extended derivation, chosen without any `Differential` instances. -/
def extendDerivation [Algebra.IsAlgebraic F L] (D : Derivation k F F) : Derivation k L L :=
  (existsUnique_extension L D).exists.choose

@[simp] theorem extendDerivation_apply [Algebra.IsAlgebraic F L] (D : Derivation k F F) (z : F) :
    extendDerivation L D (algebraMap F L z) = algebraMap F L (D z) :=
  (existsUnique_extension L D).exists.choose_spec z

/-- Coordinate pair on an algebraic extension, including the extension where the unary
weights live. Both projections restrict to the original derivations. -/
def Coords.baseChange [Algebra.IsAlgebraic F L] (c : Coords k m b) :
    Coords k (algebraMap F L m) (algebraMap F L b) where
  M := extendDerivation L c.M
  B := extendDerivation L c.B
  M_m := by simp
  B_m := by simp
  M_b := by simp
  B_b := by simp

@[simp] theorem Coords.baseChange_M_apply [Algebra.IsAlgebraic F L] (c : Coords k m b) (z : F) :
    (c.baseChange L).M (algebraMap F L z) = algebraMap F L (c.M z) := extendDerivation_apply ..

@[simp] theorem Coords.baseChange_B_apply [Algebra.IsAlgebraic F L] (c : Coords k m b) (z : F) :
    (c.baseChange L).B (algebraMap F L z) = algebraMap F L (c.B z) := extendDerivation_apply ..

omit [CharZero k] in
/-- A two-element basis stays a basis upstairs; commutation and the joint-constants
theorem can therefore be applied in the enlarged field without new hypotheses. -/
theorem pair_basis_algebraMap [Algebra.IsAlgebraic F L] (h : IsTranscendenceBasis k ![m,b]) :
    IsTranscendenceBasis k ![algebraMap F L m, algebraMap F L b] := by
  have H : algebraMap F L ∘ ![m,b] = ![algebraMap F L m, algebraMap F L b] := by
    funext i; fin_cases i <;> rfl
  rw [← H]
  exact h.algebraMap_comp

omit [CharZero k] in
/-- Lift a unary polynomial relation from `F` into a common overfield; no algebraicity
of the overfield is needed for this direction. -/
theorem unary_algebraMap {x y : F} (hy : IsAlgebraic k⟮x⟯ y) :
    IsAlgebraic k⟮algebraMap F L x⟯ (algebraMap F L y) :=
  ((isAlgebraic_algebraMap_iff (R := k⟮x⟯) (algebraMap F L).injective).2 hy).extendScalars
    (algebraMap k⟮x⟯ k⟮algebraMap F L x⟯).injective

end BaseChange


section Change

/-- Jacobian evaluated by a pair of derivations; arguments are ordered `(m,b)`. -/
def jacobian (U V : Derivation k F F) (m b : F) : F := U m * V b - U b * V m

/-- Explicit inverse Jacobian. No independence or commutation is assumed here: the
nonzero determinant alone gives the four normalization identities. -/
def inverseJacobian (U V : Derivation k F F) (m b : F) (hJ : jacobian U V m b ≠ 0) :
    Coords k m b where
  M := (jacobian U V m b)⁻¹ • (V b • U - U b • V)
  B := (jacobian U V m b)⁻¹ • (U m • V - V m • U)
  M_m := by
    change _⁻¹ * (V b * U m - U b * V m) = 1
    rw [mul_comm (V b)]
    exact inv_mul_cancel₀ hJ
  B_m := by simp [mul_comm]
  M_b := by simp [mul_comm]
  B_b := by
    change _⁻¹ * (U m * V b - V m * U b) = 1
    rw [mul_comm (V m)]
    exact inv_mul_cancel₀ hJ

namespace Coords

variable {u v : F}

/-- Normalization implies algebraic independence, even without a spanning assumption. -/
theorem independent (c : Coords k m b) : AlgebraicIndependent k ![m,b] := by
  apply independent_pair_iff.2
  constructor
  · intro hm
    simpa using vanishes_of_isSeparable c.M c.M.map_algebraMap
      (minpoly.irreducible hm.isIntegral).separable
  · intro hb
    simpa using vanishes_unary c.B c.B_m hb

/-- The coordinate directions are unique on the common field. -/
theorem unique (h : IsTranscendenceBasis k ![m,b]) (c d : Coords k m b) : c = d :=
  Coords.ext (derivation_ext h (by simp) (by simp)) (derivation_ext h (by simp) (by simp))

/-- Scalar form of `expand`. -/
theorem eval_eq (c : Coords k u v) (h : IsTranscendenceBasis k ![u,v])
    (D : Derivation k F F) (z : F) : D z = D u * c.M z + D v * c.B z :=
  Derivation.congr_fun (c.expand h D) z

/-- Chain rule with extension-valued velocities. One may take `D := d.compAlgebraMap F`
for any `d` on a larger common field. The overfield need not be algebraic. -/
theorem eval_over (c : Coords k u v) (h : IsTranscendenceBasis k ![u,v])
    {L : Type*} [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    (D : Derivation k F L) (z : F) :
    D z = D u * algebraMap F L (c.M z) + D v * algebraMap F L (c.B z) := by
  let U := (Algebra.linearMap F L).compDer c.M
  let V := (Algebra.linearMap F L).compDer c.B
  have H : D = D u • U + D v • V := by
    apply derivation_ext h
    · change D u = D u * algebraMap F L (c.M u) + D v * algebraMap F L (c.B u)
      simp
    · change D v = D u * algebraMap F L (c.M v) + D v * algebraMap F L (c.B v)
      simp
  exact Derivation.congr_fun H z

/-- A differential relation tested on two coordinate directions also holds on arbitrary
derivations, allowing the extracted coefficients and velocities to live in an overfield. -/
theorem form_vanishes (c : Coords k u v) (h : IsTranscendenceBasis k ![u,v])
    {L : Type*} [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    {ι : Type*} (s : Finset ι) (x : ι → F) (w : ι → L)
    (hU : ∑ i ∈ s, w i * algebraMap F L (c.M (x i)) = 0)
    (hV : ∑ i ∈ s, w i * algebraMap F L (c.B (x i)) = 0) (D : Derivation k F L) :
    ∑ i ∈ s, w i * D (x i) = 0 := by
  calc
    _ = ∑ i ∈ s, (D u * (w i * algebraMap F L (c.M (x i))) +
        D v * (w i * algebraMap F L (c.B (x i)))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [c.eval_over h D (x i)]; ring
    _ = 0 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hU, hV]; simp

/-- Jacobian chain rule; all quantities are in the common field. -/
theorem jacobian_chain (c : Coords k u v) (h : IsTranscendenceBasis k ![u,v])
    (D E : Derivation k F F) (x y : F) :
    jacobian D E x y = jacobian D E u v * jacobian c.M c.B x y := by
  unfold jacobian
  conv_lhs => rw [c.eval_eq h D x, c.eval_eq h E y, c.eval_eq h D y, c.eval_eq h E x]
  ring

/-- Test whether one can change from generic point coordinates to slope/intercept. -/
theorem jacobian_ne_zero_iff (c : Coords k u v) (h : IsTranscendenceBasis k ![u,v]) :
    jacobian c.M c.B m b ≠ 0 ↔ IsTranscendenceBasis k ![m,b] := by
  constructor
  · intro hJ
    exact pair_basis_of_independent h (inverseJacobian c.M c.B m b hJ).independent
  · intro hmb hJ
    let d := coordinates hmb.1
    have H := c.jacobian_chain h d.M d.B m b
    rw [hJ, mul_zero] at H
    simp [jacobian] at H

end Coords
end Change


section Chord

namespace Coords

variable {u v s t : F} (c : Coords k u v)

/-- In generic point coordinates `(u,v)`, moving one endpoint leaves the other endpoint
fixed. Thus it moves `(m,b)` in the pencil of lines through that other endpoint. -/
theorem chord_pencils (hs : IsAlgebraic k⟮u⟯ s) (ht : IsAlgebraic k⟮v⟯ t)
    (hl : s = m * u + b) (hr : t = m * v + b) :
    c.M b = -(v * c.M m) ∧ c.B b = -(u * c.B m) := by
  have hU := vanishes_unary c.M c.M_b ht
  have hV := vanishes_unary c.B c.B_m hs
  simp [hr, Derivation.leibniz] at hU
  simp [hl, Derivation.leibniz] at hV
  constructor
  · linear_combination hU
  · linear_combination hV

/-- The chord Jacobian factors into endpoint separation and the two slope velocities. -/
theorem chord_jacobian (hs : IsAlgebraic k⟮u⟯ s) (ht : IsAlgebraic k⟮v⟯ t)
    (hl : s = m * u + b) (hr : t = m * v + b) :
    jacobian c.M c.B m b = (v-u) * c.M m * c.B m := by
  obtain ⟨hU, hV⟩ := c.chord_pencils hs ht hl hr
  rw [jacobian, hU, hV]
  ring

include c

/-- The line through two independent unary generic points has either algebraic slope
*and* intercept, or a two-dimensional `(m,b)` function field. There is no rank-one case.
This includes two slots on the same support; no assumption about distinct supports is used. -/
theorem chord_dichotomy (h : IsTranscendenceBasis k ![u,v])
    (hs : IsAlgebraic k⟮u⟯ s) (ht : IsAlgebraic k⟮v⟯ t)
    (hl : s = m * u + b) (hr : t = m * v + b) :
    (IsAlgebraic k m ∧ IsAlgebraic k b) ∨ IsTranscendenceBasis k ![m,b] := by
  by_cases hJ : jacobian c.M c.B m b = 0
  · left
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr (h.1.injective.ne (by decide : (1 : Fin 2) ≠ 0))
    rw [c.chord_jacobian hs ht hl hr, mul_eq_zero, mul_eq_zero] at hJ
    obtain ⟨hU, hV⟩ := c.chord_pencils hs ht hl hr
    have hm : c.M m = 0 ∧ c.B m = 0 := by
      rcases hJ with (hv | hUm) | hVm
      · exact (hvu hv).elim
      · refine ⟨hUm, ?_⟩
        have hUb : c.M b = 0 := by simp [hU, hUm]
        simpa [Derivation.leibniz, c.comm h, hUm, hUb] using congrArg c.M hV
      · refine ⟨?_, hVm⟩
        have hVb : c.B b = 0 := by simp [hV, hVm]
        simpa [Derivation.leibniz, ← c.comm h, hVm, hVb] using congrArg c.B hU
    exact ⟨(c.isAlgebraic_iff h m).2 hm, (c.isAlgebraic_iff h b).2
      ⟨by simp [hU, hm.1], by simp [hV, hm.2]⟩⟩
  · exact Or.inr ((c.jacobian_ne_zero_iff h).1 hJ)

/-- Over closed constants, the only obstruction to using slope and intercept as
coordinates is that both generic points lie on the same fixed line over `k`. -/
theorem chord_basis_of_not_fixed [IsAlgClosed k] (h : IsTranscendenceBasis k ![u,v])
    (hs : IsAlgebraic k⟮u⟯ s) (ht : IsAlgebraic k⟮v⟯ t)
    (hl : s = m * u + b) (hr : t = m * v + b)
    (hn : ¬ ∃ a d : k, s = algebraMap k F a * u + algebraMap k F d ∧
      t = algebraMap k F a * v + algebraMap k F d) : IsTranscendenceBasis k ![m,b] := by
  refine (c.chord_dichotomy h hs ht hl hr).resolve_left ?_
  rintro ⟨hm, hb⟩
  obtain ⟨a, rfl⟩ := (c.mem_range_iff h m).2 ((c.isAlgebraic_iff h m).1 hm)
  obtain ⟨d, rfl⟩ := (c.mem_range_iff h b).2 ((c.isAlgebraic_iff h b).1 hb)
  exact hn ⟨a, d, hl, hr⟩

end Coords
end Chord

end
end AbelCoords104
