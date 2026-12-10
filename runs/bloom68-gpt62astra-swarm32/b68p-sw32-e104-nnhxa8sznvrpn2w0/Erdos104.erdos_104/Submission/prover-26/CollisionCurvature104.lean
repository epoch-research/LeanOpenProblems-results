import Mathlib

/-! # Curvature at a doubly generic additive collision

Over the class parameter field `E`, `x'` is algebraically reparametrized by `x` and
`y'` by `y`. Over the stage field `k`, three scalar projections are independent. These
facts force the ordinary curvature `∂x∂y(z)/(∂x(z)*∂y(z))` to be algebraic over `k(z)`.
The argument uses characteristic-zero derivations only; neither ambient field must be
finitely generated. -/

noncomputable section
namespace Erdos104.CollisionCurvature
open IntermediateField KaehlerDifferential

-- Extension on independent families (IndepDeriv, prover-29), with local names.
private theorem extendEtale {R S T M : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T] [AddCommGroup M]
    [Module R M] [Module S M] [Module T M] [IsScalarTower R S M] [IsScalarTower S T M]
    [IsScalarTower R T M] (d : Derivation R S M) :
    ∃ D : Derivation R T M, ∀ s : S, D (algebraMap S T s) = d s := by
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let f := d.liftKaehlerDifferential.liftBaseChange T
  refine ⟨(f.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D R T), fun s ↦ ?_⟩
  change f ((tensorKaehlerEquivOfFormallyEtale R S T).symm
    (KaehlerDifferential.D R T (algebraMap S T s))) = d s
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [f]

variable {k L ι₀ : Type*} [Field k] [Field L] [Algebra k L] {x : ι₀ → L}

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem onBasis (hx : IsTranscendenceBasis k x) [CharZero L] (g : ι₀ → L) :
    ∃ D : Derivation k L L, ∀ j, D (x j) = g j := by
  let P := MvPolynomial ι₀ k
  let A := Algebra.adjoin k (Set.range x)
  let F := IntermediateField.adjoin k (Set.range x)
  let : Algebra P L := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  let : Algebra P F := ((algebraMap A F).comp hx.1.aevalEquiv.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower k P L := IsScalarTower.of_algebraMap_eq fun c ↦
    ((MvPolynomial.aeval (R := k) x).commutes c).symm
  have : IsScalarTower P F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing P F := IsFractionRing.of_ringEquiv_left hx.1.aevalEquiv.toRingEquiv
    (fun _ ↦ rfl)
  have : Algebra.FormallyEtale P F := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.IsAlgebraic F L := hx.isAlgebraic_field
  have : Algebra.FormallyEtale F L := .of_isSeparable F L
  have : Algebra.FormallyEtale P L := .comp P F L
  let d : Derivation k P L := MvPolynomial.mkDerivation k g
  obtain ⟨D, hD⟩ := extendEtale (T := L) d
  refine ⟨D, fun j ↦ ?_⟩
  have h := hD (MvPolynomial.X j)
  change D (MvPolynomial.aeval x (MvPolynomial.X j : P)) = d (MvPolynomial.X j) at h
  rw [MvPolynomial.aeval_X] at h
  exact h.trans (MvPolynomial.mkDerivation_X (R := k) g j)

private theorem onIndep (hx : AlgebraicIndependent k x) [CharZero L] (g : ι₀ → L) :
    ∃ D : Derivation k L L, ∀ j, D (x j) = g j := by
  classical
  obtain ⟨b, hsub, hb⟩ := exists_isTranscendenceBasis_superset hx.to_subtype_range
  obtain ⟨D, hD⟩ := onBasis hb (fun z : b ↦ Function.extend x g 0 z.val)
  exact ⟨D, fun j ↦ (hD ⟨x j, hsub ⟨j, rfl⟩⟩).trans (hx.injective.extend_apply g 0 j)⟩

/-- Constants of a derivation, as an intermediate field. -/
private def constField (d : Derivation k L L) : IntermediateField k L where
  carrier := {a | d a = 0}
  zero_mem' := map_zero _
  one_mem' := d.map_one_eq_zero
  add_mem' hx hy := by rw [Set.mem_ofPred_eq] at *; simp [hx,hy]
  mul_mem' hx hy := by rw [Set.mem_ofPred_eq] at *; simp [d.leibniz, hx,hy]
  inv_mem' a hx := by rw [Set.mem_ofPred_eq] at *; simp [d.leibniz_inv, hx]
  algebraMap_mem' := d.map_algebraMap

@[simp] private theorem mem_constField (d : Derivation k L L) (y : L) : y ∈ constField d ↔ d y = 0 := Iff.rfl

private theorem vanish_alg {F : IntermediateField k L} [CharZero L]
    {d : Derivation k L L} (hd : ∀ z ∈ F, d z = 0) {y:L} (hy : IsAlgebraic F y) : d y = 0 := by
  let p := minpoly F y
  have hsep : p.Separable := (minpoly.irreducible hy.isIntegral).separable
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval F y)
  have hz := d.apply_aeval_eq (A := F) y p
  have hcomp : d.compAlgebraMap F = 0 := Derivation.ext fun z => hd z z.2
  rw [hcomp] at hz
  have hmc : (0 : Derivation k F L).mapCoeffs p = 0 := by
    ext n; simp
  rw [hmc, map_zero, map_zero, zero_add, smul_eq_mul] at hz
  rw [show Polynomial.aeval y p=0 from minpoly.aeval F y, map_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left hne


/-- `u` is stationary under every `k`-derivation stationary on all the entries of `s`. -/
def Depends (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L] (s : Set L) (u : L) : Prop :=
  ∀ d : Derivation k L L, (∀ t ∈ s, d t = 0) → d u = 0

private theorem detects {u : L} [CharZero L] (h : Transcendental k u) :
    ∃ d : Derivation k L L, d u = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit ↦ u) := algebraicIndependent_unique_type_iff.mpr h
  obtain ⟨d,hd⟩ := onIndep hi (fun _ ↦ 1)
  exact ⟨d,hd ()⟩

/-- In characteristic zero the derivation closure is the algebraic closure of the field adjoin. -/
theorem depends_iff {s : Set L} {u : L} [CharZero L] :
    Depends k s u ↔ IsAlgebraic (adjoin k s) u := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨d,hd⟩ := detects (k := adjoin k s) hn
    have hz := h (d.restrictScalars k) (fun t ht =>
      d.map_algebraMap (⟨t,subset_adjoin _ _ ht⟩ : adjoin k s))
    change d u = 0 at hz
    exact zero_ne_one (hz.symm.trans hd)
  · intro h d hs
    have hle : adjoin k s ≤ constField d := adjoin_le_iff.mpr hs
    exact vanish_alg (d := d) (fun _ ht => hle ht) h

namespace Depends
variable {s : Set L} {u v : L}

/-- The derivative preserves a derivation-closed field as soon as it does so on generators.
This uses only that the bracket of two derivations is again a derivation. -/
theorem apply (hu : Depends k s u) (X : Derivation k L L) (hX : ∀ t ∈ s, Depends k s (X t)) :
    Depends k s (X u) := by
  intro T hT
  have hb := hu ⁅T,X⁆ (fun t ht => by rw [Derivation.commutator_apply, hX t ht T hT, hT t ht, map_zero, sub_zero])
  simpa [Derivation.commutator_apply,hu T hT] using hb

private theorem zero : Depends k s (0 : L) := fun d _ => map_zero d
private theorem one : Depends k s (1 : L) := fun d _ => d.map_one_eq_zero

theorem mul (hu : Depends k s u) (hv : Depends k s v) : Depends k s (u*v) := by
  intro T hT
  simp [Derivation.leibniz,hu T hT,hv T hT]

theorem div (hu : Depends k s u) (hv : Depends k s v) : Depends k s (u/v) := by
  intro T hT
  simp [div_eq_mul_inv,Derivation.leibniz, Derivation.leibniz_inv, hu T hT,hv T hT]

theorem congrDeriv (hu : Depends k s u) (d e : Derivation k L L) (h : ∀ t ∈ s, d t = e t) :
    d u = e u := sub_eq_zero.mp (hu (d-e) fun t ht => sub_eq_zero.mpr (h t ht))

end Depends

/-- A pair of ambient partial derivations, only required to be normalized on these
coordinates. No extraneous ambient variables have to be killed. -/
structure Frame (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L] (x y : L) where
  X : Derivation k L L
  Y : Derivation k L L
  xx : X x = 1
  xy : X y = 0
  yx : Y x = 0
  yy : Y y = 1

namespace Frame
variable {x y z : L} (d : Frame k x y)

private theorem depX (t : L) (ht : t ∈ ({x,y} : Set L)) : Depends k ({x,y}:Set L) (d.X t) := by
  rcases ht with rfl | h
  · rw [d.xx]; exact Depends.one
  · rw [Set.mem_singleton_iff.mp h, d.xy]; exact Depends.zero

private theorem depY (t : L) (ht : t ∈ ({x,y} : Set L)) : Depends k ({x,y}:Set L) (d.Y t) := by
  rcases ht with rfl | h
  · rw [d.yx]; exact Depends.zero
  · rw [Set.mem_singleton_iff.mp h, d.yy]; exact Depends.one

/-- Intrinsic curvature, provided both actual coordinate speeds are nonzero. We use
ordinary field division so even at degenerate speeds the definition and covariance hold. -/
def J (z : L) := d.X (d.Y z) / (d.X z * d.Y z)

theorem depJ (h : Depends k {x,y} z) : Depends k {x,y} (d.J z) :=
  ((h.apply _ d.depY).apply _ d.depX).div ((h.apply _ d.depX).mul (h.apply _ d.depY))

theorem velocity (T : Derivation k L L) (h : Depends k {x,y} z) :
    T z = T x * d.X z + T y * d.Y z := by
  apply h.congrDeriv T (T x • d.X + T y • d.Y)
  intro t ht
  rcases ht with rfl | h
  · simp [d.xx,d.yx]
  · rw [Set.mem_singleton_iff.mp h]; simp [d.xy,d.yy]

/-- Independent of the choice of ambient partials. -/
theorem J_eq (e : Frame k x y) (h : Depends k {x,y} z) : d.J z = e.J z := by
  have he {u : L} (hu : Depends k {x,y} u) : e.X u = d.X u ∧ e.Y u = d.Y u := by
    exact ⟨by simpa [e.xx,e.xy] using d.velocity e.X hu,
      by simpa [e.yx,e.yy] using d.velocity e.Y hu⟩
  simp [J, (he h).1,(he h).2,(he (h.apply _ d.depY)).1]

end Frame

theorem frame_nonempty {x y : L} [CharZero L] (h : AlgebraicIndependent k ![x,y]) :
    Nonempty (Frame k x y) := by
  obtain ⟨X,hX⟩ := onIndep h ![1,0]
  obtain ⟨Y,hY⟩ := onIndep h ![0,1]
  exact ⟨X,Y,hX 0,hX 1,hY 0,hY 1⟩

/-- A nonconstant algebraic unary change of variable has nonzero velocity under a
unit-speed derivation in the source variable. -/
private theorem speed_ne {x u : L} [CharZero L] (X : Derivation k L L) (hX : X x = 1)
    (ht : Transcendental k u) (ha : Depends k {x} u) : X u ≠ 0 := by
  intro hx
  obtain ⟨T,hT⟩ := detects ht
  have hz := ha.congrDeriv T (T x • X) (by intro t h; rw [Set.mem_singleton_iff.mp h]; simp [hX])
  simp [hx,hT] at hz

section Double
variable {E : Type*} [Field E] [Algebra k E] [Algebra E L] [IsScalarTower k E L]
variable {x x' y y' z : L}

private def Frame.overSmall (D : Frame E x y) : Frame k x y :=
  ⟨D.X.restrictScalars k,D.Y.restrictScalars k,D.xx,D.xy,D.yx,D.yy⟩

/-- The field `E` carries the parameters of the two unary coordinate changes.
The bivariate reparametrization changes both numerator and denominator of `J` by
the same factor. -/
private theorem same_J [CharZero L] (D : Frame E x y) (px : Depends E {x} x')
    (py : Depends E {y} y') (tx : Transcendental E x') (ty : Transcendental E y') :
    ∃ d' : Frame k x' y', ∀ z, (D.overSmall (k := k)).J z = d'.J z := by
  let A := D.X x'
  let B := D.Y y'
  have hA : A ≠ 0 := speed_ne D.X D.xx tx px
  have hB : B ≠ 0 := speed_ne D.Y D.yy ty py
  have h₁ := px D.Y (by simpa using D.yx)
  have h₂ := py D.X (by simpa using D.xy)
  have h₃ : D.X B = 0 := py.apply D.Y (by simpa [D.yy] using (Depends.one : Depends E {y} 1))
    D.X (by simpa using D.xy)
  let D' : Frame E x' y' :=
    ⟨A⁻¹ • D.X, B⁻¹ • D.Y, by simpa [A] using (inv_mul_cancel₀ hA),
      by simp [h₂],by simp [h₁],by simpa [B] using (inv_mul_cancel₀ hB)⟩
  refine ⟨D'.overSmall (k := k),fun z => ?_⟩
  change D.X (D.Y z) / (D.X z * D.Y z) =
    A⁻¹ * D.X (B⁻¹ * D.Y z) / (A⁻¹ * D.X z * (B⁻¹ * D.Y z))
  rw [D.X.leibniz,D.X.leibniz_inv,h₃]
  simp only [smul_eq_mul, mul_zero,add_zero]
  by_cases hX : D.X z=0
  · simp [hX]
  by_cases hY : D.Y z=0
  · simp [hY]
  field_simp

/-- Generic-coordinate collision ⇒ curvature algebraic over the common value. -/
theorem algebraic_curvature [CharZero L] (d : Frame k x y)
    (hi : AlgebraicIndependent E ![x,y])
    (tx : Transcendental E x') (ax : IsAlgebraic E⟮x⟯ x')
    (ty : Transcendental E y') (ay : IsAlgebraic E⟮y⟯ y')
    (h₃ : AlgebraicIndependent k ![x,y,y'])
    (hz : IsAlgebraic (adjoin k {x,y}) z) (hz' : IsAlgebraic (adjoin k {x',y'}) z) :
    IsAlgebraic k⟮z⟯ (d.J z) := by
  obtain ⟨D⟩ := frame_nonempty hi
  obtain ⟨e,he⟩ := same_J (k := k) D (depends_iff.mpr ax) (depends_iff.mpr ay) tx ty
  have h := depends_iff.mpr hz
  have h' := depends_iff.mpr hz'
  have hJ : d.J z = e.J z := (d.J_eq _ h).trans (he z)
  obtain ⟨T,hT⟩ := onIndep h₃ ![0,0,1]
  have hT₁ : T x=0 := hT 0
  have hT₂ : T y=0 := hT 1
  have hT₃ : T y'=1 := hT 2
  have hTk : ∀ t ∈ ({x,y}:Set L), T t=0 := by simp [hT₁,hT₂]
  have hTz := h T hTk
  have hTJ := d.depJ h T hTk
  rw [hJ] at hTJ
  have hj' := e.depJ h'
  have hval := e.velocity T h'
  have hjval := e.velocity T hj'
  rw [hTz,hT₃,one_mul] at hval
  rw [hTJ,hT₃,one_mul] at hjval
  apply depends_iff.mp
  intro P hP
  have hPz : P z = 0 := hP z (Set.mem_singleton z)
  rw [hJ,e.velocity P hj']
  have hzP := e.velocity P h'
  rw [hPz] at hzP
  by_cases hzero : e.X z=0
  · have hYz : e.Y z=0 := by simpa [hzero] using hval.symm
    rw [show e.J z = 0 by simp [Frame.J,hzero,hYz], e.X.map_zero,e.Y.map_zero]; ring
  · have hn : P x' - T x' * P y' = 0 := by
      apply (mul_eq_zero.mp (show (P x' - T x' * P y') * e.X z = 0 by
        linear_combination -hzP + (P y') * hval)).resolve_right hzero
    linear_combination e.X (e.J z) * hn - P y' * hjval

/-- Jacobi criterion in the form required for separating the three unary coefficients. -/
theorem Frame.curvature_identity (d : Frame k x y) [CharZero L]
    (h : IsAlgebraic k⟮z⟯ (d.J z)) : d.Y z * d.X (d.J z) = d.X z * d.Y (d.J z) := by
  let f : Derivation k L L := d.Y z • d.X - d.X z • d.Y
  have he := depends_iff.mpr h f (by intro a ha; rw [Set.mem_singleton_iff.mp ha]; simp [f,mul_comm])
  exact sub_eq_zero.mp he

end Double
end Erdos104.CollisionCurvature
