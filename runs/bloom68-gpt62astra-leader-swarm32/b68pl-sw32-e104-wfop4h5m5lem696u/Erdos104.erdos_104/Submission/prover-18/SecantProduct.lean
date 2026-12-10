import Submission.OrdinaryModel
import Submission.ArcLift

/-! # The secant of two independently covered points of a plane quartic

At the generic tangent, pivot the line about one of its residual points.
Each finite record cover on the two independent curve points embeds in the
formal pencil, but the remaining quartic roots coalesce and cannot lift.
-/

noncomputable section
namespace Erdos104.SecantProduct
open Polynomial
open QuarticTangent GenericSecant

section Pivot
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

local notation "res" => (PowerSeries.constantCoeff (R := K))
local notation "cst" => (PowerSeries.C (R := K))

/-- Hensel section when the leading coefficient is merely a unit. -/
lemma hensel_unit (Q : Polynomial (PowerSeries K)) (hQ : IsUnit Q.leadingCoeff) (u : K)
    (hu : (Q.map res).eval u = 0) (hd : (Q.map res).derivative.eval u ≠ 0) :
    ∃ z : PowerSeries K, Q.eval z = 0 ∧ res z = u := by
  let v : (PowerSeries K)ˣ := hQ.unit
  let v' : PowerSeries K := ↑v⁻¹
  have hv : (↑v : PowerSeries K) = Q.leadingCoeff := hQ.unit_spec
  have hz : v' ≠ 0 := v⁻¹.ne_zero
  have hv' : res v' ≠ 0 := (v⁻¹.isUnit.map res).ne_zero
  let P := Q * C v'
  have hmon : P.Monic := by
    change (Q*C v').leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, ← hv]
    exact v.val_inv
  have h1 : (P.map res).IsRoot u := by simp [P, IsRoot.def, hu]
  have h2 : (P.map res).derivative.eval u ≠ 0 := by
    dsimp only [P]; rw [Polynomial.map_mul, map_C, derivative_mul, derivative_C, mul_zero, add_zero, eval_mul, eval_C]
    exact mul_ne_zero hd hv'
  obtain ⟨z, h, h0⟩ := ArcLift.hensel_section hmon h1 h2
  exact ⟨z, by simpa [P, IsRoot.def, hz] using h, h0⟩

lemma pivot_linear (p : K[X][X]) (m b y : K) :
    ArcLift.pivot m b y p = p.eval₂ (mapRingHom cst)
      (C (cst m+PowerSeries.X)*X + C (cst b-cst y*PowerSeries.X)) := by
  unfold ArcLift.pivot
  congr 1
  simp only [map_add, map_sub, map_mul]
  ring

lemma eval_pivot_ground (p : k[X][X]) (m b y : K) (z : PowerSeries K) :
    (ArcLift.pivot m b y (baseExtend K p)).eval z =
      p.eval₂ (aeval z).toRingHom (cst m*z + cst b + (z-cst y)*PowerSeries.X) := by
  rw [ArcLift.pivot_eval, baseExtend, eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simp [aeval_def, IsScalarTower.algebraMap_apply k K (PowerSeries K)]
  · simp

open LaurentSeries in
/-- For the specialized tangent of `g`, the pivoted pencil has one stationary
section at the first simple point and a moving section at the other, and no
other section even in the full Laurent series field. -/
structure Branches {p : k[X][X]} {x : K} (g : OrdinaryData p x) where
  z : PowerSeries K
  residue : res z = g.z
  fixed_root : (ArcLift.pivot g.m g.b g.y (baseExtend K p)).eval (cst g.y) = 0
  moving_root : (ArcLift.pivot g.m g.b g.y (baseExtend K p)).eval z = 0
  only (u : K⸨X⸩) (hu : aeval u (ArcLift.pivot g.m g.b g.y (baseExtend K p)) = 0) :
    u = algebraMap (PowerSeries K) K⸨X⸩ (cst g.y) ∨ u = algebraMap (PowerSeries K) K⸨X⸩ z

open LaurentSeries in
lemma pivot_branches {p : k[X][X]} {x : K} (g : OrdinaryData p x) (hB : Bounded p 4) :
    Nonempty (Branches g) := by
  classical
  let Q := ArcLift.pivot g.m g.b g.y (baseExtend K p)
  have hsp : Q.map res = C g.a * (X-C x)^2 * (X-C g.y) * (X-C g.z) :=
    (ArcLift.pivot_special ..).trans g.factor
  have hdeg : Q.natDegree ≤ 4 := by
    dsimp [Q]; rw [pivot_linear]
    exact (line_degree _ (bounded_over p hB) cst _ _).1
  have h4 : (Q.map res).natDegree = 4 := by
    rw [hsp, natDegree_mul _ (X_sub_C_ne_zero _), natDegree_mul _ (X_sub_C_ne_zero _),
      natDegree_C_mul g.a_ne, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
    all_goals first | decide | simp [g.a_ne, X_sub_C_ne_zero]
  have hn0 : Q.map res ≠ 0 := fun h ↦ by simp [h] at h4
  have hcle : res (Q.coeff 4) ≠ 0 := by
    have e := leadingCoeff_ne_zero.mpr hn0
    rwa [leadingCoeff, h4, Polynomial.coeff_map] at e
  have hQ : IsUnit Q.leadingCoeff := by
    rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hdeg (fun he ↦ hcle (by simp [he])),
      PowerSeries.isUnit_iff_constantCoeff]
    exact hcle.isUnit
  have dx : (Q.map res).derivative.eval x = 0 := by simp [hsp, derivative_mul, derivative_pow]
  have dy : (Q.map res).derivative.eval g.y ≠ 0 := by
    simp [hsp, derivative_mul, derivative_pow, sub_eq_zero, g.a_ne, g.xy.symm, g.yz]
  have dz : (Q.map res).derivative.eval g.z ≠ 0 := by
    simp [hsp, derivative_mul, derivative_pow, sub_eq_zero, g.a_ne, g.xz.symm, g.yz.symm]
  have dt : PowerSeries.coeff 1 (Q.eval (cst x)) ≠ 0 := by
    dsimp only [Q]; rw [ArcLift.pivot_first]; exact mul_ne_zero (sub_ne_zero.mpr g.xy) g.regular
  have fy : Q.eval (cst g.y) = 0 := ArcLift.pivot_section (by
    change (lineSection (baseExtend K p) g.m g.b).eval g.y = 0
    simp [g.factor])
  obtain ⟨z,fz,z0⟩ := hensel_unit Q hQ g.z (by simp [hsp]) dz
  refine ⟨⟨z,z0,fy,fz,?_⟩⟩
  intro u hu
  obtain ⟨t,rfl,ht⟩ := integral_root hQ hu
  have e : (Q.map res).eval (res t) = 0 := by simp [ht]
  have nex : res t ≠ x := fun hx ↦ no_tangent_lift dx dt t hx ht
  have hcase : res t = g.y ∨ res t = g.z := by simpa [hsp, g.a_ne, sub_eq_zero, nex] using e
  rcases hcase with he|he
  · left
    exact congrArg _ (simple_lift_unique ht fy (by simpa using he) (by simpa using dy))
  · right
    exact congrArg _ (simple_lift_unique ht fz (he.trans z0.symm) (z0 ▸ dz))

end Pivot
section Images
open scoped TensorProduct
open LaurentSeries
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
variable {F A : Type*} [Field F] [Field A] [Algebra (RatFunc k) F] [Algebra F A]
    [Algebra k A] [Algebra (RatFunc k) A] [IsScalarTower k (RatFunc k) A]
    [IsScalarTower (RatFunc k) F A] [FiniteDimensional F A] [Algebra.IsSeparable F A]

/-- The two fields of unary records may have arbitrarily different degrees.
At the stationary point, specialize the *whole* first cover to the prescribed
section by an embedding over the constant field. -/
lemma stationary (B : PowerBasis (RatFunc k) F) {p : k[X][X]} {v : RatFunc k} (hv : v ≠ 0)
    (hEq : p.map (algebraMap k[X] (RatFunc k)) = C v * minpoly (RatFunc k) B.gen)
    {x : K} (g : OrdinaryData p x) (s : Branches g) :
    ∃ σ : A →ₐ[k] K, σ (algebraMap (RatFunc k) A RatFunc.X) = g.y ∧
      σ (algebraMap F A B.gen) = g.m*g.y+g.b := by
  let Z := PowerSeries.C g.y
  let W := PowerSeries.C (g.m*g.y+g.b)
  have hzc : PowerSeries.constantCoeff Z = g.y := by simp [Z]
  have hp : p.eval₂ (aeval Z).toRingHom W = 0 := by
    have he := s.fixed_root
    rw [eval_pivot_ground] at he
    simpa [Z, W] using he
  obtain ⟨φ,hx,hy,hk⟩ := ArcLift.plane_cover_arc (E:=A) B p v hv hEq Z W
    (hzc ▸ g.y_trans) hp
  let f := PowerSeries.constantCoeff.comp φ
  have hc (a : k) : f (algebraMap k A a) = algebraMap k K a := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) A,
      IsScalarTower.algebraMap_apply (RatFunc k) F A]
    change PowerSeries.constantCoeff (φ (algebraMap _ _ (algebraMap _ _ (RatFunc.C a)))) = _
    rw [hk]; simp
  refine ⟨⟨f,hc⟩, ?_, ?_⟩
  · change PowerSeries.constantCoeff (φ (algebraMap (RatFunc k) A RatFunc.X)) = _
    rw [IsScalarTower.algebraMap_apply (RatFunc k) F A, hx, hzc]
  · change PowerSeries.constantCoeff (φ _) = _
    simp [hy,W]

variable {T E : Type*} [Field T] [Field E] [Algebra (RatFunc k) T] [Algebra T E]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    [IsScalarTower (RatFunc k) T E] [FiniteDimensional T E] [Algebra.IsSeparable T E]
    [IsDomain (A ⊗[k] E)]
variable (L : Type*) [Field L] [Algebra k L] [Algebra (A ⊗[k] E) L]
    [IsScalarTower k (A ⊗[k] E) L] [IsFractionRing (A ⊗[k] E) L]

local notation "ι" => (algebraMap (A ⊗[k] E) L)
local notation "ιt" => (algebraMap (PowerSeries K) K⸨X⸩)
local notation "cst" => (PowerSeries.C (R := K))

/-- An embedding of the entire product fraction field, prescribing all four
geometric coordinates, not just the roots of an unspecified scalar equation. -/
theorem branch_images (B : PowerBasis (RatFunc k) F) (U : PowerBasis (RatFunc k) T)
    {p : k[X][X]} (hp : p ≠ 0) {v t : RatFunc k} (hv : v ≠ 0) (ht : t ≠ 0)
    (hB : p.map (algebraMap k[X] (RatFunc k)) = C v * minpoly (RatFunc k) B.gen)
    (hU : p.map (algebraMap k[X] (RatFunc k)) = C t * minpoly (RatFunc k) U.gen)
    {x : K} (g : OrdinaryData p x) (s : Branches g) :
    ∃ η : L →ₐ[k] K⸨X⸩,
      η (ι ((algebraMap (RatFunc k) A RatFunc.X) ⊗ₜ[k] (1:E))) = ιt (cst g.y) ∧
      η (ι ((algebraMap F A B.gen) ⊗ₜ[k] (1:E))) = ιt (cst (g.m*g.y+g.b)) ∧
      η (ι ((1:A) ⊗ₜ[k] (algebraMap (RatFunc k) E RatFunc.X))) = ιt s.z ∧
      η (ι ((1:A) ⊗ₜ[k] (algebraMap T E U.gen))) =
        ιt (cst g.m*s.z+cst g.b+(s.z-cst g.y)*PowerSeries.X) := by
  obtain ⟨σ, hσx, hσy⟩ := stationary (A:=A) B hv hB g s
  let W := cst g.m*s.z+cst g.b+(s.z-cst g.y)*PowerSeries.X
  have hcurve : p.eval₂ (aeval s.z).toRingHom W=0 :=
    (eval_pivot_ground _ _ _ _ _).symm.trans s.moving_root
  obtain ⟨φ,hφx,hφy,hin⟩ := ArcLift.cover_product (E:=E) σ U p hp t ht hU s.z W
    (s.residue ▸ g.z_trans) hcurve g.m g.b g.y (s.residue ▸ g.yz.symm) rfl
  let Cσ := (IsScalarTower.toAlgHom k K (PowerSeries K)).comp σ
  let ψ := Algebra.TensorProduct.lift Cσ φ (fun _ _ ↦ Commute.all ..)
  have hθ (a : k) : ιt (algebraMap k (PowerSeries K) a) = algebraMap k K⸨X⸩ a := rfl
  let θ : (PowerSeries K) →ₐ[k] K⸨X⸩ := ⟨ιt, hθ⟩
  let ρ := θ.comp ψ
  have hιt := IsFractionRing.injective (PowerSeries K) K⸨X⸩
  have hρ : Function.Injective ρ := hιt.comp hin
  let η : L →ₐ[k] K⸨X⸩ := IsFractionRing.liftAlgHom hρ
  have ηleft (a : A) : η (ι (a ⊗ₜ[k] (1:E))) = ιt (cst (σ a)) := by
    change (IsFractionRing.lift hρ) _ = _
    rw [IsFractionRing.lift_algebraMap]
    change ιt (ψ _) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have ηright (e : E) : η (ι ((1:A) ⊗ₜ[k] e)) = ιt (φ e) := by
    change (IsFractionRing.lift hρ) _ = _
    rw [IsFractionRing.lift_algebraMap]
    change ιt (ψ _) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact ⟨η, by rw [ηleft, hσx], by rw [ηleft,hσy], by rw [ηright,hφx], by rw [ηright,hφy]⟩

end Images

section Geometry
open LaurentSeries

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

/-- An affine point on the equation `p(Z,W)` after a field extension. -/
def On (p : k[X][X]) (u v : L) := p.eval₂ (aeval u).toRingHom v = 0

/-- Affine collinearity, including repeated points. -/
def Col {R : Type*} [CommRing R] (ax ay bx by' x y : R) :=
  (y-ay)*(bx-ax) = (by'-ay)*(x-ax)

lemma on_map {M : Type*} [Field M] [Algebra k M] (f : L →ₐ[k] M) (p : k[X][X])
    {u v : L} (h : On p u v) : On p (f u) (f v) := by
  have e := congrArg f h
  change f.toRingHom (p.eval₂ _ _) = f.toRingHom 0 at e
  rw [hom_eval₂, map_zero] at e
  change p.eval₂ _ _ = 0
  have eq : f.toRingHom.comp (aeval u : k[X] →ₐ[k] L).toRingHom =
      (aeval (f u) : k[X] →ₐ[k] M).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp
  rw [←eq]
  exact e

local notation "ιt" => (algebraMap (PowerSeries K) K⸨X⸩)
local notation "cst" => (PowerSeries.C (R := K))

/-- The pivot equation after fraction-field base change. -/
lemma pivot_at_laurent (p : k[X][X]) (u : K⸨X⸩) (m b y : K) :
    aeval u (ArcLift.pivot m b y (baseExtend K p)) = p.eval₂ (aeval u).toRingHom
      (ιt (cst m)*u + ιt (cst b)+(u-ιt (cst y))*ιt PowerSeries.X) := by
  unfold ArcLift.pivot baseExtend
  change (aeval u : (PowerSeries K)[X] →ₐ[PowerSeries K] K⸨X⸩).toRingHom _ = _
  rw [hom_eval₂, eval₂_map]
  congr 1
  · apply Polynomial.ringHom_ext
    · intro c
      change aeval u (map cst (map (algebraMap k K) (C c))) = aeval u (C c)
      simp only [map_C, aeval_C]
      change _ = (algebraMap (PowerSeries K) K⸨X⸩) ((algebraMap k (PowerSeries K)) c)
      rw [PowerSeries.algebraMap_apply]
    · simp
  · simp

lemma graph_value {R : Type*} [Field R] {ax bx m b t u v : R} (hd : bx ≠ ax)
    (h : Col ax (m*ax+b) bx (m*bx+b+(bx-ax)*t) u v) : v = m*u+b+(u-ax)*t := by
  apply (mul_right_cancel₀ (sub_ne_zero.mpr hd) : _ * (bx-ax) = _ * (bx-ax) → _)
  unfold Col at h
  linear_combination h

lemma roots_in_field {p : k[X][X]} {x : K} (g : OrdinaryData p x) (s : Branches g) (η : L →ₐ[k] K⸨X⸩)
    {ax ay bx by' u v : L}
    (hax : η ax = ιt (cst g.y)) (hay : η ay = ιt (cst (g.m*g.y+g.b)))
    (hbx : η bx = ιt s.z) (hby : η by' = ιt (cst g.m*s.z+cst g.b+(s.z-cst g.y)*PowerSeries.X))
    (hr : On p u v) (hc : Col ax ay bx by' u v) : (u = ax ∧ v = ay) ∨ (u = bx ∧ v = by') := by
  have inj := IsFractionRing.injective (PowerSeries K) K⸨X⸩
  have hd : ιt s.z ≠ ιt (cst g.y) := fun h ↦ g.yz.symm <| by
    simpa [s.residue] using congrArg PowerSeries.constantCoeff (inj h)
  have hc' := congrArg η (show (v-ay)*(bx-ax)=(by'-ay)*(u-ax) from hc)
  simp only [map_mul, map_sub, hax, hay, hbx, hby, map_add] at hc'
  have ev := graph_value hd hc'
  have hpmap := on_map η p hr
  have he : aeval (η u) (ArcLift.pivot g.m g.b g.y (baseExtend K p)) = 0 := by
    rw [pivot_at_laurent, ← ev]
    exact hpmap
  rcases s.only _ he with h|h
  · exact Or.inl ⟨η.injective (h.trans hax.symm), η.injective (by simp [ev,h,hay])⟩
  · exact Or.inr ⟨η.injective (h.trans hbx.symm), η.injective (by simp [ev,h,hby])⟩

end Geometry

section End
open scoped TensorProduct
variable {k A E F T L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Field A] [Algebra (RatFunc k) F] [Algebra F A] [Algebra k A] [Algebra (RatFunc k) A]
    [IsScalarTower k (RatFunc k) A] [IsScalarTower (RatFunc k) F A] [FiniteDimensional F A] [Algebra.IsSeparable F A]
    [Field T] [Field E] [Algebra (RatFunc k) T] [Algebra T E] [Algebra k E] [Algebra (RatFunc k) E]
    [IsScalarTower k (RatFunc k) E] [IsScalarTower (RatFunc k) T E] [FiniteDimensional T E] [Algebra.IsSeparable T E]
    [IsDomain (A ⊗[k] E)] [Field L] [Algebra k L] [Algebra (A ⊗[k] E) L]
    [IsScalarTower k (A ⊗[k] E) L] [IsFractionRing (A ⊗[k] E) L]

omit [IsAlgClosed k] [CharZero k] in
lemma plane_minpoly {p : k[X][X]} (hp : Irreducible p) (hd : 2 ≤ p.natDegree)
    (B : PowerBasis (RatFunc k) F) (h : aeval B.gen (p.map (algebraMap k[X] (RatFunc k))) = 0) :
    ∃ v : RatFunc k, v ≠ 0 ∧ p.map (algebraMap k[X] (RatFunc k)) = C v * minpoly (RatFunc k) B.gen := by
  let Q := p.map (algebraMap k[X] (RatFunc k))
  have hQ : Irreducible Q := (hp.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.1 hp
  have he := minpoly.eq_of_irreducible hQ h
  have hl := leadingCoeff_ne_zero.mpr hQ.ne_zero
  refine ⟨Q.leadingCoeff, hl, ?_⟩
  change Q = _
  rw [← he, mul_left_comm, ← C_mul, mul_inv_cancel₀ hl, C_1, mul_one]

local notation "ι" => (algebraMap (A ⊗[k] E) L)

/-- **No rational third secant intersection.** The two generic points of an irreducible
quartic are given independent finite record covers `A/F` and `E/T`. Their projection
coordinates are the base abscissas and the original plane-field generators. In the
fraction field of their tensor product over `k`, every collinear point on the quartic
is one of the two given points. -/
theorem no_third (p : k[X][X]) (hp : Irreducible p) (dY : 2 ≤ p.natDegree)
    (hbound : Bounded p 4) (htop : slopePoly p 4 ≠ 0) (B : PowerBasis (RatFunc k) F)
    (U : PowerBasis (RatFunc k) T) (hB : aeval B.gen (p.map (algebraMap k[X] (RatFunc k))) = 0)
    (hU : aeval U.gen (p.map (algebraMap k[X] (RatFunc k))) = 0) (u v : L) (hr : On p u v) :
    let ax := ι ((algebraMap (RatFunc k) A RatFunc.X) ⊗ₜ[k] (1:E))
    let ay := ι ((algebraMap F A B.gen) ⊗ₜ[k] (1:E))
    let bx := ι ((1:A) ⊗ₜ[k] (algebraMap (RatFunc k) E RatFunc.X))
    let by' := ι ((1:A) ⊗ₜ[k] (algebraMap T E U.gen))
    Col ax ay bx by' u v → (u = ax ∧ v = ay) ∨ (u = bx ∧ v = by') := by
  let ⟨g⟩ := OrdinaryModel.quartic_model k p hp dY hbound htop
  obtain ⟨s⟩ := pivot_branches g hbound
  obtain ⟨v',hv,he⟩ := plane_minpoly hp dY B hB
  obtain ⟨t,ht,hh⟩ := plane_minpoly hp dY U hU
  obtain ⟨η,hax,hay,hbx,hby⟩ := branch_images (A:=A) (E:=E) L B U hp.ne_zero hv ht he hh g s
  exact roots_in_field g s η hax hay hbx hby hr

end End
section CoordinateModels
open scoped IntermediateField
open IntermediateField
variable {k A : Type*} [Field k] [Field A] [Algebra k A]

/-- Realize the ordinary abscissa as the abstract rational parameter, without
changing the field of records. -/
def abscissa {x : A} (h : Transcendental k x) : RatFunc k →ₐ[k] A :=
  k⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x h).toAlgHom

lemma abscissa_data {x : A} (h : Transcendental k x) [FiniteDimensional k⟮x⟯ A] :
    letI := (abscissa h).toRingHom.toAlgebra
    IsScalarTower k (RatFunc k) A ∧ FiniteDimensional (RatFunc k) A ∧
      algebraMap (RatFunc k) A RatFunc.X = x := by
  let e := RatFunc.algEquivOfTranscendental x h
  letI := (abscissa h).toRingHom.toAlgebra
  have he : algebraMap (RatFunc k) A = (abscissa h).toRingHom := rfl
  refine ⟨IsScalarTower.of_algebraMap_eq (fun c ↦ ((abscissa h).commutes c).symm), ?_, ?_⟩
  · letI := e.toRingHom.toAlgebra
    haveI : IsScalarTower (RatFunc k) k⟮x⟯ A := .of_algebraMap_eq (fun _ ↦ rfl)
    haveI : FiniteDimensional (RatFunc k) k⟮x⟯ := Module.Finite.of_surjective
      (Algebra.linearMap (RatFunc k) k⟮x⟯) e.surjective
    exact Module.Finite.trans k⟮x⟯ A
  · simp [he, abscissa]

lemma fraction_eval [Algebra (RatFunc k) A] [IsScalarTower k (RatFunc k) A] (p : k[X][X]) (y : A) :
    aeval y (p.map (algebraMap k[X] (RatFunc k))) =
      p.eval₂ (aeval (algebraMap (RatFunc k) A RatFunc.X)).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RatFunc.algebraMap_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) A]
    rfl
  · simp

open scoped IntermediateField in
lemma chart_root [Algebra (RatFunc k) A] [IsScalarTower k (RatFunc k) A] {p : k[X][X]}
    {x y : A} (hx : algebraMap (RatFunc k) A RatFunc.X = x) (hy : IsIntegral (RatFunc k) y)
    (hpt : On p x y) :
    aeval (adjoin.powerBasis hy).gen (p.map (algebraMap k[X] (RatFunc k))) = 0 := by
  let V := (RatFunc k)⟮y⟯
  apply V.val.injective
  rw [map_zero]
  change V.val ((aeval _ : (RatFunc k)[X] →ₐ[RatFunc k] V) _) = 0
  rw [← AlgHom.comp_apply, ← aeval_algHom, fraction_eval, hx]
  exact hpt

end CoordinateModels
section Main
open scoped IntermediateField TensorProduct
open IntermediateField
variable {k A E L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field A] [Field E]
    [Algebra k A] [Algebra k E] [IsDomain (A ⊗[k] E)] [Field L] [Algebra k L]
    [Algebra (A ⊗[k] E) L] [IsScalarTower k (A ⊗[k] E) L] [IsFractionRing (A ⊗[k] E) L]

local notation "ι" => (algebraMap (A ⊗[k] E) L)

/-- Coordinate version: `A/k(ax)` and `E/k(bx)` are arbitrary finite extensions,
with independent tensor factors, and `(ax,ay)`, `(bx,by')` merely have to lie on the
specified quartic. There are no input embeddings, minimal polynomials, formal-series
branches, derivations, or genericity hypotheses on the composite secant. -/
theorem secant_only_endpoints {p : k[X][X]} (hp : Irreducible p) (dY : 2 ≤ p.natDegree)
    (hbound : Bounded p 4) (htop : slopePoly p 4 ≠ 0) {ax ay : A} {bx by' : E}
    (ha : Transcendental k ax) (hb : Transcendental k bx)
    [FiniteDimensional k⟮ax⟯ A] [FiniteDimensional k⟮bx⟯ E] (hA : On p ax ay) (hE : On p bx by')
    (u v : L) (hr : On p u v) :
    Col (ι (ax ⊗ₜ[k] (1:E))) (ι (ay ⊗ₜ[k] (1:E))) (ι ((1:A) ⊗ₜ[k] bx)) (ι ((1:A) ⊗ₜ[k] by')) u v →
      (u = ι (ax ⊗ₜ[k] (1:E)) ∧ v = ι (ay ⊗ₜ[k] (1:E))) ∨
      (u = ι ((1:A) ⊗ₜ[k] bx) ∧ v = ι ((1:A) ⊗ₜ[k] by')) := by
  let _ := (abscissa ha).toRingHom.toAlgebra
  let _ := (abscissa hb).toRingHom.toAlgebra
  obtain ⟨tA,fA,xA⟩ := abscissa_data ha
  obtain ⟨tE,fE,xE⟩ := abscissa_data hb
  let a := adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=RatFunc k) ay)
  let b := adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=RatFunc k) by')
  have ha' := chart_root xA (Algebra.IsIntegral.isIntegral ay) hA
  have hb' := chart_root xE (Algebra.IsIntegral.isIntegral by') hE
  have h := no_third (A:=A) (E:=E) p hp dY hbound htop a b ha' hb' u v hr
  dsimp only at h
  rw [xA,xE] at h
  exact h

end Main
end Erdos104.SecantProduct
