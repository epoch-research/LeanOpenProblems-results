import Submission.SquareProductTaylor
import Submission.MatchMenu

/-! # Relative static carriers from a product of two chord discriminants

A moving point and its quadratic conjugate are encoded on one tensor factor;
the other factor carries the static observer. Matching first coordinates by a
Taylor specialization in the moving factor leaves only three possible second
coordinates. No height or ramification estimates enter this argument. -/

noncomputable section
open scoped TensorProduct
open Erdos104.TaylorChart PowerSeries

namespace Erdos104.StaticCarrier

universe u
variable {k A B : Type u} [Field k] [CharZero k] [Field A] [Field B] [Algebra k A] [Algebra k B]
variable (D : Derivation k B B) (hD : ∀ b, D b = 0 → ∃ x:k, algebraMap k B x = b)
variable {K : Type*} [Field K] [Algebra (A ⊗[k] B) K] [IsFractionRing (A ⊗[k] B) K]
include hD

omit [CharZero k] in
/-- Local three-valued alternative at every matched abscissa. -/
theorem reflected_match {L : Type u} [Field L] [CharZero L] [Algebra k L]
    (φ : A →ₐ[k] L) (ψ : B →ₐ[k] L) {α β : A} {z w z' w' : B}
    (hz : φ α = ψ z) (hdz : D z ≠ 0) (hne : z ≠ z')
    (hs : IsSquare (algebraMap (A ⊗[k] B) K (disc α β z w * disc α β z' w'))) :
    φ β = ψ w ∨ φ β = ψ w' ∨ φ β = ψ (w' + 4/(z-z')) := by
  by_contra! hh
  let r := φ α - ψ z'
  let s := φ β - ψ w'
  have hr : r ≠ 0 := sub_ne_zero.mpr (hz ▸ ψ.injective.ne hne)
  have hs' : s ≠ 0 := sub_ne_zero.mpr hh.2.1
  have h4 : 4-r*s ≠ 0 := by
    intro h4
    apply hh.2.2
    rw [map_add, map_div₀, map_ofNat, map_sub, ← hz]
    change φ β = ψ w' + 4/r
    field_simp [hr]
    dsimp [s] at h4
    linear_combination -h4
  have hC : constantCoeff (chart D ψ φ (disc α β z' w')) ≠ 0 := by
    have hfour : (constantCoeff : L⟦X⟧ →+* L) 4 = 4 := map_ofNat _ _
    have he4 : chart D ψ φ (4 : A ⊗[k] B) = 4 := map_ofNat _ _
    simpa [disc,r,s,hfour,he4] using mul_ne_zero (mul_ne_zero hr hs') h4
  have hO : (chart D ψ φ (disc α β z' w')).order = 0 :=
    (order_eq_nat (n := 0)).mpr ⟨by simpa only [coeff_zero_eq_constantCoeff_apply] using hC, by simp⟩
  apply not_square_of_chart_order_one (chart D ψ φ).toRingHom (chart_injective D ψ φ hD) _ _ hs
  change (chart D ψ φ (disc α β z w * disc α β z' w')).order = 1
  rw [map_mul, order_mul, disc_order D ψ φ hz hh.1 hdz, hO, add_zero]

open Polynomial
abbrev zCoord (S : Type u) (k : Type u) [Field k] [Field S] [Algebra (RatFunc k) S] : S :=
  algebraMap (RatFunc k) S RatFunc.X

section
variable [Algebra (RatFunc k) A] [Algebra (RatFunc k) B]
variable [IsScalarTower k (RatFunc k) A] [IsScalarTower k (RatFunc k) B]

omit [CharZero k] in
private theorem dz_ne : D (zCoord B k) ≠ 0 := by
  intro hd
  obtain ⟨r, hr⟩ := hD _ hd
  have hx : Transcendental k (zCoord B k) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) B).injective).mpr RatFunc.transcendental_X
  exact hx (hr ▸ isAlgebraic_algebraMap (A := B) r)

/-- Evaluation of the carrier at a point with distinguished rational abscissa. -/
def atPoint (k : Type u) [Field k] {S : Type u} [Field S] [Algebra (RatFunc k) S]
    (P : k[X][X]) (w : S) : S :=
  P.eval₂ ((algebraMap (RatFunc k) S).comp (algebraMap k[X] (RatFunc k))) w

/-- An actual irreducible static carrier. The two bidegrees are standard finite;
the ordinate degree is at most three without using any real involution. -/
theorem from_square_product {β : A} {w z' w' : B} (hne : zCoord B k ≠ z')
    (hs : IsSquare (algebraMap (A ⊗[k] B) K
      (disc (zCoord A k) β (zCoord B k) w * disc (zCoord A k) β z' w'))) :
    ∃ P : k[X][X], Irreducible P ∧ P.natDegree ≤ 3 ∧ atPoint k P β = 0 ∧
      (atPoint k P w = 0 ∨ atPoint k P w' = 0 ∨ atPoint k P (w'+4/(zCoord B k-z')) = 0) := by
  let menu : Fin 3 → B := ![w,w',w'+4/(zCoord B k-z')]
  have hm : MatchMenu.Hits (F := RatFunc k) β menu := by
    intro L _ _ φ ψ
    let _ : Algebra k L := ((algebraMap (RatFunc k) L).comp (algebraMap k (RatFunc k))).toAlgebra
    let _ : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    have he : (φ.restrictScalars k) (zCoord A k) = (ψ.restrictScalars k) (zCoord B k) := by
      simp [zCoord]
    rcases reflected_match D hD (φ.restrictScalars k) (ψ.restrictScalars k) he (dz_ne D hD) hne hs with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨P,hP,hdeg,hb,i,hv⟩ := MatchMenu.plane_carrier hm
  refine ⟨P,hP,hdeg,hb,?_⟩
  fin_cases i <;> first | exact Or.inl hv | exact Or.inr (.inl hv) | exact Or.inr (.inr hv)

/-- Single-square (no flip) version. -/
theorem from_square {β : A} {w : B} (hs : IsSquare
    (algebraMap (A ⊗[k] B) K (disc (zCoord A k) β (zCoord B k) w))) :
    ∃ P : k[X][X], Irreducible P ∧ P.natDegree ≤ 1 ∧ atPoint k P β = 0 ∧ atPoint k P w = 0 := by
  have hm : MatchMenu.Hits (F := RatFunc k) β (fun _ : Fin 1 ↦ w) := by
    intro L _ _ φ ψ
    let _ : Algebra k L := ((algebraMap (RatFunc k) L).comp (algebraMap k (RatFunc k))).toAlgebra
    let _ : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    have he : (φ.restrictScalars k) (zCoord A k) = (ψ.restrictScalars k) (zCoord B k) := by simp [zCoord]
    exact ⟨0,matching_of_square D (ψ.restrictScalars k) (φ.restrictScalars k) hD (dz_ne D hD) he hs⟩
  obtain ⟨P,hp,hd,ha,_,hb⟩ := MatchMenu.plane_carrier hm
  exact ⟨P,hp,hd,ha,hb⟩

end

omit hD in
private def ratAt {S : Type*} [Field S] [Algebra k S] {z : S} (h : Transcendental k z) :
    RatFunc k →ₐ[k] S := (IntermediateField.adjoin k {z}).val.comp (RatFunc.algEquivOfTranscendental z h).toAlgHom

omit hD [CharZero k] in
private theorem ratAt_comp {S : Type*} [Field S] [Algebra k S] {z : S} (h : Transcendental k z) :
    (ratAt h).toRingHom.comp (algebraMap k[X] (RatFunc k)) = (aeval z).toRingHom := by
  ext x <;> simp [ratAt]
  change (ratAt h) (algebraMap k (RatFunc k) x) = _
  exact (ratAt h).commutes x

/-- Single-square sharp form for the actual (unmatched) abscissas. -/
theorem carrier_single {α β : A} {z w : B} (ha : Transcendental k α) (hz : Transcendental k z)
    (hs : IsSquare (algebraMap (A ⊗[k] B) K (disc α β z w))) :
    ∃ P : k[X][X], Irreducible P ∧ P.natDegree ≤ 1 ∧ P.eval₂ (aeval α).toRingHom β = 0 ∧
      P.eval₂ (aeval z).toRingHom w = 0 := by
  let _ : Algebra (RatFunc k) A := (ratAt ha).toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) B := (ratAt hz).toRingHom.toAlgebra
  let _ : IsScalarTower k (RatFunc k) A := IsScalarTower.of_algebraMap_eq (fun r ↦ ((ratAt ha).commutes r).symm)
  let _ : IsScalarTower k (RatFunc k) B := IsScalarTower.of_algebraMap_eq (fun r ↦ ((ratAt hz).commutes r).symm)
  have eA : zCoord A k = α := RatFunc.algEquivOfTranscendental_X α ha
  have eB : zCoord B k = z := RatFunc.algEquivOfTranscendental_X z hz
  have fA : (algebraMap (RatFunc k) A).comp (algebraMap k[X] (RatFunc k)) = (aeval α).toRingHom := ratAt_comp ha
  have fB : (algebraMap (RatFunc k) B).comp (algebraMap k[X] (RatFunc k)) = (aeval z).toRingHom := ratAt_comp hz
  rw [← eA, ←eB] at hs
  obtain ⟨P,hi,hdeg,xa,xb⟩ := from_square D hD hs
  exact ⟨P,hi,hdeg,by simpa only [atPoint, fA] using xa,by simpa only [atPoint, fB] using xb⟩

/-- Carrier extraction with the actual abscissas and polynomial evaluation, no
matched `RatFunc` instances need be provided by the caller. -/
theorem carrier {α β : A} {z w z' w' : B} (ha : Transcendental k α) (hz : Transcendental k z)
    (hs : IsSquare (algebraMap (A ⊗[k] B) K (disc α β z w)) ∨
      (z ≠ z' ∧ IsSquare (algebraMap (A ⊗[k] B) K (disc α β z w * disc α β z' w')))) :
    ∃ P : k[X][X], Irreducible P ∧ P.natDegree ≤ 3 ∧ P.eval₂ (aeval α).toRingHom β = 0 ∧
      (P.eval₂ (aeval z).toRingHom w = 0 ∨ P.eval₂ (aeval z).toRingHom w' = 0 ∨
        P.eval₂ (aeval z).toRingHom (w'+4/(z-z')) = 0) := by
  let _ : Algebra (RatFunc k) A := (ratAt ha).toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) B := (ratAt hz).toRingHom.toAlgebra
  let _ : IsScalarTower k (RatFunc k) A := IsScalarTower.of_algebraMap_eq (fun r ↦ ((ratAt ha).commutes r).symm)
  let _ : IsScalarTower k (RatFunc k) B := IsScalarTower.of_algebraMap_eq (fun r ↦ ((ratAt hz).commutes r).symm)
  have eA : zCoord A k = α := RatFunc.algEquivOfTranscendental_X α ha
  have eB : zCoord B k = z := RatFunc.algEquivOfTranscendental_X z hz
  have fA : (algebraMap (RatFunc k) A).comp (algebraMap k[X] (RatFunc k)) = (aeval α).toRingHom := ratAt_comp ha
  have fB : (algebraMap (RatFunc k) B).comp (algebraMap k[X] (RatFunc k)) = (aeval z).toRingHom := ratAt_comp hz
  rcases hs with H|⟨hn,H⟩
  · rw [← eA, ←eB] at H
    obtain ⟨P,hi,hdeg,xa,xb⟩ := from_square D hD H
    exact ⟨P,hi,hdeg.trans (by decide),by simpa only [atPoint, fA] using xa, Or.inl (by simpa only [atPoint, fB] using xb)⟩
  · rw [←eA, ←eB] at H
    rw [←eB] at hn
    obtain ⟨P,hi,hdeg,xa,xb⟩ := from_square_product D hD hn H
    exact ⟨P,hi,hdeg,by simpa only [atPoint, fA] using xa, by simpa only [atPoint, fB,eB] using xb⟩

end Erdos104.StaticCarrier
