import Submission.SecantProduct

/-! # An ambient-field obstruction for two snapshots on a quartic

Collinearity with two distinct joining lines forces the common site into the
fraction field of the two independent fields of point records, where the generic
secant has no third quartic point. The field containing the common site itself
need not be the record compositum or algebraic over it.
-/

namespace Erdos104.TwoSnapshot
open Polynomial SecantProduct
open scoped TensorProduct IntermediateField

section Lines
variable {F M : Type*} [Field F] [Field M]

/-- Determinant of the direction vectors of two affine lines. -/
def cross (ax ay bx by' cx cy dx dy : F) :=
  (bx-ax)*(dy-cy)-(by'-ay)*(dx-cx)

/-- The intersection of two nonparallel `F`-lines is `F`-rational even when the
common point is originally supplied only in another field. -/
lemma recover (η : F →+* M) (ax ay bx by' cx cy dx dy : F) (u v : M)
    (hD : η (cross ax ay bx by' cx cy dx dy) ≠ 0)
    (h₁ : Col (η ax) (η ay) (η bx) (η by') u v)
    (h₂ : Col (η cx) (η cy) (η dx) (η dy) u v) :
    ∃ x y : F, η x = u ∧ η y = v := by
  let G := cross ax ay bx by' cx cy dx dy
  let A := bx-ax
  let B := by'-ay
  let C := dx-cx
  let D := dy-cy
  let H := ay*A-ax*B
  let J := cy*C-cx*D
  refine ⟨(H*C-J*A)/G,(H*D-J*B)/G,?_,?_⟩
  all_goals
    rw [map_div₀, div_eq_iff hD]
    dsimp only [H,J,A,B,C,D,G,cross]
    simp only [map_mul, map_sub]
    unfold Col at h₁ h₂
  · linear_combination -(η dx-η cx)*h₁ + (η bx-η ax)*h₂
  · linear_combination -(η dy-η cy)*h₁ + (η by'-η ay)*h₂

/-- A common point and two distinct points on the second line make genuinely
different lines transverse. Only one endpoint needs to be known off the first line. -/
lemma cross_ne {ax ay bx by' cx cy dx dy u v : F} (h₁ : Col ax ay bx by' u v)
    (h₂ : Col cx cy dx dy u v) (hcd : cx ≠ dx ∨ cy ≠ dy) (hn : ¬ Col ax ay bx by' cx cy) :
    cross ax ay bx by' cx cy dx dy ≠ 0 := by
  intro he
  apply hn
  unfold Col at h₁ h₂ ⊢
  unfold cross at he
  rcases hcd with x|y
  · apply mul_right_cancel₀ (sub_ne_zero.mpr x.symm : dx-cx ≠ 0)
    linear_combination (dx-cx)*h₁ - (bx-ax)*h₂ - (u-cx)*he
  · apply mul_right_cancel₀ (sub_ne_zero.mpr y.symm : dy-cy ≠ 0)
    linear_combination (dy-cy)*h₁ - (by'-ay)*h₂ - (v-cy)*he

end Lines

section Product
variable {k A E M : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field A] [Field E] [Field M]
    [Algebra k A] [Algebra k E] [Algebra k M] [IsDomain (A ⊗[k] E)]

/-- Given independent record fields in an ambient overfield (injective product),
a common point of the two joining lines cannot be a third point of the quartic. -/
theorem snapshot_of_injective (i : A →ₐ[k] M) (j : E →ₐ[k] M)
    (hi : Function.Injective (Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all ..)))
    {p : k[X][X]} (hp : Irreducible p) (hY : 2 ≤ p.natDegree) (hB : GenericSecant.Bounded p 4)
    (hS : GenericSecant.slopePoly p 4 ≠ 0) {ax ay cx cy : A} {bx by' dx dy : E}
    (ha : Transcendental k ax) (hb : Transcendental k bx)
    [FiniteDimensional k⟮ax⟯ A] [FiniteDimensional k⟮bx⟯ E]
    (hA : On p ax ay) (hE : On p bx by') {u v : M} (hP : On p u v)
    (hL : Col (i ax) (i ay) (j bx) (j by') u v) (hL' : Col (i cx) (i cy) (j dx) (j dy) u v)
    (hD : cross (i ax) (i ay) (j bx) (j by') (i cx) (i cy) (j dx) (j dy) ≠ 0) :
    (u = i ax ∧ v = i ay) ∨ (u = j bx ∧ v = j by') := by
  let S := A ⊗[k] E
  let L := FractionRing S
  let e := Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all ..)
  let η : L →ₐ[k] M := IsFractionRing.liftAlgHom (g:=e) hi
  let a (x : A) : L := algebraMap S L (x ⊗ₜ[k] (1:E))
  let b (x : E) : L := algebraMap S L ((1:A) ⊗ₜ[k] x)
  have aη (x : A) : η (a x) = i x := by
    change (IsFractionRing.lift (g:=e.toRingHom) hi) _ = _
    rw [IsFractionRing.lift_algebraMap]
    change e _ = _
    simp [e]
  have bη (x : E) : η (b x) = j x := by
    change (IsFractionRing.lift (g:=e.toRingHom) hi) _ = _
    rw [IsFractionRing.lift_algebraMap]
    change e _ = _
    simp [e]
  obtain ⟨x,y,hx,hy⟩ := recover η.toRingHom (a ax) (a ay) (b bx) (b by') (a cx) (a cy) (b dx) (b dy) u v
    (by simpa [cross,aη,bη] using hD) (by simpa [aη,bη] using hL) (by simpa [aη,bη] using hL')
  change η x = u at hx
  change η y = v at hy
  have hpt : On p x y := by
    apply η.injective
    rw [map_zero]
    change η.toRingHom (p.eval₂ _ _) = _
    rw [hom_eval₂]
    have eq : η.toRingHom.comp (aeval x : k[X] →ₐ[k] L).toRingHom = (aeval u : k[X] →ₐ[k] M).toRingHom := by
      apply Polynomial.ringHom_ext <;> simp [hx]
    rw [eq]
    exact hy ▸ hP
  have hcol : Col (a ax) (a ay) (b bx) (b by') x y := by
    apply η.injective
    change η ((y - a ay) * (b bx - a ax)) = _
    simpa [Col,aη,bη,hx,hy] using hL
  have h := secant_only_endpoints (A:=A) (E:=E) hp hY hB hS ha hb hA hE x y hpt hcol
  change (x = a ax ∧ y = a ay) ∨ (x = b bx ∧ y = b by') at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨hx.symm.trans (aη _),hy.symm.trans (aη _)⟩
  · exact Or.inr ⟨hx.symm.trans (bη _),hy.symm.trans (bη _)⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Algebraic independence of the two abscissas in the ambient field, in
bivariate rather than multivariate coordinates. -/
lemma independent_test {x y : M} (h : AlgebraicIndependent k ![x,y]) :
    ∀ P : k[X][X], On P x y → P = 0 := by
  let S := Algebra.adjoin k ({x} : Set M)
  let X' : S := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have hX : Transcendental k X' := Subalgebra.transcendental_iff_transcendental_val.mpr
    (show Transcendental k x by simpa using h.transcendental 0)
  have hY : Transcendental S y := by
    have h' := h.transcendental_adjoin (s:=({0} : Set (Fin 2))) (i:=1) (by decide)
    have e : (![x,y] : Fin 2 → M) '' ({0} : Set (Fin 2)) = {x} := by rw [Set.image_singleton]; rfl
    rw [e] at h'
    exact h' 
  intro P hp
  have e : (algebraMap S M).comp (aeval X' : k[X] →ₐ[k] S).toRingHom = (aeval x).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [X']
  have hz : aeval y (P.map (aeval X' : k[X] →ₐ[k] S).toRingHom) = 0 := by
    rw [aeval_def, eval₂_map, e]
    exact hp
  have hzero := transcendental_iff.mp hY _ hz
  exact (Polynomial.map_eq_zero_iff (transcendental_iff_injective.mp hX)).mp hzero

omit [IsAlgClosed k] [CharZero k] in
/-- For two curve records, independence of the two abscissas makes the full
algebraic record fields independent in the ambient field. -/
theorem product_injective (i : A →ₐ[k] M) (j : E →ₐ[k] M) {ax : A} {bx : E}
    (ha : ∀ a : A, IsAlgebraic (↥k⟮ax⟯) a) (hb : ∀ e : E, IsAlgebraic (↥k⟮bx⟯) e)
    (hid : ∀ P : k[X][X], On P (i ax) (j bx) → P=0) :
    Function.Injective (Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all ..)) := by
  let e := Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all ..)
  let β : E →ₐ[k] A ⊗[k] E := Algebra.TensorProduct.includeRight
  let ev := (aeval (β bx) : A[X] →ₐ[A] A ⊗[k] E).toRingHom
  let ee := eval₂RingHom i.toRingHom (j bx)
  have he : e.toRingHom.comp ev = ee := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [e,ev,ee,Algebra.TensorProduct.algebraMap_apply]
    · simp [e,ev,ee,β]
  apply ArcLift.product_injective e.toRingHom bx (ArcLift.curve_certificates bx hb)
  change Function.Injective (e.toRingHom.comp ev)
  rw [he, injective_iff_map_eq_zero]
  let sa := (aeval ax : k[X] →ₐ[k] A).toRingHom
  let _ := sa.toAlgebra
  have : Algebra.IsAlgebraic k[X] A := ⟨fun a ↦ ArcLift.curve_certificates ax ha a⟩
  intro q hq
  by_contra hn
  obtain ⟨P,hP,hd⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R:=k[X]) hn
  have h' := _root_.map_dvd ee hd
  rw [hq,zero_dvd_iff] at h'
  apply hP <| hid P ?_
  change (P.map sa).eval₂ i.toRingHom (j bx) = 0 at h'
  rw [eval₂_map] at h'
  have hcomp : i.toRingHom.comp sa = (aeval (i ax) : k[X] →ₐ[k] M).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [sa]
  rwa [hcomp] at h'

omit [IsAlgClosed k] [CharZero k] in
lemma non_linear {p : k[X][X]} (hp : Irreducible p) (hd : 2 ≤ p.natDegree) {x y : E}
    (hx : Transcendental k x) (h : On p x y) (a b c : k)
    (he : algebraMap k E a*x+algebraMap k E b*y+algebraMap k E c = 0) : a=0 ∧ b=0 := by
  let i := algebraMap k E
  by_cases hb : b = 0
  · subst b
    have ez : aeval x (C a*X + C c) = 0 := by simpa using he
    have ep := transcendental_iff.mp hx _ ez
    exact ⟨by simpa [coeff_C_mul_X] using congrArg (fun p : k[X] ↦ p.coeff 1) ep, rfl⟩
  · exfalso
    have hbn : i b ≠ 0 := (_root_.map_ne_zero _).mpr hb
    let m := -a/b
    let d := -c/b
    have eq : y = i m*x + i d := by
      dsimp only [m,d]; rw [map_div₀, map_div₀, map_neg, map_neg]
      change i a*x+i b*y+i c=0 at he
      field_simp
      linear_combination he
    have hz : (p.map (aeval x : k[X] →ₐ[k] E).toRingHom).eval (i m*x+i d)=0 := by
      rw [← eq, Polynomial.eval_map]; exact h
    rw [← GenericSecant.line_eval_fiber, ← GenericSecant.ground_line, Polynomial.eval_map_algebraMap] at hz
    exact hx ⟨_,GenericSecant.not_a_line p hp hd m d,hz⟩

omit [IsAlgClosed k] [CharZero k] in
omit [IsDomain (A ⊗[k] E)] in
lemma left_chord_rigid (i : A →ₐ[k] M) (j : E →ₐ[k] M)
    (hi : Function.Injective (Algebra.TensorProduct.lift i j (fun _ _ ↦ Commute.all ..)))
    {p : k[X][X]} (hp : Irreducible p) (hd : 2 ≤ p.natDegree) {ax ay cx cy : A} {x y : E}
    (hx : Transcendental k x) (h : On p x y)
    (he : Col (i ax) (i ay) (j x) (j y) (i cx) (i cy)) : ax=cx ∧ ay=cy := by
  let a := cy-ay
  let b := ax-cx
  let c := -a*ax-b*ay
  have hz : a ⊗ₜ[k] x + b ⊗ₜ[k] y + c ⊗ₜ[k] (1:E) = 0 := by
    apply hi
    simp [a,b,c]
    unfold Col at he
    linear_combination he
  have hlin (ℓ : A →ₗ[k] k) : ℓ a = 0 ∧ ℓ b = 0 := by
    apply non_linear hp hd hx h _ _ (ℓ c)
    have hl := congrArg ((TensorProduct.lid k E).toLinearMap.comp (TensorProduct.map ℓ (LinearMap.id : E →ₗ[k] E))) hz
    simpa [Algebra.smul_def] using hl
  constructor
  · by_contra ne
    obtain ⟨q,hq⟩ := Module.Projective.exists_dual_ne_zero k (sub_ne_zero.mpr ne : b≠0)
    exact hq (hlin q).2
  · by_contra ne
    obtain ⟨q,hq⟩ := Module.Projective.exists_dual_ne_zero k (sub_ne_zero.mpr (Ne.symm ne) : a≠0)
    exact hq (hlin q).1

/-- **Two-snapshot quartic obstruction in an arbitrary ambient joint field.**
The single algebraic-independence test concerns only the first-snapshot
abscissas. A stationary common `p`-point on both joins is impossible if the
first endpoint really moves, the new endpoints differ, and the common point
is different from both first-snapshot endpoints. In fact the new points
need not satisfy the quartic. -/
theorem snapshot (i : A →ₐ[k] M) (j : E →ₐ[k] M) {p : k[X][X]}
    (hp : Irreducible p) (dY : 2 ≤ p.natDegree)
    (hB : GenericSecant.Bounded p 4) (hS : GenericSecant.slopePoly p 4 ≠ 0)
    {ax ay cx cy : A} {bx by' dx dy : E} (hid : AlgebraicIndependent k ![i ax,j bx])
    [FiniteDimensional k⟮ax⟯ A] [FiniteDimensional k⟮bx⟯ E] (hA : On p ax ay) (hE : On p bx by')
    (hm : ¬ (ax=cx ∧ ay=cy)) (hproper : i cx ≠ j dx ∨ i cy ≠ j dy)
    {u v : M} (hP : On p u v) (h₁ : Col (i ax) (i ay) (j bx) (j by') u v)
    (h₂ : Col (i cx) (i cy) (j dx) (j dy) u v) :
    (u=i ax ∧ v=i ay) ∨ (u=j bx ∧ v=j by') := by
  have ha : Transcendental k ax := by
    rintro ⟨P,hp,he⟩
    apply (show Transcendental k (i ax) by simpa using hid.transcendental 0)
    exact ⟨P,hp,by rw [aeval_algHom_apply,he,map_zero]⟩
  have hb : Transcendental k bx := by
    rintro ⟨P,hp,he⟩
    apply (show Transcendental k (j bx) by simpa using hid.transcendental 1)
    exact ⟨P,hp,by rw [aeval_algHom_apply,he,map_zero]⟩
  have hi := product_injective i j (ax:=ax) (bx:=bx) (fun _ ↦ IsAlgebraic.of_finite _ _) (fun _ ↦ IsAlgebraic.of_finite _ _) (independent_test hid)
  exact snapshot_of_injective i j hi hp dY hB hS ha hb hA hE hP h₁ h₂
    (cross_ne h₁ h₂ hproper (fun he ↦ hm (left_chord_rigid i j hi hp dY hb hE he)))

end Product
end Erdos104.TwoSnapshot
