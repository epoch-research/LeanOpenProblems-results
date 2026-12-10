import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Closing the constants of a one-variable field slice

Work in a tower `k₀ → F → L`. Put `k = algebraicClosure k₀ L` and let `K` be
`k(image(F))` *inside* `L`. A specified finite parameter for `F/k₀` is still a
finite parameter for `K/k`, and the transcendence of every old element is unchanged.
No disjointness assumption is made. The proof of finiteness transports finitely
many algebraic field generators, not a putative field structure on a tensor product.

If `L` is algebraically closed, so is `k`. Any given `k₀`-automorphism of `L`
fixing the image of `F` stabilizes both fields. Its restriction is an automorphism
**over `k₀`**, not in general over `k`; an involution restricts to an involution.
`closedSlice_of_involution` collects these results. `exists_parameter` gives the
intrinsic function-field conclusion without importing a function-field predicate.
-/

namespace Erdos104.SliceBaseChange27

open IntermediateField

section FiniteBaseChange

/-- If `D/A` is finite and the two embeddings into `M` agree on `A`, then
`B(image(D))/B` is finite. The square is expressed using ring maps so it does
not require choosing any new algebra instances on the four fields. -/
theorem finiteDimensional_adjoin_range
    {A D B M : Type*} [Field A] [Field D] [Field B] [Field M]
    [Algebra A D] [Algebra B M] [FiniteDimensional A D]
    (f : A →+* B) (g : D →+* M)
    (comm : (algebraMap B M).comp f = g.comp (algebraMap A D)) :
    FiniteDimensional B (adjoin B (Set.range g)) := by
  obtain ⟨s, hs⟩ := fg_top A D
  let T := adjoin B (g '' (s : Set D))
  -- The preimage of `T` contains the coefficients as well as all the generators.
  let P : IntermediateField A D := (T.toSubfield.comap g).toIntermediateField (fun a ↦ by
    change (g.comp (algebraMap A D)) a ∈ T
    rw [← comm]
    exact T.algebraMap_mem (f a))
  have hP : adjoin A (s : Set D) ≤ P :=
    adjoin_le_iff.mpr fun x hx ↦ subset_adjoin B _ ⟨x, hx, rfl⟩
  have hT : adjoin B (Set.range g) = T := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨x, rfl⟩
      exact hP (hs ▸ mem_top (x := x))
    · exact adjoin.mono B _ _ (Set.image_subset_range _ _)
  rw [hT]
  let : Finite (g '' (s : Set D)) := (s.finite_toSet.image g).to_subtype
  apply finiteDimensional_adjoin
  rintro _ ⟨x, _, rfl⟩
  exact (IsIntegral.of_finite A x).map_of_comp_eq f g comm

/-- Change of constants for a specified parameter, in any generated target `K`.
The element in the new simple field is exactly the image `j t`. -/
theorem finiteDimensional_parameter_of_adjoin_eq_top
    {k₀ F k K : Type*} [Field k₀] [Field F] [Field k] [Field K]
    [Algebra k₀ F] [Algebra k₀ k] [Algebra k₀ K] [Algebra k K] [IsScalarTower k₀ k K]
    (j : F →ₐ[k₀] K) (hgen : adjoin k (Set.range j) = ⊤) (t : F)
    [FiniteDimensional k₀⟮t⟯ F] : FiniteDimensional k⟮j t⟯ K := by
  let A := k₀⟮t⟯
  let B := k⟮j t⟯
  have hAB : A.map j ≤ B.restrictScalars k₀ := by
    rw [show A = adjoin k₀ {t} by rfl, adjoin_map, Set.image_singleton, adjoin_simple_le_iff]
    exact mem_adjoin_simple_self k (j t)
  let f := (j.comp A.val).codRestrict (B.restrictScalars k₀).toSubalgebra
    (fun x ↦ hAB ⟨x.val, x.property, rfl⟩)
  have hfin := finiteDimensional_adjoin_range (A := A) (B := B) f.toRingHom j.toRingHom
    (RingHom.ext fun _ ↦ rfl)
  have htop : adjoin B (Set.range j.toRingHom) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k hgen
  rw [htop] at hfin
  exact topEquiv.toLinearEquiv.finiteDimensional

end FiniteBaseChange

section Tower

variable (k₀ F L : Type*) [Field k₀] [Field F] [Field L]
    [Algebra k₀ F] [Algebra k₀ L] [Algebra F L] [IsScalarTower k₀ F L]

/-- The curve field, as a subfield of the given ambient field over the new constants. -/
abbrev curveField : IntermediateField (algebraicClosure k₀ L) L :=
  adjoin (algebraicClosure k₀ L) (Set.range (algebraMap F L))

/-- The old field embeds into the curve field by the very same map as into `L`. -/
def ofOriginal : F →ₐ[k₀] curveField k₀ F L :=
  (IsScalarTower.toAlgHom k₀ F L).codRestrict ((curveField k₀ F L).restrictScalars k₀).toSubalgebra
    (fun x ↦ subset_adjoin (algebraicClosure k₀ L) _ ⟨x, rfl⟩)

@[simp] theorem coe_ofOriginal (x : F) :
    (ofOriginal k₀ F L x : L) = algebraMap F L x := rfl

/-- Generation holds internally, i.e. within `curveField`, not just within `L`. -/
theorem adjoin_ofOriginal : adjoin (algebraicClosure k₀ L) (Set.range (ofOriginal k₀ F L)) = ⊤ := by
  apply lift_injective (curveField k₀ F L)
  rw [lift_adjoin, lift_top, ← Set.range_comp]
  rfl

/-- Preservation and reflection of transcendence for every original element,
with the image viewed inside the actual curve field. -/
theorem transcendental_ofOriginal_iff (x : F) :
    Transcendental (algebraicClosure k₀ L) (ofOriginal k₀ F L x) ↔ Transcendental k₀ x := by
  rw [← Algebra.IsAlgebraic.transcendental_iff k₀ (algebraicClosure k₀ L)]
  exact (isAlgebraic_algHom_iff _ (ofOriginal k₀ F L).injective).not

/-- The same assertion for the image in `L` itself. -/
theorem transcendental_image_iff (x : F) :
    Transcendental (algebraicClosure k₀ L) (algebraMap F L x) ↔ Transcendental k₀ x := by
  rw [← Algebra.IsAlgebraic.transcendental_iff k₀ (algebraicClosure k₀ L)]
  exact transcendental_algebraMap_iff (algebraMap F L).injective

/-- The finite parameter does not change: it is the specified `t` from `F`,
viewed through `ofOriginal`. -/
theorem finiteDimensional_parameter (t : F) (hfin : FiniteDimensional k₀⟮t⟯ F) :
    FiniteDimensional (algebraicClosure k₀ L)⟮ofOriginal k₀ F L t⟯ (curveField k₀ F L) :=
  finiteDimensional_parameter_of_adjoin_eq_top _ (adjoin_ofOriginal k₀ F L) t

/-- Intrinsic one-variable function-field witness, with no dependency on TauCeti. -/
theorem exists_parameter (t : F) (ht : Transcendental k₀ t) (hfin : FiniteDimensional k₀⟮t⟯ F) :
    ∃ u : curveField k₀ F L, Transcendental (algebraicClosure k₀ L) u ∧
      FiniteDimensional (algebraicClosure k₀ L)⟮u⟯ (curveField k₀ F L) :=
  ⟨ofOriginal k₀ F L t, (transcendental_ofOriginal_iff k₀ F L t).2 ht,
    finiteDimensional_parameter k₀ F L t hfin⟩

end Tower

section Conjugation

variable {k₀ F L : Type*} [Field k₀] [Field F] [Field L] [Algebra k₀ L] [Algebra F L]

/-- Adjoining an invariant set to the new constants gives an invariant field.
`restrictScalars` matters: `σ` may act nontrivially on those constants. -/
theorem map_adjoin_constants (σ : L ≃ₐ[k₀] L) {S : Set L} (hS : σ.toAlgHom '' S = S) :
    ((adjoin (algebraicClosure k₀ L) S).restrictScalars k₀).map σ.toAlgHom =
      (adjoin (algebraicClosure k₀ L) S).restrictScalars k₀ := by
  rw [restrictScalars_adjoin_eq_sup, IntermediateField.map_sup,
    algebraicClosure.map_eq_of_algEquiv σ, adjoin_map, hS]

/-- In particular the ambient rational parameter field is invariant for any fixed `u`. -/
theorem map_parameter (σ : L ≃ₐ[k₀] L) {u : L} (hu : σ u = u) :
    (((algebraicClosure k₀ L)⟮u⟯).restrictScalars k₀).map σ.toAlgHom =
      ((algebraicClosure k₀ L)⟮u⟯).restrictScalars k₀ :=
  map_adjoin_constants σ ((Set.image_singleton ..).trans (congrArg singleton hu))

/-- Both summands of the compositum are stable: the old elements are fixed
pointwise and the algebraic elements over `k₀` are preserved setwise. -/
theorem map_curveField (σ : L ≃ₐ[k₀] L) (hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x) :
    ((curveField k₀ F L).restrictScalars k₀).map σ.toAlgHom =
      (curveField k₀ F L).restrictScalars k₀ := by
  apply map_adjoin_constants
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hfix)

/-- Restriction of the ambient automorphism to the curve; the constants need
only be fixed setwise. -/
noncomputable def curveConj (σ : L ≃ₐ[k₀] L)
    (hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x) :
    curveField k₀ F L ≃ₐ[k₀] curveField k₀ F L :=
  (((curveField k₀ F L).restrictScalars k₀).equivMap σ.toAlgHom).trans
    (equivOfEq (map_curveField σ hfix))

@[simp] theorem coe_curveConj (σ : L ≃ₐ[k₀] L)
    (hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x) (z : curveField k₀ F L) :
    (curveConj σ hfix z : L) = σ z := rfl

/-- On coefficients the restricted automorphism induces exactly the restriction
of `σ` to the relative algebraic closure. -/
theorem curveConj_algebraMap (σ : L ≃ₐ[k₀] L)
    (hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x) (c : algebraicClosure k₀ L) :
    curveConj σ hfix (algebraMap _ (curveField k₀ F L) c) =
      algebraMap _ (curveField k₀ F L) (σ.algebraicClosure c) := Subtype.ext rfl

theorem curveConj_involutive (σ : L ≃ₐ[k₀] L) (hσ : Function.Involutive σ)
    (hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x) :
    Function.Involutive (curveConj σ hfix) := fun z ↦ Subtype.ext (hσ z)

variable [Algebra k₀ F] [IsScalarTower k₀ F L]

@[simp] theorem curveConj_ofOriginal (σ : L ≃ₐ[k₀] L)
    (hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x) (x : F) :
    curveConj σ hfix (ofOriginal k₀ F L x) = ofOriginal k₀ F L x := Subtype.ext (hfix x)

/-- **Closed-constant common-curve slice.** The constants and the curve are the
specified subfields of `L`; the supplied involution restricts to a genuine
involution fixing every old element. Neither characteristic zero nor real
closedness is needed once the ambient algebraically closed field and action are given. -/
theorem closedSlice_of_involution [IsAlgClosed L] (σ : L ≃ₐ[k₀] L) (hσ : Function.Involutive σ)
    (hfix : ∀ x : F, σ (algebraMap F L x) = algebraMap F L x)
    (t : F) (ht : Transcendental k₀ t) (hfin : FiniteDimensional k₀⟮t⟯ F) :
    let k := algebraicClosure k₀ L
    let K := curveField k₀ F L
    let j := ofOriginal k₀ F L
    IsAlgClosed k ∧ k.map σ.toAlgHom = k ∧
      (K.restrictScalars k₀).map σ.toAlgHom = K.restrictScalars k₀ ∧
      Function.Involutive (curveConj σ hfix) ∧ (∀ x, curveConj σ hfix (j x) = j x) ∧
      (∀ x : F, Transcendental k (j x) ↔ Transcendental k₀ x) ∧
      ∃ u : K, Transcendental k u ∧ FiniteDimensional k⟮u⟯ K :=
  ⟨IsAlgClosure.isAlgClosed k₀, algebraicClosure.map_eq_of_algEquiv σ, map_curveField σ hfix,
    curveConj_involutive σ hσ hfix, curveConj_ofOriginal σ hfix,
    transcendental_ofOriginal_iff k₀ F L, exists_parameter k₀ F L t ht hfin⟩

end Conjugation

section AmbientParameter

variable {B E : Type*} [Field B] [Field E] [Algebra B E] {t : E}

/-- Adapter for a slice recorded as `G : IntermediateField B⟮t⟯ E` finite over
`B⟮t⟯`, rather than using an internal parameter `u : G`. For example, take
`G = adjoin B⟮t⟯ (S : Set E)`. Both simple fields are identified by inclusion in `E`.
Use this and `closedSlice_of_involution` with old field `G.restrictScalars B`. -/
theorem finiteDimensional_parameter_inside (G : IntermediateField B⟮t⟯ E)
    (hfin : FiniteDimensional B⟮t⟯ G) (u : G) (hu : (u : E) = t) : FiniteDimensional B⟮u⟯ G := by
  let j : G →ₐ[B] E := G.val.restrictScalars B
  have heq : B⟮u⟯.map j = B⟮t⟯ := by
    rw [adjoin_map, Set.image_singleton]
    exact congrArg (fun v : E ↦ B⟮v⟯) hu
  let e : B⟮u⟯ ≃ₐ[B] B⟮t⟯ := (B⟮u⟯.equivMap j).trans (equivOfEq heq)
  apply Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl G)
  refine RingHom.ext fun a ↦ Subtype.ext ?_
  exact congrArg (fun v : B⟮t⟯ ↦ (v : E)) (e.apply_symm_apply a)

end AmbientParameter

end Erdos104.SliceBaseChange27
