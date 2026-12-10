import Submission.SectionJoin19

/-! # Realizing unary differential slots in the original function field

A scalar-tested identity of differentials is valid after *any* field embedding. For
one slot `(z,w,a)` its two realizations come from the same subfield `k(z)(w,a)`:
one is the original embedding into the section field, and the other sends `z` to
the common parameter in an algebraically closed field over `RatFunc k`.
-/

namespace Erdos104.SlotRealization19
open IntermediateField Polynomial
open SectionHall19 SectionTrace19 SectionJoin19

section Differential
variable {k E L M ι : Type*} [Field k] [Field E] [Algebra k E]
  [AddCommGroup M] [Module E M] [Module k M] [IsScalarTower k E M]
  [Field L] [Algebra k L]

/-- Linear functionals separate vectors over a field. Thus testing the coefficients
against scalar-valued derivations already tests every module-valued derivation. -/
theorem sum_smul_derivation_eq_zero (s : Finset ι) (b z : ι → E)
    (h : ∀ D : Derivation k E E, ∑ i ∈ s, b i * D (z i) = 0) (d : Derivation k E M) :
    ∑ i ∈ s, b i • d (z i) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff E _).mp
  intro f
  simp only [map_sum, map_smul, smul_eq_mul]
  exact h (f.compDer d)

/-- The exact input for the Taylor argument, with no separability, characteristic,
rank, or finite-dimensionality requirement. -/
theorem scalar_test_iff_kaehler (s : Finset ι) (b z : ι → E) :
    (∀ D : Derivation k E E, ∑ i ∈ s, b i * D (z i) = 0) ↔
      ∑ i ∈ s, b i • KaehlerDifferential.D k E (z i) = 0 := by
  refine ⟨fun h ↦ sum_smul_derivation_eq_zero s b z h _, fun h D ↦ ?_⟩
  simpa only [map_sum, map_smul, smul_eq_mul, Derivation.liftKaehlerDifferential_comp_D,
    map_zero] using congrArg D.liftKaehlerDifferential h

/-- Transport along an arbitrary embedding (not necessarily an algebraic extension,
or an automorphism). The derivation on `L` need not take `φ(E)` into itself. -/
theorem sum_derivation_map (φ : E →ₐ[k] L) (s : Finset ι) (b z : ι → E)
    (h : ∀ D : Derivation k E E, ∑ i ∈ s, b i * D (z i) = 0) (d : Derivation k L L) :
    ∑ i ∈ s, φ (b i) * d (φ (z i)) = 0 := by
  let := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom φ
  change ∑ i ∈ s, algebraMap E L (b i) * d (algebraMap E L (z i)) = 0
  simpa only [Algebra.smul_def, Derivation.compAlgebraMap_apply] using
    sum_smul_derivation_eq_zero s b z h (d.compAlgebraMap E)

end Differential

section Source
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E]

/-- The actual unary field inside `E`, built over its own first coordinate. -/
abbrev slotField (z w a : E) : IntermediateField k⟮z⟯ E := k⟮z⟯⟮w,a⟯

theorem slotField_restrictScalars (z w a : E) :
    (slotField k z w a).restrictScalars k = adjoin k {z,w,a} := by
  simpa only [Set.singleton_union] using adjoin_adjoin_left k ({z} : Set E) {w,a}

/-- The generators *in* the unary field. -/
abbrev slotZ (z w a : E) : slotField k z w a :=
  algebraMap k⟮z⟯ _ (AdjoinSimple.gen k z)

abbrev slotW (z w a : E) : slotField k z w a := AdjoinPair.gen₁ k⟮z⟯ w a
abbrev slotA (z w a : E) : slotField k z w a := AdjoinPair.gen₂ k⟮z⟯ w a

/-- Parameterization of the coefficient field at the original transcendental `z`. -/
noncomputable def slotParam {z : E} (w a : E) (hz : Transcendental k z) :
    RatFunc k →ₐ[k] slotField k z w a :=
  (IsScalarTower.toAlgHom k k⟮z⟯ _).comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom

@[simp] theorem slotParam_X {z : E} (w a : E) (hz : Transcendental k z) :
    slotParam k w a hz RatFunc.X = slotZ k z w a := by
  apply Subtype.ext
  exact RatFunc.algEquivOfTranscendental_X z hz

/-- Finiteness holds for the parameter map of *this* slot. It does not impose an
`Algebra (RatFunc k) E` shared by different slots. -/
theorem slotParam_finite {z w a : E} (hz : Transcendental k z)
    (hw : IsAlgebraic k⟮z⟯ w) (ha : IsAlgebraic k⟮z⟯ a) :
    (slotParam k w a hz).toRingHom.Finite := by
  exact RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr (finiteDimensional_adjoin_pair hw.isIntegral ha.isIntegral))
    (RatFunc.algEquivOfTranscendental z hz).toRingEquiv.finite

/-- An embedding of the unary field with `X` acting as this slot's `z`. -/
abbrev ResidueEmbedding {z : E} (w a : E) (hz : Transcendental k z)
    (Ω : Type*) [Field Ω] [Algebra (RatFunc k) Ω] :=
  letI : Algebra (RatFunc k) (slotField k z w a) := (slotParam k w a hz).toRingHom.toAlgebra
  slotField k z w a →ₐ[RatFunc k] Ω

variable {k} {Ω L : Type*} [Field Ω] [Algebra (RatFunc k) Ω] [Field L] [Algebra k L]

/-- The unary-field inclusion usable even if the section field is different from `E`. -/
abbrev slotInclusion (z w a : E) : slotField k z w a →ₐ[k] E :=
  (slotField k z w a).val.restrictScalars k

/-- Choose a residue embedding independently for each slot. Only the target must
be algebraically closed, not the surface field or the constant field. -/
noncomputable def residueLift (Ω : Type*) [Field Ω] [Algebra (RatFunc k) Ω] [IsAlgClosed Ω]
    {z w a : E} (hz : Transcendental k z) (hw : IsAlgebraic k⟮z⟯ w)
    (ha : IsAlgebraic k⟮z⟯ a) : ResidueEmbedding k w a hz Ω := by
  letI : Algebra (RatFunc k) (slotField k z w a) := (slotParam k w a hz).toRingHom.toAlgebra
  haveI : FiniteDimensional (RatFunc k) (slotField k z w a) := slotParam_finite k hz hw ha
  exact IsAlgClosed.lift (R := RatFunc k) (S := slotField k z w a) (M := Ω)

@[simp] theorem residue_at {z w a : E} {hz : Transcendental k z}
    (ε : ResidueEmbedding k w a hz Ω) :
    ε (slotZ k z w a) = algebraMap (RatFunc k) Ω RatFunc.X := by
  let : Algebra (RatFunc k) (slotField k z w a) := (slotParam k w a hz).toRingHom.toAlgebra
  rw [← slotParam_X k w a hz]
  exact ε.commutes _

/-- Realize the slot on the section via `φ` and at the common parameter via `ε`.
An embedding `φ` of the *surface* is all that is needed on the section side. -/
noncomputable def specialization (φ : E →ₐ[k] L) {z w a : E} {hz : Transcendental k z}
    (ε : ResidueEmbedding k w a hz Ω) :
    SlotBridge k Ω (φ z) (φ w) (φ a) (ε (slotW k z w a)) (ε (slotA k z w a)) := by
  letI : Algebra (RatFunc k) (slotField k z w a) := (slotParam k w a hz).toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom (slotParam k w a hz)
  have hX : algebraMap (RatFunc k) (slotField k z w a) RatFunc.X = slotZ k z w a :=
    slotParam_X k w a hz
  let b := SlotBridge.of_embeddings (φ.comp (slotInclusion z w a)) ε (slotW k z w a) (slotA k z w a)
  rw [hX] at b
  exact b

/-- Restrict the chosen residue lift to a `k`-embedding, as in the Taylor interface. -/
noncomputable def ResidueEmbedding.toK [Algebra k Ω] [IsScalarTower k (RatFunc k) Ω]
    {z w a : E} {hz : Transcendental k z} (ε : ResidueEmbedding k w a hz Ω) :
    slotField k z w a →ₐ[k] Ω := by
  letI : Algebra (RatFunc k) (slotField k z w a) := (slotParam k w a hz).toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom (slotParam k w a hz)
  exact ε.restrictScalars k

@[simp] theorem ResidueEmbedding.toK_apply [Algebra k Ω] [IsScalarTower k (RatFunc k) Ω]
    {z w a : E} {hz : Transcendental k z} (ε : ResidueEmbedding k w a hz Ω)
    (v : slotField k z w a) : ε.toK v = ε v := rfl

/-- The transcendence hypothesis as a statement about the internal generator. -/
theorem slotZ_transcendental {z : E} (w a : E) (hz : Transcendental k z) :
    Transcendental k (slotZ k z w a) :=
  fun h ↦ hz (h.algHom (slotInclusion z w a))

/-- Algebraicity over a unary parameter is invariant under embedding the entire field;
this compares two actual singleton adjoins, not merely two base-field extensions. -/
theorem isAlgebraic_coord_map_iff (φ : E →ₐ[k] L) (z x : E) :
    IsAlgebraic k⟮φ z⟯ (φ x) ↔ IsAlgebraic k⟮z⟯ x := by
  let e : k⟮z⟯ ≃ₐ[k] k⟮φ z⟯ := (k⟮z⟯.equivMap φ).trans
    (equivOfEq (by rw [adjoin_map, Set.image_singleton]))
  exact isAlgebraic_ringHom_iff_of_comp_eq e φ φ.injective (RingHom.ext fun _ ↦ rfl)

/-- `T` is finite over its internally generated `k(z)`, not just algebraic. -/
theorem slotField_finiteDimensional {z w a : E} (hw : IsAlgebraic k⟮z⟯ w)
    (ha : IsAlgebraic k⟮z⟯ a) : FiniteDimensional k⟮slotZ k z w a⟯ (slotField k z w a) := by
  let f := slotInclusion (k := k) z w a
  let e : k⟮slotZ k z w a⟯ ≃ₐ[k] k⟮z⟯ := (k⟮slotZ k z w a⟯.equivMap f).trans
    (equivOfEq (by rw [adjoin_map, Set.image_singleton]; rfl))
  have eq : algebraMap k⟮slotZ k z w a⟯ (slotField k z w a) =
      (algebraMap k⟮z⟯ (slotField k z w a)).comp e.toRingHom := RingHom.ext fun _ ↦ rfl
  apply RingHom.finite_algebraMap.mp
  rw [eq]
  exact (RingHom.finite_algebraMap.mpr (finiteDimensional_adjoin_pair hw.isIntegral ha.isIntegral)).comp
    e.toRingEquiv.finite

/-- In particular the internally stated unary algebraicity input of the Taylor endpoint
holds for the canonical subfield of the original realization. -/
theorem slotField_isAlgebraic {z w a : E} (hw : IsAlgebraic k⟮z⟯ w)
    (ha : IsAlgebraic k⟮z⟯ a) : Algebra.IsAlgebraic k⟮slotZ k z w a⟯ (slotField k z w a) := by
  have := slotField_finiteDimensional hw ha
  infer_instance

/-- The actual image used when forming a pair compositum of slot fields. -/
theorem slotInclusion_fieldRange (z w a : E) :
    (slotInclusion (k := k) z w a).fieldRange = adjoin k {z,w,a} :=
  (fieldRange_val ((slotField k z w a).restrictScalars k)).trans (slotField_restrictScalars k z w a)

/-- Dominance over a coordinate pair already gives algebraicity over its slot-field
compositum. No disjointness, separability, or common choice of a place is needed here. -/
theorem slotPair_isAlgebraic {z z' : E} (w a w' a' : E) (h : Algebra.IsAlgebraic k⟮z,z'⟯ E) :
    Algebra.IsAlgebraic ↥((slotInclusion (k := k) z w a).fieldRange ⊔
      (slotInclusion (k := k) z' w' a').fieldRange) E := by
  let F := (slotInclusion (k := k) z w a).fieldRange
  let G := (slotInclusion (k := k) z' w' a').fieldRange
  have hle : k⟮z,z'⟯ ≤ F ⊔ G := by
    rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(le_sup_left : F ≤ F ⊔ G) ⟨slotZ k z w a, rfl⟩,
      (le_sup_right : G ≤ F ⊔ G) ⟨slotZ k z' w' a', rfl⟩⟩
  exact ⟨fun x ↦ IsAlgebraic.tower_top_of_subalgebra_le hle (h.1 x)⟩

end Source

section AllLifts
variable {k Ω : Type*} [Field k] [Field Ω]
variable [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]

/-- Consume the independently quantified, at-parameter `k`-embeddings of the Taylor
endpoint as the precise orbit `PairRule` for *any* independently chosen representatives.
The two embeddings are composed with different automorphisms; no common lift is used. -/
theorem pairRule_of_all_at {T : Fin 3 → Type*} [∀ i, Field (T i)] [∀ i, Algebra k (T i)]
    (z w a : ∀ i, T i) (ε : ∀ i, T i →ₐ[k] Ω)
    (hε : ∀ i, ε i (z i) = algebraMap (RatFunc k) Ω RatFunc.X)
    (H : ∀ (i j : Fin 3), i ≠ j → ∀ (e : T i →ₐ[k] Ω) (f : T j →ₐ[k] Ω),
      e (z i) = algebraMap (RatFunc k) Ω RatFunc.X →
      f (z j) = algebraMap (RatFunc k) Ω RatFunc.X →
      e (w i) ≠ f (w j) → e (a i) + f (a j) = 0) :
    PairRule (RatFunc k) (fun i ↦ ε i (w i)) (fun i ↦ ε i (a i)) := by
  intro i j hij σ τ hne
  apply H i j hij (((σ.restrictScalars k).toAlgHom).comp (ε i))
    (((τ.restrictScalars k).toAlgHom).comp (ε j)) _ _ hne
  · change σ (ε i (z i)) = _
    rw [hε, σ.commutes]
  · change τ (ε j (z j)) = _
    rw [hε, τ.commutes]

end AllLifts

section Section
variable {k K E L Ω : Type*} [Field k] [Field K] [Field E] [Field L] [Field Ω]
  [Algebra k E] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  [Algebra (RatFunc k) Ω] [Algebra k Ω] [IsScalarTower k (RatFunc k) Ω]

/-- Transport vanishing of a split support. This is the nested evaluation used in the
section API (`curveVal (algebraMap k E) z w Γ`). -/
theorem map_support_zero (φ : E →ₐ[k] L) (Γ : k[X][X]) {z w : E}
    (h : Γ.eval₂ (aeval z).toRingHom w = 0) : Γ.eval₂ (aeval (φ z)).toRingHom (φ w) = 0 := by
  have e : φ.toRingHom.comp (aeval z).toRingHom = (aeval (φ z)).toRingHom :=
    RingHom.ext fun P ↦ (aeval_algHom_apply φ z P).symm
  rw [← e]
  exact (hom_eval₂ Γ (aeval z).toRingHom φ.toRingHom w).symm.trans
    ((congrArg φ h).trans (map_zero φ))

/-- Source-slot version of `SectionJoin19.no_pair_rule`. Only the slope needs a unary
algebraicity hypothesis: for `w` it follows from its irreducible positive-degree support.
The `SectionCert`s are inputs from the generic-section calculation, not assumptions about
all lifts. This lemma *refutes* the all-embeddings law in this section setting; the
opposite implication from the Taylor/square argument is a separate input.
-/
theorem not_all_at_of_section [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω]
    [CharZero k] [Normal K L] [IsAlgClosed L] [CharZero K] [CharZero L]
    (φ : E →ₐ[k] L) {u v : K}
    (hgen : AlgebraicIndependent k ![algebraMap K L u, algebraMap K L v])
    (z w a : Fin 3 → E) (hz : ∀ i, Transcendental k (z i)) (hinj : Function.Injective z)
    (hunit : ∀ i, (φ (z i) - algebraMap K L u) * (φ (w i) - algebraMap K L v) = 1)
    (Γ : Fin 3 → k[X][X]) (hir : ∀ i, Irreducible (Γ i)) (hd : ∀ i, (Γ i).natDegree ≠ 0)
    (hroot : ∀ i, (Γ i).eval₂ (aeval (z i)).toRingHom (w i) = 0)
    (Q : ∀ i, SectionCert u v (Γ i) L) (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i))
    (ha : ∀ i, a i ≠ 0) (hrel : ∀ D : Derivation k E E, ∑ i, a i * D (z i) = 0) :
    ¬ ∀ (i j : Fin 3), i ≠ j →
      ∀ (e : slotField k (z i) (w i) (a i) →ₐ[k] Ω) (f : slotField k (z j) (w j) (a j) →ₐ[k] Ω),
      e (slotZ k (z i) (w i) (a i)) = algebraMap (RatFunc k) Ω RatFunc.X →
      f (slotZ k (z j) (w j) (a j)) = algebraMap (RatFunc k) Ω RatFunc.X →
      e (slotW k (z i) (w i) (a i)) ≠ f (slotW k (z j) (w j) (a j)) →
      e (slotA k (z i) (w i) (a i)) + f (slotA k (z j) (w j) (a j)) = 0 := by
  intro H
  let ε (i : Fin 3) := residueLift Ω (hz i) (ordinate_algebraic (hir i) (hd i) (hroot i)) (halg i)
  have b (i : Fin 3) := specialization φ (ε i)
  have hn (i : Fin 3) : ε i (slotA k (z i) (w i) (a i)) ≠ 0 :=
    (map_ne_zero (ε i)).mpr (fun h ↦ ha i (congrArg Subtype.val h))
  apply no_pair_rule hgen (φ.injective.comp hinj) hunit Γ hir hd
    (fun i ↦ map_support_zero φ _ (hroot i)) Q b (fun i ↦ (map_ne_zero φ).mpr (ha i)) hn
    (sum_derivation_map φ Finset.univ a z hrel)
  exact pairRule_of_all_at _ _ _ (fun i ↦ (ε i).toK) (fun i ↦ residue_at (ε i)) H

end Section
end Erdos104.SlotRealization19
