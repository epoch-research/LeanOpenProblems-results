import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.Tactic.Linarith
import Submission.SnapshotRoots

/-!
# A simultaneous real second snapshot of a one-variable function field

Starting with one actual embedding into `U` of a finite separable extension of `k(t)`,
we construct another `k`-embedding of the **entire field** into the same `U`. Its parameter
can be chosen transcendental over any specified countable field in `U`.
-/

open Set Filter Polynomial IntermediateField
open scoped Topology

namespace Erdos104.Snapshot

section ChangeParameter

variable {k U : Type*} [Field k] [Field U] [Algebra k U] {t s : U}

/-- The change of parameter `k(t) → U`, given by `t ↦ s` for transcendental `t` and `s`. -/
noncomputable def parameterHom (ht : Transcendental k t) (hs : Transcendental k s) :
    k⟮t⟯ →ₐ[k] U :=
  (ratHom s hs).comp (RatFunc.algEquivOfTranscendental t ht).symm.toAlgHom

@[simp] theorem parameterHom_gen (ht : Transcendental k t) (hs : Transcendental k s) :
    parameterHom ht hs (AdjoinSimple.gen k t) = s := by
  simp [parameterHom]

@[simp] theorem parameterHom_self (ht : Transcendental k t) :
    parameterHom ht ht = k⟮t⟯.val := by
  ext x
  change ((RatFunc.algEquivOfTranscendental t ht)
    ((RatFunc.algEquivOfTranscendental t ht).symm x) : U) = x
  rw [AlgEquiv.apply_symm_apply]

/-- Write all coefficients of the same polynomial in the rational parameter. -/
noncomputable def inParameter (ht : Transcendental k t) (p : (k⟮t⟯)[X]) : (RatFunc k)[X] :=
  p.map (RatFunc.algEquivOfTranscendental t ht).symm.toRingHom

theorem specialize_inParameter (ht : Transcendental k t) (hs : Transcendental k s)
    (p : (k⟮t⟯)[X]) : specialize (inParameter ht p) s = p.map (parameterHom ht hs).toRingHom := by
  rw [specialize_eq_map _ s hs, inParameter, Polynomial.map_map]
  rfl

end ChangeParameter

section Lift

variable {k K L U : Type*} [Field k] [Field K] [Field L] [Field U]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [Algebra k U]

/-- Given a real root after changing the coefficient embedding, the adjoined-root
presentation lifts that embedding to the whole field, not just to the individual coordinates. -/
theorem lift_at_root {p : K[X]} (J : IsAdjoinRoot L p) (f : K →ₐ[k] U) {z : U}
    (hz : (p.map f.toRingHom).eval z = 0) :
    ∃ σ : L →ₐ[k] U, (∀ a : K, σ (algebraMap K L a) = f a) ∧ σ J.root = z := by
  have hz' : p.eval₂ f.toRingHom z = 0 := by rwa [eval₂_eq_eval_map]
  let φ := J.lift f.toRingHom z hz'
  refine ⟨{ φ with commutes' := ?_ }, J.lift_algebraMap hz', J.lift_root hz'⟩
  intro a
  rw [IsScalarTower.algebraMap_apply k K L]
  exact (J.lift_algebraMap hz' _).trans (f.commutes a)

end Lift

section Local

variable {k U : Type*} [Field k] [Field U] [Algebra k U] {t : U}
  {L : Type*} [Field L] [Algebra k⟮t⟯ L] [Algebra k L] [IsScalarTower k k⟮t⟯ L]
  [LinearOrder U] [IsStrictOrderedRing U] [PolynomialIVT U]

section Topological
variable [TopologicalSpace U] [OrderTopology U]

/-- Strong local form: every sufficiently close transcendental parameter has a lift,
and the new value of the supplied primitive element can be kept in `N`. -/
theorem eventually_extend_primitive (ht : Transcendental k t) (i : L →ₐ[k⟮t⟯] U)
    {θ : L} (hθ : (k⟮t⟯)⟮θ⟯ = ⊤) (hsep : IsSeparable k⟮t⟯ θ) {N : Set U}
    (hN : N ∈ 𝓝 (i θ)) : ∀ᶠ s in 𝓝 t, ∀ hs : Transcendental k s,
      ∃ σ : L →ₐ[k] U, (∀ a : k⟮t⟯, σ (algebraMap k⟮t⟯ L a) = parameterHom ht hs a) ∧
        σ θ ∈ N := by
  let p := minpoly k⟮t⟯ θ
  let P := inParameter ht p
  have hspecial : specialize P t = p.map (algebraMap k⟮t⟯ U) := by
    rw [show P = inParameter ht p from rfl, specialize_inParameter ht ht, parameterHom_self]
    rfl
  have hD (n) (_hn : n ∈ P.support) : aeval t (P.coeff n).denom ≠ 0 :=
    fun he ↦ (P.coeff n).denom_ne_zero (transcendental_iff.mp ht _ he)
  have hr : aeval (i θ) p = 0 := by rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hd : aeval (i θ) p.derivative ≠ 0 := hsep.aeval_derivative_ne_zero hr
  have hr' : (specialize P t).eval (i θ) = 0 := by rwa [hspecial, eval_map_algebraMap]
  have hd' : (specialize P t).derivative.eval (i θ) ≠ 0 := by
    rwa [hspecial, derivative_map, eval_map_algebraMap]
  filter_upwards [eventually_rational_root P hD hr' hd' hN] with s hsRoot
  intro hs
  obtain ⟨z, hzN, hz⟩ := hsRoot
  let J := IsAdjoinRoot.mkOfPrimitiveElement hsep.isIntegral hθ
  have hJ : J.root = θ := IsAdjoinRoot.mkOfAdjoinEqTop_root _ _
  obtain ⟨σ, hσ, hσz⟩ := lift_at_root J (parameterHom ht hs) (z := z)
    (by simpa only [P, specialize_inParameter ht hs] using hz)
  exact ⟨σ, hσ, by rwa [← hJ, hσz]⟩

/-- One lift works for all elements of a finite separable one-variable function field. -/
theorem eventually_extend (ht : Transcendental k t) (i : L →ₐ[k⟮t⟯] U)
    [FiniteDimensional k⟮t⟯ L] [Algebra.IsSeparable k⟮t⟯ L] :
    ∀ᶠ s in 𝓝 t, ∀ hs : Transcendental k s, ∃ σ : L →ₐ[k] U,
      ∀ a : k⟮t⟯, σ (algebraMap k⟮t⟯ L a) = parameterHom ht hs a := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element k⟮t⟯ L
  filter_upwards [eventually_extend_primitive ht i hθ (Algebra.IsSeparable.isSeparable _ θ)
    (N := univ) univ_mem] with s he
  intro hs
  obtain ⟨σ, hσ, _⟩ := he hs
  exact ⟨σ, hσ⟩

end Topological
end Local

section Avoid

variable {U : Type*} [Field U] [LinearOrder U] [IsStrictOrderedRing U]

/-- Even infinitesimal intervals are uncountable; an Archimedean argument would not suffice. -/
theorem uncountable_Ioo [Uncountable U] {a b : U} (hab : a < b) : Uncountable (Ioo a b) := by
  let e := orderIsoIooNegOneOne U
  let r := (b - a) / 2
  let c := (a + b) / 2
  have hr : 0 < r := div_pos (sub_pos.mpr hab) zero_lt_two
  let f : U → Ioo a b := fun x ↦ ⟨c + r * (e x : U), by
    have hl := mul_lt_mul_of_pos_left (e x).property.1 hr
    have hu := mul_lt_mul_of_pos_left (e x).property.2 hr
    rw [mul_neg_one] at hl
    rw [mul_one] at hu
    change a < c + r * (e x : U) ∧ c + r * (e x : U) < b
    dsimp [c, r] at *
    constructor <;> linarith⟩
  have hf : Function.Injective f := by
    intro x y he
    apply e.injective
    apply Subtype.ext
    exact mul_left_cancel₀ hr.ne' (add_left_cancel (congrArg Subtype.val he))
  exact hf.uncountable

theorem exists_mem_Ioo_notMem [Uncountable U] {a b : U} (hab : a < b)
    {S : Set U} (hS : S.Countable) : ∃ x ∈ Ioo a b, x ∉ S :=
  Set.not_subset.mp fun h ↦ (uncountable_Ioo hab).not_countable (hS.mono h).to_subtype

end Avoid

section Global

variable {k U : Type*} [Field k] [Field U] [Algebra k U] {t : U}
  {L : Type*} [Field L] [Algebra k⟮t⟯ L] [Algebra k L] [IsScalarTower k k⟮t⟯ L]
  [LinearOrder U] [IsStrictOrderedRing U] [PolynomialIVT U]
  [Countable k] [Uncountable U] [FiniteDimensional k⟮t⟯ L] [Algebra.IsSeparable k⟮t⟯ L]

/-- A simultaneous second snapshot into `U` itself. The specified countable field `F` need not
contain `k`. Besides transcendence over `F`, one may exclude an arbitrary countable set `S`.
Both parameters lie in the prescribed interval; the returned algebra hom is injective since `L`
is a field. Apply with `i := L.val` for an actual intermediate field over `k(t)`. -/
theorem exists_secondSnapshot (ht : Transcendental k t) (i : L →ₐ[k⟮t⟯] U)
    (F : Type*) [Field F] [Algebra F U] [Countable F] {a b : U} (hI : t ∈ Ioo a b)
    {S : Set U} (hS : S.Countable) :
    ∃ s ∈ Ioo a b, s ≠ t ∧ s ∉ S ∧ Transcendental F s ∧ ∃ σ : L →ₐ[k] U,
      σ (algebraMap k⟮t⟯ L (AdjoinSimple.gen k t)) = s := by
  let := Preorder.topology U
  let : OrderTopology U := ⟨rfl⟩
  let bad := insert t ((S ∪ {x : U | IsAlgebraic F x}) ∪ {x : U | IsAlgebraic k x})
  have hb : bad.Countable := ((hS.union (Algebraic.countable F U)).union
    (Algebraic.countable k U)).insert t
  obtain ⟨l, r, hlr, H⟩ := ((eventually_extend ht i).and (Ioo_mem_nhds hI.1 hI.2)).exists_Ioo_subset
  obtain ⟨s, hslr, hg⟩ := exists_mem_Ioo_notMem (hlr.1.trans hlr.2) hb
  simp only [bad, mem_insert_iff, mem_union, mem_ofPred_eq, not_or] at hg
  obtain ⟨σ, hσ⟩ := (H hslr).1 hg.2.2
  exact ⟨s, (H hslr).2, hg.1, hg.2.1.1, hg.2.1.2, σ, (hσ _).trans (parameterHom_gen _ _)⟩

end Global

section CountableFields

variable (k : Type*) {U : Type*} [Field k] [Field U] [Algebra k U] [Countable k]

/-- Adjoining countably many scalars to a countable base gives a countable field,
even if the ambient and base universes differ. -/
theorem countable_adjoin {S : Set U} (hS : S.Countable) : Countable (adjoin k S) := by
  have := hS.to_subtype
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lift_le_aleph0.mp
  refine (lift_cardinalMk_adjoin_le k S).trans ?_
  exact max_le (max_le (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)
    (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)) le_rfl

/-- A countable base and an algebraic extension suffice: no presentations or enumerations. -/
theorem countable_algebraic_extension [Algebra.IsAlgebraic k U] : Countable U := by
  have h : {x : U | IsAlgebraic k x} = univ := eq_univ_of_forall (fun x ↦ Algebra.IsAlgebraic.isAlgebraic x)
  exact countable_univ_iff.mp (h ▸ Algebraic.countable k U)

end CountableFields

section Subfields

variable {k U : Type*} [Field k] [Field U] [Algebra k U] {t : U}
  [LinearOrder U] [IsStrictOrderedRing U] [PolynomialIVT U] [Countable k] [Uncountable U]

/-- The copy of the chosen parameter in a field over `k(t)`. -/
abbrev paramIn (k : Type*) [Field k] {U : Type*} [Field U] [Algebra k U] (t : U)
    (L : Type*) [Field L] [Algebra k⟮t⟯ L] : L := algebraMap k⟮t⟯ L (AdjoinSimple.gen k t)

/-- With actual intermediate fields there are no tower, separability or extra countability
obligations: the chosen image of the parameter is transcendental over `k(S)` jointly. -/
theorem exists_snapshot_avoidingScalars (ht : Transcendental k t) (L : IntermediateField k⟮t⟯ U)
    [FiniteDimensional k⟮t⟯ L] {S : Set U} (hS : S.Countable) {a b : U} (hI : t ∈ Ioo a b) :
    ∃ σ : L →ₐ[k] U, let s := σ (paramIn k t L)
      s ∈ Ioo a b ∧ s ≠ t ∧ s ∉ S ∧ Transcendental (adjoin k S) s := by
  have := countable_adjoin k hS
  obtain ⟨s, hsi, hst, hsS, htr, σ, hσ⟩ := exists_secondSnapshot ht L.val (adjoin k S) hI hS
  exact ⟨σ, by simpa only [paramIn, hσ] using And.intro hsi ⟨hst, hsS, htr⟩⟩

/-- Take the *entire original function field* as the forbidden coefficient field. -/
theorem exists_snapshot_over_self (ht : Transcendental k t) (L : IntermediateField k⟮t⟯ U)
    [FiniteDimensional k⟮t⟯ L] {a b : U} (hI : t ∈ Ioo a b) :
    ∃ σ : L →ₐ[k] U, let s := σ (paramIn k t L)
      s ∈ Ioo a b ∧ Transcendental L s := by
  have := countable_adjoin k (countable_singleton t)
  have := countable_algebraic_extension k⟮t⟯ (U := L)
  obtain ⟨s, hsi, _, _, htr, σ, hσ⟩ := exists_secondSnapshot ht L.val L hI countable_empty
  exact ⟨σ, by simpa only [paramIn, hσ] using And.intro hsi htr⟩

/-- A countable forbidden field and a countable exclusion set, with `L` itself given over `k`.
The returned map's domain and the element `⟨t, htL⟩` use the original presentation of `L`. -/
theorem exists_snapshot_intermediate_avoiding (L : IntermediateField k U) (ht : Transcendental k t)
    (htL : t ∈ L) [FiniteDimensional k⟮t⟯ (IntermediateField.extendScalars (adjoin_simple_le_iff.mpr htL))]
    (F : Type*) [Field F] [Algebra F U] [Countable F] {S : Set U} (hS : S.Countable)
    {a b : U} (hI : t ∈ Ioo a b) :
    ∃ σ : L →ₐ[k] U, let s := σ ⟨t, htL⟩
      s ∈ Ioo a b ∧ s ≠ t ∧ s ∉ S ∧ Transcendental F s := by
  let E := IntermediateField.extendScalars (adjoin_simple_le_iff.mpr htL)
  obtain ⟨s, hsi, hst, hsS, htr, σ, hσ⟩ := exists_secondSnapshot ht E.val F hI hS
  change σ (⟨t, htL⟩ : L) = s at hσ
  subst s
  exact ⟨σ, hsi, hst, hsS, htr⟩

/-- Convenience spelling when the initial `L` is given over `k` rather than over `k(t)`.
`IntermediateField.extendScalars` merely regards the same subfield as containing the intermediate base `k(t)`. -/
theorem exists_snapshot_intermediate (L : IntermediateField k U) (ht : Transcendental k t)
    (htL : t ∈ L) [FiniteDimensional k⟮t⟯ (IntermediateField.extendScalars (adjoin_simple_le_iff.mpr htL))]
    {a b : U} (hI : t ∈ Ioo a b) :
    ∃ σ : L →ₐ[k] U, σ ⟨t, htL⟩ ∈ Ioo a b ∧ Transcendental L (σ ⟨t, htL⟩) :=
  exists_snapshot_over_self ht (IntermediateField.extendScalars (adjoin_simple_le_iff.mpr htL)) hI

end Subfields
end Erdos104.Snapshot
