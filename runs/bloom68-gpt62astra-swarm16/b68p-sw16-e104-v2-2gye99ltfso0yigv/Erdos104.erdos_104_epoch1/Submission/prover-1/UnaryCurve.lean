import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.RingTheory.Polynomial.GaussLemma
set_option autoImplicit false
namespace Erdos104.UnaryCurve
open Polynomial
open scoped IntermediateField
variable {k : Type*} [Field k]
noncomputable abbrev genericPoly (f : k[X][X]) : (RatFunc k)[X] :=
  f.map (algebraMap k[X] (RatFunc k))
theorem irreducible_genericPoly {f : k[X][X]} (hf : Irreducible f) (hd : 0 < f.natDegree) :
    Irreducible (genericPoly f) :=
  (hf.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map.mp hf
theorem genericFact {f : k[X][X]} (hf : Irreducible f) (hd : 0 < f.natDegree) :
    Fact (Irreducible (genericPoly f)) := ⟨irreducible_genericPoly hf hd⟩
abbrev A (f : k[X][X]) := AdjoinRoot (genericPoly f)
noncomputable def u (f : k[X][X]) : A f := algebraMap (RatFunc k) (A f) RatFunc.X
noncomputable def v (f : k[X][X]) : A f := AdjoinRoot.root (genericPoly f)
def OnCurve {L : Type*} [CommRing L] [Algebra k L] (f : k[X][X]) (z w : L) : Prop :=
  f.eval₂ (aeval z).toRingHom w = 0
private theorem eval₂_genericPoly {L : Type*} [CommRing L] [Algebra k L]
    (f : k[X][X]) (i : RatFunc k →ₐ[k] L) (w : L) :
    (genericPoly f).eval₂ (i : RatFunc k →+* L) w = f.eval₂ (aeval (i RatFunc.X)).toRingHom w := by
  rw [genericPoly, eval₂_map]
  congr 1
  apply RingHom.ext
  intro p
  exact (aeval_algHom_apply i RatFunc.X p).symm ▸
    congrArg i (RatFunc.aeval_X_left_eq_algebraMap p).symm
theorem onCurve_generic (f : k[X][X]) : OnCurve f (u f) (v f) := by
  change f.eval₂ (aeval (AdjoinRoot.ofAlgHom k (genericPoly f) RatFunc.X)).toRingHom (v f) = 0
  rw [← eval₂_genericPoly]
  exact AdjoinRoot.eval₂_root _
section Field
variable (f : k[X][X]) [Fact (Irreducible (genericPoly f))]
instance charZero_A [CharZero k] : CharZero (A f) := Algebra.charZero_of_charZero k (A f)
theorem transcendental_u : Transcendental k (u f) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc k) (A f)).injective).2
    RatFunc.transcendental_X
theorem base_fieldRange : (AdjoinRoot.ofAlgHom k (genericPoly f)).fieldRange = k⟮u f⟯ := by
  rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
    Set.image_singleton]
  rfl
instance finiteDimensional_ratFunc : FiniteDimensional (RatFunc k) (A f) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (genericPoly f)).ne_zero).finite
instance finiteDimensional_adjoin_u : FiniteDimensional k⟮u f⟯ (A f) := by
  rw [← base_fieldRange]
  exact Module.Finite.of_equiv_equiv
    (AdjoinRoot.ofAlgHom k (genericPoly f)).equivFieldRange.toRingEquiv (RingEquiv.refl (A f)) rfl
theorem finrank_adjoin_u : Module.finrank k⟮u f⟯ (A f) = f.natDegree := by
  rw [← base_fieldRange, ← Algebra.finrank_eq_of_equiv_equiv
    (AdjoinRoot.ofAlgHom k (genericPoly f)).equivFieldRange.toRingEquiv (RingEquiv.refl (A f)) rfl]
  exact (finrank_quotient_span_eq_natDegree (f := genericPoly f)).trans
    (natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k) f)
theorem adjoin_uv_eq_top : k⟮u f, v f⟯ = ⊤ := by
  let E := k⟮u f, v f⟯
  have hbase : (AdjoinRoot.ofAlgHom k (genericPoly f)).fieldRange ≤ E := by
    rw [base_fieldRange]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin k _ (by simp)))
  have hv : v f ∈ E := IntermediateField.subset_adjoin k _ (by simp)
  change E = ⊤
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using E.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    exact E.mul_mem (hbase ⟨a, rfl⟩) (pow_mem hv n)
end Field
section Placement
variable {L : Type*} [Field L] [Algebra k L] (f : k[X][X]) {z w : L}
private noncomputable def parameterMap (hz : Transcendental k z) : RatFunc k →ₐ[k] L :=
  k⟮z⟯.val.comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom
private theorem parameterMap_X (hz : Transcendental k z) : parameterMap hz RatFunc.X = z :=
  RatFunc.algEquivOfTranscendental_X z hz
noncomputable def place (hz : Transcendental k z) (h : OnCurve f z w) : A f →ₐ[k] L :=
  AdjoinRoot.liftAlgHom (genericPoly f) (parameterMap hz) w (by
    rw [eval₂_genericPoly, parameterMap_X]
    exact h)
@[simp] theorem place_u (hz : Transcendental k z) (h : OnCurve f z w) :
    place f hz h (u f) = z := by
  change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.of _ RatFunc.X) = z
  rw [AdjoinRoot.liftAlgHom_of, parameterMap_X]
@[simp] theorem place_v (hz : Transcendental k z) (h : OnCurve f z w) :
    place f hz h (v f) = w := AdjoinRoot.liftAlgHom_root ..
theorem place_mk (hz : Transcendental k z) (h : OnCurve f z w) (g : k[X][X]) :
    place f hz h (AdjoinRoot.mk (genericPoly f) (genericPoly g)) =
      g.eval₂ (aeval z).toRingHom w := by
  unfold place
  rw [AdjoinRoot.liftAlgHom_mk, eval₂_genericPoly, parameterMap_X]
theorem onCurve_iff_dvd (hf : Irreducible f) (hd : 0 < f.natDegree) (hz : Transcendental k z)
    (h : OnCurve f z w) (g : k[X][X]) : OnCurve g z w ↔ f ∣ g := by
  have := genericFact hf hd
  rw [OnCurve, ← place_mk f hz h, map_eq_zero, AdjoinRoot.mk_eq_zero]
  exact ((hf.isPrimitive hd.ne').dvd_iff_fraction_map_dvd_fraction_map (RatFunc k)).symm
variable [Fact (Irreducible (genericPoly f))]
theorem place_fieldRange (hz : Transcendental k z) (h : OnCurve f z w) :
    (place f hz h).fieldRange = k⟮z, w⟯ := by
  rw [AlgHom.fieldRange_eq_map, ← adjoin_uv_eq_top f, IntermediateField.adjoin_map]
  simp only [Set.image_insert_eq, Set.image_singleton, place_u, place_v]
noncomputable def equivAdjoin (hz : Transcendental k z) (h : OnCurve f z w) :
    A f ≃ₐ[k] k⟮z, w⟯ :=
  (place f hz h).equivFieldRange.trans (IntermediateField.equivOfEq (place_fieldRange f hz h))
end Placement
section Specialization
variable {L : Type*} [Field L] [Algebra k L]
noncomputable abbrev specialize (f : k[X][X]) (z : L) : L[X] := f.map (aeval z).toRingHom
theorem specialize_ne_zero_of_isPrimitive {f : k[X][X]} (hp : f.IsPrimitive) (z : L) :
    specialize f z ≠ 0 := by
  intro h
  have H := f.contentIdeal_map_eq_map_contentIdeal (aeval z).toRingHom
  rw [← specialize, h, contentIdeal_zero, (f.isPrimitive_iff_contentIdeal_eq_top).mp hp,
    Ideal.map_top] at H
  exact bot_ne_top H
private theorem specialize_gen_map (f : k[X][X]) (z : L) :
    (specialize f (IntermediateField.AdjoinSimple.gen k z)).map (algebraMap k⟮z⟯ L) =
      specialize f z := by
  simp only [specialize, map_map]
  congr 1
  apply RingHom.ext
  exact fun p ↦ (aeval_algHom_apply k⟮z⟯.val (IntermediateField.AdjoinSimple.gen k z) p).symm
theorem isAlgebraic_of_specialize_ne_zero {f : k[X][X]} {z w : L} (hne : specialize f z ≠ 0)
    (h : OnCurve f z w) : IsAlgebraic k⟮z⟯ w := by
  refine ⟨specialize f (IntermediateField.AdjoinSimple.gen k z), ?_, ?_⟩
  · intro hp
    exact hne (by rw [← specialize_gen_map f z, hp, Polynomial.map_zero])
  · rw [← eval_map_algebraMap, specialize_gen_map, specialize, eval_map]
    exact h
theorem isAlgebraic_of_onCurve {f : k[X][X]} (hf : Irreducible f) (hd : 0 < f.natDegree)
    {z w : L} (h : OnCurve f z w) : IsAlgebraic k⟮z⟯ w :=
  isAlgebraic_of_specialize_ne_zero (specialize_ne_zero_of_isPrimitive (hf.isPrimitive hd.ne') z) h
theorem isAlgebraic_of_algebraic_abscissa {f : k[X][X]} (hf : Irreducible f)
    (hd : 0 < f.natDegree) {z w : L} (hz : IsAlgebraic k z) (h : OnCurve f z w) :
    IsAlgebraic k w := by
  have : Algebra.IsAlgebraic k k⟮z⟯ := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  exact (isAlgebraic_of_onCurve hf hd h).restrictScalars k
end Specialization
end Erdos104.UnaryCurve
