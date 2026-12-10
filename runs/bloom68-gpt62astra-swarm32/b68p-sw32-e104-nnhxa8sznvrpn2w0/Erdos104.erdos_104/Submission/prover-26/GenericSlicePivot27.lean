import Mathlib
import Submission.GenericSliceInduct27

/-! # Movement on the generic line slice

A new independent slope gives a projection of two algebraically independent
parameters onto one parameter. Adjoining the slope and the intercept as
constants does not turn any of the previously transcendental elements into an
algebraic element. -/

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate
namespace Erdos104.GenericSlice27

section TwoPoint
variable {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

private lemma bivar_relation {l y : E} (hl : Transcendental K l) (hy : IsAlgebraic K⟮l⟯ y) :
    ∃ p : K[X][Y], p ≠ 0 ∧ p.eval₂ (aeval l).toRingHom y = 0 := by
  obtain ⟨q,hq,hqy⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp hy
  let e := Polynomial.Bivariate.Transcendental.algEquivAdjoin hl
  obtain ⟨p,rfl⟩ := e.surjective q
  refine ⟨p,fun h ↦ hq (h ▸ e.map_zero), ?_⟩
  change (aeval y) (mapAlgHom (aeval (⟨l, Algebra.self_mem_adjoin_singleton K l⟩ : Algebra.adjoin K {l})) p) = 0 at hqy
  rw [aeval_def] at hqy
  change (map _ p).eval₂ _ _ = 0 at hqy
  rw [eval₂_map] at hqy
  convert hqy using 2
  ext a
  · simp
  · simp

private lemma specialize_line {s t : F} {l : E} (hl : Transcendental F l) {p : K[X][Y]}
    (hp : p.eval₂ (aeval l).toRingHom ((algebraMap F E s) - l * algebraMap F E t) = 0)
    (c : K) :
    (aeval (s - algebraMap K F c * t)) (p.map (evalRingHom c)) = 0 := by
  let φ := mapRingHom (algebraMap K F)
  let H : F[X] := p.eval₂ φ (C s - X * C t)
  have hcomp : ((aeval l : F[X] →ₐ[F] E).toRingHom.comp φ) = (aeval l : K[X] →ₐ[K] E).toRingHom := by
    ext <;> simp [φ, IsScalarTower.algebraMap_apply K F E]
  have hH : H = 0 := by
    apply (transcendental_iff_injective.mp hl)
    dsimp [H]
    change (aeval l : F[X] →ₐ[F] E).toRingHom (p.eval₂ φ _) = _
    rw [hom_eval₂]
    rw [hcomp]
    simpa only [map_sub, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X, map_zero] using hp
  have he := congrArg (eval (algebraMap K F c)) hH
  rw [eval_zero] at he
  change (evalRingHom (algebraMap K F c)) (p.eval₂ φ _) = (0:F) at he
  rw [hom_eval₂] at he
  rw [aeval_def, eval₂_map]
  convert he using 2
  · ext a <;> simp [φ]
  · simp; ring

/-- If the generic intercept is algebraic over `K(l)`, both endpoint coefficients
are algebraic over `K`. Specialize the same line relation at two values in `K`. -/
theorem endpoints_algebraic [Infinite K] {s t : F} {l : E} (hl : Transcendental F l)
    (hy : IsAlgebraic K⟮l⟯ (algebraMap F E s - l * algebraMap F E t)) :
    IsAlgebraic K s ∧ IsAlgebraic K t := by
  classical
  have hlK : Transcendental K l := hl.restrictScalars (algebraMap K F).injective
  obtain ⟨p, hp, hpy⟩ := bivar_relation hlK hy
  let bad := {c : K | p.leadingCoeff.IsRoot c}
  have hb : bad.Finite := finite_setOfPred_isRoot (leadingCoeff_ne_zero.mpr hp)
  obtain ⟨c,hc⟩ := hb.exists_notMem
  obtain ⟨d,hd⟩ := (hb.insert c).exists_notMem
  have htarg (v : K) (hv : v ∉ bad) : IsAlgebraic K (s - algebraMap K F v * t) := by
    refine ⟨p.map (evalRingHom v), ?_, specialize_line hl hpy v⟩
    intro h
    apply hv
    change p.leadingCoeff.eval v = 0
    have := congrArg (fun u : K[X] ↦ u.coeff p.natDegree) h
    change (evalRingHom v) (p.coeff p.natDegree) = 0
    simpa only [coeff_map, coeff_zero] using this
  have hca := htarg c hc
  have hda := htarg d (fun h ↦ hd (Set.mem_insert_of_mem _ h))
  have hdc : d ≠ c := fun h ↦ hd (Set.mem_insert_iff.mpr (Or.inl h))
  have hmul : IsAlgebraic K (algebraMap K F (d-c) * t) := by
    rw [show algebraMap K F (d-c) * t = (s - algebraMap K F c * t) - (s - algebraMap K F d * t) by rw [map_sub]; ring]
    exact hca.sub hda
  have hdc' : algebraMap K F (d-c) ≠ 0 := (_root_.map_ne_zero (algebraMap K F)).mpr (sub_ne_zero.mpr hdc)
  have hta : IsAlgebraic K t := by
    simpa only [inv_mul_cancel_left₀ hdc' t] using (isAlgebraic_algebraMap (A := F) (d-c)).inv.mul hmul
  refine ⟨?_,hta⟩
  simpa using hca.add ((isAlgebraic_algebraMap (A := F) c).mul hta)

end TwoPoint

section Exchange
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private lemma algebraic_swap {x y : E} (hy : Transcendental K y)
    (hyx : IsAlgebraic K⟮x⟯ y) : IsAlgebraic K⟮y⟯ x := by
  by_cases hx : IsAlgebraic K x
  · exact hx.extendScalars (algebraMap K K⟮y⟯).injective
  apply IntermediateField.isAlgebraic_adjoin_iff.mpr
  simpa using IsAlgebraic.adjoin_singleton (B := E) hx hy
    (IntermediateField.isAlgebraic_adjoin_iff.mp hyx)

private lemma not_both_algebraic {s t x : E} (ht : Transcendental K t)
    (hs : Transcendental K⟮t⟯ s) (htx : IsAlgebraic K⟮x⟯ t) : Transcendental K⟮x⟯ s := by
  intro hsx
  let T := K⟮t⟯
  have hxt := algebraic_swap ht htx
  let : Algebra.IsAlgebraic T T⟮x⟯ := (isAlgebraic_adjoin_iff_isAlgebraic ..).mpr <|
    fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hxt
  have hsxt : IsAlgebraic T⟮x⟯ s := by
    change IsAlgebraic ((T⟮x⟯).restrictScalars K) s
    rw [adjoin_simple_adjoin_simple]
    exact IsAlgebraic.tower_top_of_subalgebra_le (A := K⟮x⟯.toSubalgebra)
      (B := (adjoin K {t,x}).toSubalgebra) (adjoin.mono K _ _ (by simp)) hsx
  let : FaithfulSMul T T⟮x⟯ := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap T T⟮x⟯).injective
  exact hs ((Algebra.IsAlgebraic.isAlgebraic_iff T T⟮x⟯).mpr hsxt)

theorem transcendental_generic_intercept [Infinite K] {G : IntermediateField K E}
    {t s l x : E} (htG : t ∈ G) (hsG : s ∈ G) (hxG : x ∈ G)
    (ht : Transcendental K t) (hs : Transcendental K⟮t⟯ s) (hl : Transcendental G l)
    (hx : Transcendental K x) : Transcendental (adjoin K {l, s - l*t}) x := by
  let Kx := K⟮x⟯
  have hle : Kx ≤ G := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxG)
  let G' : IntermediateField Kx E := extendScalars hle
  let algKG : Algebra Kx G' := G'.algebra
  let algGE : Algebra G' E := G'.instAlgebraSubtypeMem
  let tower : IsScalarTower Kx G' E := isScalarTower_mid' G'
  have hlx : Transcendental Kx l := mt (IsAlgebraic.tower_top_of_subalgebra_le
    (A := Kx.toSubalgebra) (B := G.toSubalgebra) hle) hl
  have hxl : Transcendental K⟮l⟯ x := mt (algebraic_swap hx) hlx
  intro H
  let y := s - l*t
  have h1 : IsAlgebraic K⟮l⟯⟮y⟯ x := by
    change IsAlgebraic ((K⟮l⟯⟮y⟯).restrictScalars K) x
    rwa [adjoin_simple_adjoin_simple]
  have h2 : IsAlgebraic Kx⟮l⟯ y := by
    change IsAlgebraic ((K⟮x⟯⟮l⟯).restrictScalars K) y
    rw [adjoin_simple_comm]
    change IsAlgebraic K⟮l⟯⟮x⟯ y
    exact algebraic_swap (K := K⟮l⟯) (x := y) (y := x) hxl h1
  let s' : G' := ⟨s, hsG⟩
  let t' : G' := ⟨t, htG⟩
  let infty : Infinite Kx := Infinite.of_injective _ (algebraMap K Kx).injective
  have ⟨hsalg,htalg⟩ := @endpoints_algebraic Kx G' E _ _ _ algKG algGE _ tower infty s' t' l
    hl h2
  exact not_both_algebraic ht hs
    ((IntermediateField.isAlgebraic_iff (S := G')).mp htalg)
    ((IntermediateField.isAlgebraic_iff (S := G')).mp hsalg)

end Exchange

theorem pivotMovement (E : Type*) [Field E] [CharZero E] : PivotMovement E := by
  intro k G hkG _ t s l htG hsG ht hs hl x hxG hx
  let G' := extendScalars hkG
  exact transcendental_generic_intercept (G := G') htG hsG hxG ht hs hl hx

end Erdos104.GenericSlice27
