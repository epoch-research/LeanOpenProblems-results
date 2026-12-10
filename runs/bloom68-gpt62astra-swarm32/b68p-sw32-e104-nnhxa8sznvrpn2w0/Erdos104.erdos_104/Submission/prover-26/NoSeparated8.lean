import Submission.SupportedSampling104
import Submission.CommonThirdSupport8
import Submission.UnaryChange19
import Submission.NoAbelIO15

/-! # Refuting a separated differential relation on the actual supported collision

Complex conjugation is applied on representatives of the same stage and record
ultrapowers. In particular, no extension of complex conjugation to a chosen
algebraic closure, or compatibility of a separate field embedding, is assumed. -/

noncomputable section
namespace Erdos104.ESCapture.CircleThird
open Filter CircleCollisions8 ScalarProjection8 SamplerPolynomial8 SupportedSampling SampledMark8
open UnaryChange19 Section ComplexConjugate
open scoped IntermediateField

variable {I J : Type*}

/-- Conjugation on the actual field of arrays modulo the ultrafilter. -/
def conjugate (U : Ultrafilter I) : FieldAt U ℂ ≃+* FieldAt U ℂ where
  toFun := Germ.map (starRingEnd ℂ)
  invFun := Germ.map (starRingEnd ℂ)
  left_inv x := Germ.inductionOn x fun f => Germ.coe_eq.mpr <| .of_forall fun i => Complex.conj_conj (f i)
  right_inv x := Germ.inductionOn x fun f => Germ.coe_eq.mpr <| .of_forall fun i => Complex.conj_conj (f i)
  map_add' x y := Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <| .of_forall fun i => map_add _ (f i) (g i)
  map_mul' x y := Germ.inductionOn₂ x y fun f g => Germ.coe_eq.mpr <| .of_forall fun i => map_mul _ (f i) (g i)

private theorem conj_pull {U : Ultrafilter I} {V : Ultrafilter J} {π : J → I} (h : Tendsto π V U) :
    (conjugate V).toRingHom.comp (pullHom π h) = (pullHom π h).comp (conjugate U).toRingHom := by
  ext x
  exact Germ.inductionOn x fun _ => rfl

private theorem conj_z {V : Ultrafilter J} (p : J → Pt) : (conjugate V) (zGerm V p) = wGerm V p :=
  Germ.coe_eq.mpr <| .of_forall fun i => (w_eq_conj_z (p i)).symm

private theorem conj_w {V : Ultrafilter J} (p : J → Pt) : (conjugate V) (wGerm V p) = zGerm V p :=
  Germ.coe_eq.mpr <| .of_forall fun i => by change conj (w (p i)) = z (p i); simp [w_eq_conj_z]

/-- A separated differential at the three actual scalar roles of either retained record
contradicts the field-only unit-circle no-Abel theorem. The latter is passed as a proof to
permit lightweight downstream compilation before loading the section/Taylor obstruction. -/
theorem noSeparated_role {W : I → Type*} {U : Ultrafilter I} {N : I → ℕ}
    (M : (i : I) → Marks (W i)) (s : (i : I) → Finset (W i × W i))
    (S : Sampler U N (fun i => ↥(s i))) (τ : I → ℝ)
    {F : I → Fin 3 → Poly} {D : ℕ} (R : Ready U N M F D τ s) (t : Fin 2) :
    letI := S.baseTop ℂ
    NoAbelLaw (FieldAt U ℂ) (FieldAt S.V ℂ) → ¬ Separated (FieldAt U ℂ) (roleScalar M s S τ t) := by
  let := S.baseTop ℂ
  let := charZero_germs U ℂ
  intro hNo hSep
  let k := FieldAt U ℂ
  let p := pt M Sigma.fst (pick s t)
  let Z := fun i => zGerm S.V (p i)
  let Y := fun i => wGerm S.V (p i)
  let c := center M Sigma.fst (pick s t)
  have he := pick_mem M s S R.subset t
  have Wt (i : Fin 3) : PrimaryAt U D τ (F · i) (roleScalar M s S τ t i) (Z i) (Y i) :=
    sampledRoles S.toStage R.cert i (he.mono fun _ hj => Finset.mem_image_of_mem _ hj)
  have hpz (i j : Fin 3) (hij : i ≠ j) : AlgebraicIndependent k ![Z i,Z j] :=
    encodedPair_independent M s S R.grow R.subset R.size t i j hij (fun _ => z) (fun _ => z)
      (.of_forall fun _ => z_injective.injOn) (.of_forall fun _ => z_injective.injOn)
  have hz (i : Fin 3) : Transcendental k (Z i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact (hpz i j hj.symm).transcendental 0
  have hx (i : Fin 3) : Transcendental k (roleScalar M s S τ t i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact (rolePair_independent M s S τ R.grow R.subset R.size R.separates t i j hj.symm).transcendental 0
  obtain ⟨a,halg,ha,hrel⟩ := hSep.change hx (fun i => (Wt i).lz.isAlgebraic_left (hz i))
  obtain ⟨hu,hinj,_⟩ := geometry he
  have hcen : Transcendental k (zGerm S.V c) := center_transcendental M s S R.grow R.subset
    (R.size.mono fun _ hi => hi 0) (fun _ => z) (.of_forall fun _ => z_injective.injOn) t
  exact hNo.test hcen Z Y a (hpz 0 1 (by decide)) hz hinj hu (fun i => (Wt i).zw.isAlgebraic (hz i))
    (conjugate U) (conjugate S.V) (conj_pull S.toStage) (fun i => conj_z (p i)) (fun i => conj_w (p i)) halg ha hrel

/-- The exact separated tuple after class sampling, with the two original scalar inputs and
one distinguished common-third germ. It is not necessary to identify the two marks. -/
theorem noSeparated {W : I → Type*} {U : Ultrafilter I} {N : I → ℕ}
    (M : (i : I) → Marks (W i)) (s : (i : I) → Finset (W i × W i))
    (S : Sampler U N (fun i => ↥(s i))) (τ : I → ℝ)
    {L : I → Type*} (lab : (i : I) → ↥(s i) → L i)
    {F : I → Fin 3 → Poly} {D : ℕ} (R : Ready U N M F D τ s) (t : Fin 2) :
    letI := S.baseTop ℂ
    NoAbelLaw (FieldAt U ℂ) (FieldAt S.V ℂ) → ¬ Separated (FieldAt U ℂ)
      ![(array M s τ lab).z S (0,t), (array M s τ lab).z S (1,t), commonScalar M s S τ] := by
  let := S.baseTop ℂ
  have he : ![(array M s τ lab).z S (0,t), (array M s τ lab).z S (1,t), commonScalar M s S τ] =
      roleScalar M s S τ t := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (wire_third_eq M s S R.subset (fun i p => (ell (τ i) p : ℂ)) t).symm
  rw [he]
  exact noSeparated_role M s S τ R t

end Erdos104.ESCapture.CircleThird
