import Submission.ClineTag
import Submission.GeomPort
namespace Erdos104.GeomPort
noncomputable section
open ClineFold
open scoped PowerSeries
private theorem independent_u : AlgebraicIndependent ℂ ![u 0,u 1] := by
  let j := IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 2) ℂ) T
  let k := IsScalarTower.toAlgHom ℂ T L
  have h := ((MvPolynomial.algebraicIndependent_X (Fin 2) ℂ).map' (f := j)
    (IsFractionRing.injective _ _)).map' (f := k) k.injective
  convert h using 1
  funext i; fin_cases i <;> rfl
theorem actualCline : ClineLaw := by
  intro gs gc i sg hg hsep t hs xs _hninj hn hh H hH
  let K := AlgebraicClosure (RatFunc ℂ)
  let a : K := algebraMap (RatFunc ℂ) K RatFunc.X
  have ha : Transcendental ℂ a :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc ℂ) K).injective).2 RatFunc.transcendental_X
  obtain ⟨S,hres,hvel,hker⟩ := series_of_tag gs i gc hg hsep (fun _ => α t) (fun _ => β t)
    hs a ha independent_u xs hn (fun j => (splitPoly_contact_iff _ _ _ _ (hn j)).2 (hh j))
  exact ⟨K,inferInstance,inferInstance,inferInstance,S,(hker H).2 hH,hres,(hvel i).2 rfl,
    fun j hj => not_ne_iff.mp (hj ∘ (hvel j).1)⟩
end
end Erdos104.GeomPort
