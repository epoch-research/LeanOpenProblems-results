import Submission.E101.Additive.TerminalLocal
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-! Select independent equations and complementary coordinates *from the
linear maps*. Unlike `local_model_of_pivots`, this promotion lemma requires
neither a preselected invertible minor nor a parameter slice as input. -/
noncomputable section
open Filter Set Topology LinearMap
namespace E101.Terminal.Pivot

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem local_of_tangent {f : E → F} {model : P → E} {p : P}
    {J : E →L[ℝ] F} {M : P →L[ℝ] E} (hf : HasStrictFDerivAt f J (model p))
    (hm : HasStrictFDerivAt model M p) (ht : J.ker ≤ M.range)
    (sol : ∀ᶠ q in 𝓝 p, f (model q) = f (model p)) :
    ∀ᶠ x in 𝓝 (model p), f x = f (model p) → x ∈ range model := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K := J.ker
  let R := J.range
  obtain ⟨K',hK⟩ := K.exists_isCompl
  obtain ⟨R',hR⟩ := R.exists_isCompl
  let a := (K.projectionOnto K' hK).toContinuousLinearMap
  let b := (R.projectionOnto R' hR).toContinuousLinearMap
  have eqJ : (b.comp J).toLinearMap = J.toLinearMap.rangeRestrict := by
    ext x; exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hR (J.toLinearMap.rangeRestrict x))
  have hc : IsCompl a.ker (b.comp J).ker := by
    change IsCompl (K.projectionOnto K' hK).ker (b.comp J).toLinearMap.ker
    rw [Submodule.ker_projectionOnto hK,eqJ,ker_rangeRestrict]; exact hK.symm
  let D := (equivProdOfSurjectiveOfIsCompl a.toLinearMap (b.comp J).toLinearMap
    (Submodule.range_projectionOnto hK) (by rw [eqJ]; exact LinearMap.range_rangeRestrict _) hc).toContinuousLinearEquiv
  have onto : (a.comp M).range = ⊤ := by
    apply range_eq_top.mpr; intro k
    obtain ⟨q,hq⟩ := ht k.property; use q
    change M q = k at hq; change a (M q) = k; rw [hq]; exact Submodule.projectionOnto_apply_left hK k
  have h := E101.Terminal.local_model_of_pivots model a (b ∘ f) p D
    (a.hasStrictFDerivAt.prodMk (b.hasStrictFDerivAt.comp _ hf)) _ (a.hasStrictFDerivAt.comp _ hm)
    onto a.continuous.continuousAt hm.continuousAt _ (sol.mono fun q e => congrArg b e)
  exact h.mono fun x hx eqn => hx (congrArg b eqn)

end E101.Terminal.Pivot
