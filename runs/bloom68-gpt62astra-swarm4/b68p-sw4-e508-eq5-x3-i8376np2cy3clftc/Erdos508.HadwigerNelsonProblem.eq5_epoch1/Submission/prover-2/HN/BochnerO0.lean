import Submission.HN.O0
import Submission.HN.BochnerCyclic

/-! # The O0 root-indicator spectral laws
Construct the Koopman translations of the invariant coloring law, verify the
representation identities including adjoints, and apply the scalar spectral theorem.
-/
open MeasureTheory
noncomputable section
namespace HNFormal.O0
variable {k : ℕ} {ν : Measure (Coloring k)}

/-- The Koopman isometry for a site translation, acting on the actual coloring Hilbert space. -/
def shiftIsometry (h : InvariantProperLaw ν) (a : K) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ (translate a) (h.translation a)

/-- The same operator in the C⋆-algebra of bounded Hilbert operators. -/
abbrev shiftOp (h : InvariantProperLaw ν) (a : K) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (shiftIsometry h a).toContinuousLinearMap

private lemma translate_zero_eq : translate (k := k) 0 = id := by ext d x; simp [translate]
private lemma translate_add_eq (a b : K) : translate (k := k) (a+b) = translate b ∘ translate a := by
  ext d x; simp [translate, add_comm, add_left_comm]

lemma shiftOp_zero (h : InvariantProperLaw ν) : shiftOp h 0 = 1 := by
  ext1 f
  change Lp.compMeasurePreserving (translate 0) (h.translation 0) f = f
  have eq (g : Coloring k → Coloring k) (hg : MeasurePreserving g ν ν) (eg : g = id) :
      Lp.compMeasurePreserving g hg f = f := by subst g; exact Lp.compMeasurePreserving_id_apply _
  exact eq _ _ translate_zero_eq

lemma shiftOp_add (h : InvariantProperLaw ν) (a b : K) : shiftOp h (a+b) = shiftOp h a * shiftOp h b := by
  ext1 f
  change Lp.compMeasurePreserving (translate (a+b)) (h.translation _) f = _
  have eq (g : Coloring k → Coloring k) (hg : MeasurePreserving g ν ν) (eg : g = translate b ∘ translate a) :
      Lp.compMeasurePreserving g hg f = (shiftOp h a * shiftOp h b) f := by
    subst g; exact Lp.compMeasurePreserving_comp_apply f (h.translation b) (h.translation a)
  exact eq _ _ (translate_add_eq a b)

lemma shiftOp_star (h : InvariantProperLaw ν) (a : K) : star (shiftOp h a) = shiftOp h (-a) := by
  have h1 : star (shiftOp h a) * shiftOp h a = 1 := (shiftIsometry h a).adjoint_comp_self
  have h2 : shiftOp h a * shiftOp h (-a) = 1 := by rw [← shiftOp_add, add_neg_cancel, shiftOp_zero]
  calc star (shiftOp h a) = star (shiftOp h a) * (shiftOp h a * shiftOp h (-a)) := by rw [h2, mul_one]
       _ = _ := by rw [← mul_assoc, h1, one_mul]

lemma shiftOp_siteVector [IsFiniteMeasure ν] (h : InvariantProperLaw ν) (i : Fin k) (a x : K) :
    shiftOp h a (siteVector ℂ ν i x) = siteVector ℂ ν i (x+a) := siteVector_translate _ _ h i a x

lemma shiftOp_rootCoeff [IsFiniteMeasure ν] (h : InvariantProperLaw ν) (i : Fin k) (a : K) :
    inner ℂ (siteVector ℂ ν i 0) (shiftOp h a (siteVector ℂ ν i 0)) = (rootCoeff ν i a : ℂ) := by
  rw [shiftOp_siteVector, zero_add, inner_siteVector ℂ ν h, sub_zero]
  rfl

/-- O4a for each actual root indicator of the O0 law: finite spectral measure on
precisely the O3 dual, with rotation invariance and the O0 two-point probabilities. -/
theorem root_spectralMeasure [IsFiniteMeasure ν] (h : InvariantProperLaw ν) (i : Fin k) :
    ∃ μ : Measure (Bochner.Dual K), IsFiniteMeasure μ ∧
      (∀ a, ∫ w, Bochner.phase a w ∂μ = (rootCoeff ν i a : ℂ)) ∧
      (∀ u : K, ‖(u : ℂ)‖ = 1 → μ.map (Bochner.rotate u) = μ) := by
  obtain ⟨μ, hμ, he, hi⟩ := Bochner.exists_radial_spectralMeasure (shiftOp h) (shiftOp_zero h)
    (shiftOp_add h) (shiftOp_star h) (siteVector ℂ ν i 0) (by
      intro a b hab
      rw [shiftOp_rootCoeff, shiftOp_rootCoeff, h.rootCoeff_radial i hab])
  exact ⟨μ, hμ, fun a ↦ (he a).trans (shiftOp_rootCoeff h i a), hi⟩

/-- The full scalar cyclic realization in the original `L²` of colorings. This
version sends each spectral phase to the *actual site indicator* (not an
abstract family of vectors with the same Gram kernel). -/
theorem root_cyclic_spectralMeasure [IsFiniteMeasure ν] (h : InvariantProperLaw ν) (i : Fin k) :
    ∃ (μ : Measure (Bochner.Dual K)) (_ : IsFiniteMeasure μ),
      (∀ a, ∫ w, Bochner.phase a w ∂μ = (rootCoeff ν i a : ℂ)) ∧
      (∀ u : K, ‖(u : ℂ)‖ = 1 → μ.map (Bochner.rotate u) = μ) ∧
      ∃ V : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν, ∀ a, V (Bochner.phaseLp 2 μ a) = siteVector ℂ ν i a := by
  obtain ⟨μ, hμ, he, hi⟩ := root_spectralMeasure h i
  obtain ⟨V, hV⟩ := Bochner.exists_cyclicIsometry μ (shiftOp h) (shiftOp_add h) (shiftOp_star h)
    (siteVector ℂ ν i 0) (fun a ↦ (he a).trans (shiftOp_rootCoeff h i a).symm)
  exact ⟨μ, hμ, he, hi, V, fun a ↦ by rw [hV, shiftOp_siteVector, zero_add]⟩

end HNFormal.O0
