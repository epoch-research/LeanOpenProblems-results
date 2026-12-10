import Submission.GraphLaw24
import Submission.AlgExtend24
import Submission.LiveRep10
import Submission.Bridge8

/-! # From projected color coordinates to a Lebesgue-measurable coloring -/
namespace HN
noncomputable section
open MeasureTheory SimpleGraph
open scoped ComplexConjugate

private theorem normA24 (a : AE24.Algs) : (‖(a:ℂ)‖:ℂ) ∈ algebraicClosure ℚ ℂ := by
  change IsIntegral ℚ (‖(a:ℂ)‖:ℂ)
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [←Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  exact (show IsIntegral ℚ (a:ℂ) from a.property).mul <|
    IsIntegral.map (Complex.conjAe.restrictScalars ℚ).toAlgHom (show IsIntegral ℚ (a:ℂ) from a.property)

/-- Here `central` is the Hilbert-space continuous-part synthesis; its only input
is the actual probability law on proper colorings constructed from `hχ`. -/
theorem ae_coloring_of_chromatic_le_of_partition
    (hχ : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ 5)
    (central : ∀ (μ : ProbabilityMeasure (Live AE24.Algs 5))
      (D : ColorLawData AE24.Algs 5 (μ:Measure (Live AE24.Algs 5))),
      ∃ g : Fin 5 → Lp ℝ 2 (μ:Measure (Live AE24.Algs 5)),
        (∀ i, ContinuousAt (fun z : AE24.Algs ↦ D.T z (g i)) 0) ∧
        (∀ i z, 0 ≤ D.T z (g i)) ∧
        (∀ z, (∑ i, D.T z (g i)) = Lp.const 2 (μ : Measure (Live AE24.Algs 5)) (1:ℝ)) ∧
        (∀ u : AE24.Algs, ‖u‖=1 → ∀ i, inner ℝ (g i) (D.T u (g i))=0)) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ v:ℂ, ‖v‖=1 → ∀ᵐ z ∂volume, c z ≠ c (z+v) := by
  haveI : Nonempty (Live AE24.Algs 5) := live_of_plane_chromatic_le hχ _
  obtain ⟨μ, ⟨D⟩⟩ := Live.exists_colorLawData (A:=AE24.Algs) (k:=5)
  obtain ⟨g,hc,hn,hs,he⟩ := central μ D
  obtain ⟨f,hf,hfn,hfs,hfe⟩ := AE24.extend_parts D.T D.T_add g (Lp.const 2 (μ : Measure (Live AE24.Algs 5)) 1) hc hn hs he
  exact ae_coloring_of_L2_partition (μ:Measure (Live AE24.Algs 5))
    (fun d : {a : AE24.Algs // ‖a‖=1} ↦ (d.val:ℂ)) (AE24.dense_alg_unit normA24)
    f hf hfn hfs hfe
end
end HN
