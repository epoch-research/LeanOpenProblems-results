import Submission.HN.ArchProjectCut

open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace HNFormal.ArchProject
open O0

/-- The inputs used from O1–O3, before specializing to the moment law. -/
structure BranchData (μ : Measure (Bochner.Dual K)) where
  residual : Set (Bochner.Dual K)
  meas : MeasurableSet residual
  phase : ℂ → Bochner.Dual K → ℂ
  measurable (z) : Measurable (phase z)
  bounded (z w) : ‖phase z w‖ ≤ 1
  continuous (w) : Continuous fun z ↦ phase z w
  agree (a : K) : phase a =ᵐ[μ.restrict residualᶜ] ⇑(Bochner.phase a)
  gram (a b : K) : (∫ w in residual, inner ℂ (Bochner.phase a w) (Bochner.phase b w) ∂μ) =
    if a=b then (μ.real residual : ℂ) else 0

namespace BranchData
variable {μ : Measure (Bochner.Dual K)} [IsFiniteMeasure μ] (P : BranchData μ)

lemma mem_phase (z : ℂ) : MemLp (P.phase z) 2 μ :=
  MemLp.of_bound (P.measurable z).aestronglyMeasurable 1 (ae_of_all _ (P.bounded z))

/-- The ordinary field in the spectral space is zero off the ordinary branch. -/
def ordinary (z : ℂ) : Lp ℂ 2 μ := cutLp μ P.meas.compl (P.phase z) (P.mem_phase z)

lemma continuous_ordinary : Continuous P.ordinary :=
  continuous_cutLp μ P.meas.compl P.phase P.mem_phase P.bounded P.continuous

private lemma mem_coord (a : K) : MemLp (Bochner.phase a) 2 μ :=
  MemLp.of_bound (Bochner.measurable_phase a).aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ (Circle.norm_coe (AddCircle.toCircle (w.val a))).le)

def residualVector (a : K) : Lp ℂ 2 μ := cutLp μ P.meas (Bochner.phase a) (mem_coord a)

lemma inner_residual (a b : K) : inner ℂ (P.residualVector a) (P.residualVector b) =
    if a=b then (μ.real P.residual : ℂ) else 0 := by
  simpa only [residualVector, inner_cutLp, inter_self] using P.gram a b

lemma inner_ordinary_residual (z : ℂ) (a : K) : inner ℂ (P.ordinary z) (P.residualVector a) = 0 := by
  simp [ordinary, residualVector, inner_cutLp]

lemma inner_residual_ordinary (a : K) (z : ℂ) : inner ℂ (P.residualVector a) (P.ordinary z) = 0 := by
  simp [ordinary, residualVector, inner_cutLp]

local instance : CompactSpace (Bochner.Dual K) := Bochner.dual_compact

lemma phaseLp_split (a : K) : Bochner.phaseLp 2 μ a = P.ordinary a + P.residualVector a := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (Bochner.phase a),
    Lp.coeFn_add (P.ordinary a) (P.residualVector a),
    cutLp_ae μ P.meas.compl (P.phase a) (P.mem_phase a),
    cutLp_ae μ P.meas (Bochner.phase a) (mem_coord a),
    (ae_restrict_iff' P.meas.compl).mp (P.agree a)] with w hc ha ho hr he
  rw [ha]
  change Bochner.phaseLp 2 μ a w = cutLp _ _ _ _ w + cutLp _ _ _ _ w
  rw [ho, hr, hc]
  by_cases hw : w ∈ P.residual
  · simp [hw]
  · simpa [hw] using (he hw).symm

/-- Away from the diagonal, the ordinary Gram coefficient equals the full coefficient. -/
lemma inner_ordinary_of_ne {a b : K} (hab : a ≠ b) :
    inner ℂ (P.ordinary a) (P.ordinary b) = inner ℂ (Bochner.phaseLp 2 μ a) (Bochner.phaseLp 2 μ b) := by
  simp only [P.phaseLp_split, inner_add_left, inner_add_right, P.inner_ordinary_residual,
    P.inner_residual_ordinary, P.inner_residual, if_neg hab, add_zero]

end BranchData
end HNFormal.ArchProject
