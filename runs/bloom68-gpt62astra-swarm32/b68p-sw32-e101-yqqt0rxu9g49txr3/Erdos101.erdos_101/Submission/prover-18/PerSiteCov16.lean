import Submission.FlexCollapse18
import Submission.Scratch.PairCross20
import Submission.FW16Kernel

/-!
# From a fixed-site *identified* all-crossing law to the FW16 unary hypothesis
-/

open MeasureTheory ProbabilityTheory Filter Function
open scoped ProbabilityTheory
open Erdos101.FlexCollapse Erdos101.PairCross E101FourWebMollify
noncomputable section
namespace FW16.PerSiteCov

variable {ι X Y Ω : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

def sharedScores (Λ : Measure (X × Y)) (P : Measure Ω)
    (A : X → ι → ℝ) (B : Y → ι → ℝ) (C : Ω → ι → ℝ) : Measure ((X × Y) × ℝ × ℝ) :=
  (Λ.prod P).map (fun p ↦ (p.1, score (A p.1.1) C p.2, score (B p.1.2) C p.2))


variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

abbrev atSite {T W : Type*} [MeasurableSpace T] [MeasurableSpace W]
    (κ : Kernel (T × ℝ) W) (m : T → ℝ) (hm : Measurable m) (z : FW16.E) : Kernel T W :=
  κ.comap (fun a ↦ (a,offset (m a) z)) (by unfold offset; fun_prop)

theorem map_crossKernel_scores (μ : Measure X) (η : Measure Y) [SFinite μ] [SFinite η]
    (m : X → ℝ) (n : Y → ℝ) (hm : Measurable m) (hn : Measurable n)
    [IsFiniteMeasure (jacLaw μ η m n)] (κ : Kernel (X × ℝ) U) (κ' : Kernel (Y × ℝ) V)
    [IsMarkovKernel κ] [IsMarkovKernel κ'] (z : FW16.E)
    {w : U → ℝ} {w' : V → ℝ} (hw : Measurable w) (hw' : Measurable w') :
    ((crossKernel μ η m n hm hn κ κ') z).map (Prod.map id (Prod.map w w')) =
      (jacLaw μ η m n) ⊗ₘ (((atSite κ m hm z).map w).parallelComp ((atSite κ' n hn z).map w')) := by
  rw [crossKernel_apply, ← Measure.compProd_map (hw.prodMap hw')]
  congr 1
  ext1 p
  simp only [Kernel.map_apply _ (hw.prodMap hw'), Kernel.parallelComp_apply, Kernel.map_apply _ hw,
    Kernel.map_apply _ hw', Measure.map_prod_map _ _ hw hw']


variable {T G : Type*} [MeasurableSpace T] [AddCommGroup G] [Module ℝ G]

def coeffForm (q : G →ₗ[ℝ] (ι → ℝ)) (d : ι → ℝ) : G →ₗ[ℝ] ℝ where
  toFun x := ∑ i, q x i * d i
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_assoc]





end FW16.PerSiteCov
