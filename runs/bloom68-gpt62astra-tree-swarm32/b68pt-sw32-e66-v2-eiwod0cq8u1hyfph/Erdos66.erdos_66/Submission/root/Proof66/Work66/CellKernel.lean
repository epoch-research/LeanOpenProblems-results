import Submission.Proof66.Work66.Categorical
import Submission.Proof66.Work66.ProbCell
import Submission.Proof66.Work66.PairExpect

/-! Independent, finite-valued cell statistics on disjoint sets of cell addresses.
The assumptions on a matrix of kernels are just scalar pointwise row and column bounds. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.unusedSectionVars false

namespace E66.Prob
open MeasureTheory ProbabilityTheory
open scoped BigOperators

section Finite
variable {I J : Type*} [Fintype I] [Fintype J]
variable {U : I → Type*} {V : J → Type*}
variable [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]
variable [∀ i, MeasurableSpace (U i)] [∀ j, MeasurableSpace (V j)]
variable [∀ i, MeasurableSingletonClass (U i)] [∀ j, MeasurableSingletonClass (V j)]
variable (P : ∀ i, Measure (U i)) [∀ i, IsProbabilityMeasure (P i)]
variable (Q : ∀ j, Measure (V j)) [∀ j, IsProbabilityMeasure (Q j)]
variable (F : (i : I) → (j : J) → U i → V j → ℝ)

/-- Aggregate contribution of row `i`, given the full configuration of columns `y`. -/
def rowSum (i : I) (z : U i) (y : ∀ j, V j) : ℝ := ∑ j, F i j z (y j)

/-- The mean contribution of column `j` when only its own state is given. -/
noncomputable def colMean (j : J) (y : V j) : ℝ := ∑ i, ∫ z, F i j z y ∂P i

/-- Total expected mass. -/
noncomputable def kernelMean : ℝ := ∑ j, ∫ y, colMean P F j y ∂Q j

private lemma row_indep (y : ∀ j, V j) :
    iIndepFun (fun i x ↦ rowSum F i (x i) y) (Measure.pi P) :=
  iIndepFun_pi (X := fun i z ↦ rowSum F i z y) (μ := P) (fun _ ↦ (measurable_of_finite _).aemeasurable)

private lemma col_indep : iIndepFun (fun j y ↦ colMean P F j (y j)) (Measure.pi Q) :=
  iIndepFun_pi (fun _ ↦ (measurable_of_finite _).aemeasurable)

private lemma decomp_mean (y : ∀ j, V j) :
    (∑ i, ∫ x, rowSum F i (x i) y ∂Measure.pi P) = ∑ j, colMean P F j (y j) := by
  trans ∑ i, ∫ x, rowSum F i x y ∂P i
  · exact Finset.sum_congr rfl fun i _ ↦
      integral_comp_eval (f := fun x ↦ rowSum F i x y) (measurable_of_finite _).aestronglyMeasurable
  · exact Erdos66.pair_cond_transpose P F y

private lemma total_mean : (∑ j, ∫ y, colMean P F j (y j) ∂Measure.pi Q) = kernelMean P Q F :=
  Finset.sum_congr rfl fun j _ ↦ integral_comp_eval (f := colMean P F j)
    (measurable_of_finite _).aestronglyMeasurable

/-- A concentration bound that requires only deterministic information about the kernel. -/
theorem kernel_upper {d b K M t s : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hr : ∀ i u y, 0 ≤ rowSum F i u y ∧ rowSum F i u y ≤ d)
    (hc : ∀ j v, 0 ≤ colMean P F j v ∧ colMean P F j v ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ((Measure.pi Q).prod (Measure.pi P)).real {yx | K ≤ ∑ i, rowSum F i (yx.2 i) yx.1} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * kernelMean P Q F) / b) +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  rw [← total_mean P Q]
  exact two_stage_upper (Measure.pi Q) (Measure.pi P) _ _ (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) (row_indep P F) (col_indep P Q F) hd hb
    (fun i v ↦ hr i (v.2 i) v.1) (fun j y ↦ hc j (y j)) ht hs (decomp_mean P F)

theorem kernel_lower {d b K M t s : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hr : ∀ i u y, 0 ≤ rowSum F i u y ∧ rowSum F i u y ≤ d)
    (hc : ∀ j v, 0 ≤ colMean P F j v ∧ colMean P F j v ≤ b) (ht : t ≤ 0) (hs : s ≤ 0) :
    ((Measure.pi Q).prod (Measure.pi P)).real {yx | ∑ i, rowSum F i (yx.2 i) yx.1 ≤ K} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * kernelMean P Q F) / b) +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  rw [← total_mean P Q]
  exact two_stage_lower (Measure.pi Q) (Measure.pi P) _ _ (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) (row_indep P F) (col_indep P Q F) hd hb
    (fun i v ↦ hr i (v.2 i) v.1) (fun j y ↦ hc j (y j)) ht hs (decomp_mean P F)

/-- One-exposure upper bound when the conditional mean is *deterministically* small. -/
theorem kernel_upper_det {d K M t : ℝ} (hd : 0 < d)
    (hr : ∀ i u y, 0 ≤ rowSum F i u y ∧ rowSum F i u y ≤ d)
    (hc : ∀ y : ∀ j, V j, ∑ j, colMean P F j (y j) ≤ M) (ht : 0 ≤ t) :
    ((Measure.pi Q).prod (Measure.pi P)).real {yx | K ≤ ∑ i, rowSum F i (yx.2 i) yx.1} ≤
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  simpa using cond_sum_upper (Measure.pi Q) (Measure.pi P) _ (fun _ ↦ measurable_of_finite _)
    (row_indep P F) hd (fun i v ↦ hr i (v.2 i) v.1) MeasurableSet.empty (K := K) ht
    (fun x _ ↦ (decomp_mean P F x).le.trans (hc x))
end Finite
section Global
open scoped E66
variable {κ I J : Type*} [Fintype I] [Fintype J]
variable (S : κ → Type*) [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
variable (p : κ → Set.Icc (0 : ℝ) 1) (l : I ↪ κ) (r : J ↪ κ)
variable (hd : Disjoint (Set.range l) (Set.range r))

/-- The probability weights on the selected cell addresses. -/
private noncomputable abbrev pm (k : κ) := E66.cellMeasure (S k) (p k)

include hd

/-- Projected events are evaluated as product probabilities. -/
theorem state_event_split (E : Set ((∀ j, Option (S (r j))) × (∀ i, Option (S (l i))))) :
    (E66.stateLaw S p).real ((fun ω ↦ ((fun j ↦ ω (r j)), (fun i ↦ ω (l i)))) ⁻¹' E) =
      ((Measure.pi (fun j ↦ pm S p (r j))).prod (Measure.pi (fun i ↦ pm S p (l i)))).real E := by
  have hP := E66.stateLaw_map_split S p r l hd.symm
  simp only [E66.stateLaw, Measure.infinitePi_eq_pi] at hP
  rw [measureReal_def, measureReal_def, ← hP, Measure.map_apply (by fun_prop) (Set.toFinite E).measurableSet]
  rfl

variable (F : (i : I) → (j : J) → Option (S (l i)) → Option (S (r j)) → ℝ)

/-- Upper two-exposure bound in the global cell law. The conditions `hr` and `hc` are
bounds on the contributions of one row and the partially averaged contributions of one column. -/
theorem state_upper {d b K M t s : ℝ} (had : 0 < d) (hab : 0 < b)
    (hr : ∀ i u y, 0 ≤ rowSum F i u y ∧ rowSum F i u y ≤ d)
    (hc : ∀ j v, 0 ≤ colMean (fun i ↦ pm S p (l i)) F j v ∧
      colMean (fun i ↦ pm S p (l i)) F j v ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (E66.stateLaw S p).real {ω | K ≤ ∑ i, rowSum F i (ω (l i)) (fun j ↦ ω (r j))} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * kernelMean (fun i ↦ pm S p (l i))
        (fun j ↦ pm S p (r j)) F) / b) + Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  exact (state_event_split S p l r hd {yx | K ≤ ∑ i, rowSum F i (yx.2 i) yx.1}).le.trans
    (kernel_upper _ _ F had hab hr hc ht hs)

theorem state_lower {d b K M t s : ℝ} (had : 0 < d) (hab : 0 < b)
    (hr : ∀ i u y, 0 ≤ rowSum F i u y ∧ rowSum F i u y ≤ d)
    (hc : ∀ j v, 0 ≤ colMean (fun i ↦ pm S p (l i)) F j v ∧
      colMean (fun i ↦ pm S p (l i)) F j v ≤ b) (ht : t ≤ 0) (hs : s ≤ 0) :
    (E66.stateLaw S p).real {ω | (∑ i, rowSum F i (ω (l i)) (fun j ↦ ω (r j))) ≤ K} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * kernelMean (fun i ↦ pm S p (l i))
        (fun j ↦ pm S p (r j)) F) / b) + Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  exact (state_event_split S p l r hd {yx | (∑ i, rowSum F i (yx.2 i) yx.1) ≤ K}).le.trans
    (kernel_lower _ _ F had hab hr hc ht hs)

theorem state_upper_det {d K M t : ℝ} (had : 0 < d)
    (hr : ∀ i u y, 0 ≤ rowSum F i u y ∧ rowSum F i u y ≤ d)
    (hc : ∀ y : ∀ j, Option (S (r j)), ∑ j, colMean (fun i ↦ pm S p (l i)) F j (y j) ≤ M)
    (ht : 0 ≤ t) :
    (E66.stateLaw S p).real {ω | K ≤ ∑ i, rowSum F i (ω (l i)) (fun j ↦ ω (r j))} ≤
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  exact (state_event_split S p l r hd {yx | K ≤ ∑ i, rowSum F i (yx.2 i) yx.1}).le.trans
    (kernel_upper_det _ _ F had hr hc ht)
end Global
end E66.Prob
