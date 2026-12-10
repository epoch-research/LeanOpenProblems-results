import Mathlib
import Submission.E101.Stationary.BoxMeanBasic

/-!
# One pathwise subsequence for countably many L¹ observations

Select a subsequence on which the *sum* of the first `k` mean absolute errors
is small at step `k`. This single nonnegative sum now tends to zero in L¹;
Mathlib's a.e. subsequence theorem applied once controls every fixed test.
The same indices and the same conull set work for all tests. Neither a
pointwise ergodic theorem nor boundedness of the family is used.
-/

namespace E101.Stationary

open MeasureTheory Filter Function Finset
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem exists_subseq_ae_of_integral_abs {F : ℕ → X → ℝ} {g : X → ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n => ∫ x, |F n x - g x| ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun n => F (k n) x) atTop (𝓝 (g x)) := by
  have hL := (tendsto_L1_iff_integral_abs_sub (fun n => (hF n).coeFn_toL1) hg.coeFn_toL1).2 h
  exact ((tendstoInMeasure_of_tendsto_Lp hL).congr (fun n => (hF n).coeFn_toL1) hg.coeFn_toL1).exists_seq_tendsto_ae

/-- Diagonal extraction for `ℕ`-indexed tests; the target of a test need not
be constant. The function at time `n` is the actual observation `F i n`. -/
theorem exists_subseq_ae_all_of_integral_abs {F : ℕ → ℕ → X → ℝ} {g : ℕ → X → ℝ}
    (hF : ∀ i n, Integrable (F i n) μ) (hg : ∀ i, Integrable (g i) μ)
    (h : ∀ i, Tendsto (fun n => ∫ x, |F i n x - g i x| ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => F i (k n) x) atTop (𝓝 (g i x)) := by
  let D (k n : ℕ) (x : X) := ∑ i ∈ range k, |F i n x - g i x|
  have hI i n := ((hF i n).sub (hg i)).abs
  have hD k n : Integrable (D k n) μ := integrable_finsetSum _ fun i _ => hI i n
  have hpos k n x : 0 ≤ D k n x := sum_nonneg fun _ _ => abs_nonneg _
  have hsum k n : (∫ x, D k n x ∂μ) = ∑ i ∈ range k, ∫ x, |F i n x - g i x| ∂μ :=
    integral_finsetSum _ fun i _ => hI i n
  have hlim k : Tendsto (fun n => ∫ x, D k n x ∂μ) atTop (𝓝 0) := by
    simp_rw [hsum]
    simpa only [sum_const_zero] using tendsto_finsetSum (range k) (fun i _ => h i)
  obtain ⟨φ, hφ, hsmall⟩ := extraction_forall_of_eventually fun k =>
    (hlim k).eventually_lt_const (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  have hdiag : Tendsto (fun k => ∫ x, |D k (φ k) x - 0| ∂μ) atTop (𝓝 0) := by
    simp only [sub_zero, abs_of_nonneg (hpos _ _ _)]
    exact squeeze_zero (fun k => integral_nonneg (hpos k (φ k))) (fun k => (hsmall k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ, hψ, hpath⟩ := exists_subseq_ae_of_integral_abs (fun k => hD k (φ k)) (integrable_zero X ℝ μ) hdiag
  refine ⟨φ ∘ ψ, hφ.comp hψ, hpath.mono fun x hx i => tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hx
  filter_upwards [hψ.tendsto_atTop.eventually_gt_atTop i] with n hn
  exact single_le_sum (fun j _ => abs_nonneg (F j (φ (ψ n)) x - g j x)) (mem_range.2 hn)

/-- Bundled variant for clients already working in `L¹`. -/
theorem exists_subseq_ae_all_of_tendsto_L1 {U : ℕ → ℕ → Lp ℝ 1 μ} {v : ℕ → Lp ℝ 1 μ}
    (h : ∀ i, Tendsto (U i) atTop (𝓝 (v i))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => U i (k n) x) atTop (𝓝 (v i x)) :=
  exists_subseq_ae_all_of_integral_abs (F := fun i n => ⇑(U i n)) (g := fun i => ⇑(v i))
    (fun i n => L1.integrable_coeFn (U i n)) (fun i => L1.integrable_coeFn (v i))
    (fun i => (tendsto_L1_iff_integral_abs_sub (fun n => ae_eq_rfl (f := ⇑(U i n))) ae_eq_rfl).1 (h i))

/-- Reindex the diagonal theorem by an arbitrary countable family (for
instance rational windows paired with test labels). -/
theorem exists_subseq_ae_countable_of_integral_abs {ι : Type*} [Countable ι]
    {F : ι → ℕ → X → ℝ} {g : ι → X → ℝ} (hF : ∀ i n, Integrable (F i n) μ) (hg : ∀ i, Integrable (g i) μ)
    (h : ∀ i, Tendsto (fun n => ∫ x, |F i n x - g i x| ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => F i (k n) x) atTop (𝓝 (g i x)) := by
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact ⟨id, strictMono_id, ae_of_all _ fun _ i => isEmptyElim i⟩
  | inr hne =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨k, hk, hall⟩ := exists_subseq_ae_all_of_integral_abs (fun i => hF (e i)) (fun i => hg (e i)) (fun i => h (e i))
    exact ⟨k, hk, hall.mono fun x hx i => by obtain ⟨j, rfl⟩ := he i; exact hx j⟩

end E101.Stationary
