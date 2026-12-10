import Submission.E101.Stationary.StableTest

/-!
# Stable subsequences of joint laws and Markov kernels

The public compactness theorems do not require a topology on the base. The
compatible Polish topology in the proof is forgotten before stating the limit.
For kernel input, `StableLimit.tendsto_kernelIntegral` gives the iterated integral
form without making pointwise assertions about versions of conditional laws.
-/

namespace E101.Stationary

open MeasureTheory ProbabilityTheory Topology TopologicalSpace Filter Function
open scoped ProbabilityTheory

variable {X K ι : Type*} [MeasurableSpace X]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure X}

/-- Sequential compactness for stable convergence over a standard Borel probability
base. One subsequence works for every `Integrable F μ`, including unbounded tests. -/
theorem exists_stableLimit_subseq [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : ℕ → ProbabilityMeasure (X × K)) (hp : ∀ n, (p n : Measure (X × K)).fst = μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (X × K),
      StableLimit μ (fun n ↦ (p (s n) : Measure (X × K))) atTop (q : Measure (X × K)) := by
  let := upgradeStandardBorel X
  obtain ⟨s, hs, q, hq, hlim⟩ := exists_weak_subseq_fixedMarginal μ p hp
  exact ⟨s, hs, q, stableLimit_of_tendsto (fun n ↦ hp (s n)) hq hlim⟩

/-- A finite joint limit with the required marginal is an actual composition-product
with a Markov kernel, not just a functional on tests. -/
theorem exists_compProd_eq_of_fst [Nonempty K] {q : Measure (X × K)} [IsFiniteMeasure q]
    (hq : q.fst = μ) : ∃ κ : Kernel X K, IsMarkovKernel κ ∧ μ ⊗ₘ κ = q := by
  let := metrizableSpaceMetric K
  exact ⟨q.condKernel, inferInstance, hq ▸ q.disintegrate q.condKernel⟩

/-- Unbundled joint measures in, a limiting Markov kernel out. Probability of each
joint law follows from its marginal; it need not be supplied as an instance. -/
theorem exists_stableLimit_compProd_subseq [StandardBorelSpace X] [Nonempty K]
    (μ : Measure X) [IsProbabilityMeasure μ] (r : ℕ → Measure (X × K)) (hr : ∀ n, (r n).fst = μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ η : Kernel X K, IsMarkovKernel η ∧
      StableLimit μ (fun n ↦ r (s n)) atTop (μ ⊗ₘ η) := by
  let p (n : ℕ) : ProbabilityMeasure (X × K) :=
    ⟨r n, ⟨by rw [← Measure.fst_univ, hr, measure_univ]⟩⟩
  obtain ⟨s, hs, q, hlim⟩ := exists_stableLimit_subseq μ p hr
  obtain ⟨η, hη, heq⟩ := exists_compProd_eq_of_fst hlim.fst_limit
  exact ⟨s, hs, η, hη, heq ▸ hlim⟩

/-- Stable sequential compactness with kernel input and kernel output. -/
theorem exists_stableLimit_kernel_subseq [StandardBorelSpace X] [Nonempty K]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : ℕ → Kernel X K) [∀ n, IsMarkovKernel (κ n)] :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ η : Kernel X K, IsMarkovKernel η ∧
      StableLimit μ (fun n ↦ μ ⊗ₘ κ (s n)) atTop (μ ⊗ₘ η) :=
  exists_stableLimit_compProd_subseq μ _ (fun n ↦ Measure.fst_compProd μ (κ n))

/-- Fubini interface for a single integrable fiber test. -/
theorem stableIntegral_compProd [SFinite μ] (κ : Kernel X K) [IsMarkovKernel κ]
    {F : X → C(K, ℝ)} (hF : Integrable F μ) :
    stableIntegral (μ ⊗ₘ κ) F = ∫ x, ∫ c, F x c ∂κ x ∂μ :=
  Measure.integral_compProd (integrable_eval_of_fst hF (Measure.fst_compProd μ κ))

/-- The kernel formulation of the tests in `StableLimit`, in iterated-integral notation. -/
theorem StableLimit.tendsto_kernelIntegral [SFinite μ] {κ : ι → Kernel X K} {η : Kernel X K}
    [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel η] {l : Filter ι}
    (h : StableLimit μ (fun i ↦ μ ⊗ₘ κ i) l (μ ⊗ₘ η)) {F : X → C(K, ℝ)} (hF : Integrable F μ) :
    Tendsto (fun i ↦ ∫ x, ∫ c, F x c ∂κ i x ∂μ) l (𝓝 (∫ x, ∫ c, F x c ∂η x ∂μ)) := by
  simpa only [stableIntegral_compProd _ hF] using h.tendsto_integral F hF

end E101.Stationary
