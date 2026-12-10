import Submission.E101.Stationary.StableFoelner
import Submission.E101.Stationary.StableTransport

/-!
# Fixed-marginal stable compactness (Young measures)

Import `E101.Stationary.Stable`. The base `X` needs only its standard Borel
structure; the fiber `K` is compact metrizable with its Borel σ-algebra.

* `exists_stableLimit_subseq`: joint probabilities in, a joint probability out.
  `exists_stableLimit_compProd_subseq`: unbundled measures in, a Markov kernel out.
  `exists_stableLimit_kernel_subseq`: Markov kernels in and out.
* `StableLimit.fst_limit` is equality of measures. `StableLimit.tendsto_integral`
  tests every `μ`-Bochner-integrable `F : X → C(K, ℝ)` on the same subsequence.
  `StableLimit.tendsto_caratheodory` accepts unbundled separately measurable /
  continuous tests with an integrable envelope. For kernel input and output use
  `StableLimit.tendsto_kernelIntegral` to read the two iterated integrals.
* `StableLimit.map` transports limits along `(x,c) ↦ (b x, T x c)` without
  assuming continuity of `b`. `exists_invariant_stableLimit_averages` takes
  finite Følner windows; `exists_equivariant_kernel_averages` below gives the
  single-conull-set kernel conclusion for countably many invertible rerootings.

**Scope.** The first marginal is exactly fixed for each law, not just weakly
convergent. Pathwise empirical marginals on larger and larger windows are not
covered by that hypothesis in general. The tests are fixed as the index tends
to infinity; this is neither uniform convergence over tests nor pointwise a.e.
convergence of conditional laws. No continuity is asserted for arbitrary
Borel equality tests in the moving mark.
-/

namespace E101.Stationary

open MeasureTheory ProbabilityTheory TopologicalSpace Topology Filter Function
open scoped ProbabilityTheory Pointwise symmDiff

/-- End-to-end kernel version for a countable action: stable compactness of the
Følner averages of possibly changing seeds, with one conull set of base points
on which the limiting Markov kernel is equivariant under every rerooting. -/
theorem exists_equivariant_kernel_averages {G X K : Type*} [Group G] [DecidableEq G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace K] [MetrizableSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]
    (μ : Measure X) [IsProbabilityMeasure μ] (b : G → X ≃ᵐ X) (T : G → X → C(K, K))
    (hb : ∀ g, MeasurePreserving (b g) μ μ) (hT : ∀ g c, Measurable fun x ↦ T g x c)
    (hact : ∀ g k, skewMap (b g) (T g) ∘ skewMap (b k) (T k) = skewMap (b (g * k)) (T (g * k)))
    (S : ℕ → Finset G) (hS : ∀ n, (S n).Nonempty)
    (hFol : ∀ g : G, Tendsto (fun n ↦ (((g • S n) ∆ S n).card : ℝ) / (S n).card) atTop (𝓝 0))
    (p : ℕ → ProbabilityMeasure (X × K)) (hp : ∀ n, (p n : Measure (X × K)).fst = μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ η : Kernel X K, IsMarkovKernel η ∧
      StableLimit μ (fun n ↦ rerootAverage (fun g ↦ b g) T (S (s n)) (p (s n))) atTop (μ ⊗ₘ η) ∧
      ∀ᵐ x ∂μ, ∀ g, (η x).map (T g x) = η (b g x) := by
  obtain ⟨s, hs, q, hlim, hinv⟩ := exists_invariant_stableLimit_averages μ (fun g ↦ b g) T
    hb hT hact S hS hFol p hp
  obtain ⟨η, hη, heq⟩ := exists_compProd_eq_of_fst hlim.fst_limit
  refine ⟨s, hs, η, hη, heq ▸ hlim, ae_forall_map_kernel_of_skewInvariant η b hb T hT ?_⟩
  simpa only [heq] using hinv

end E101.Stationary
