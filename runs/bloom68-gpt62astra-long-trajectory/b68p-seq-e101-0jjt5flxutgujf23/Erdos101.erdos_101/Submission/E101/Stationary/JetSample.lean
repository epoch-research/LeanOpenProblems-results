import Submission.E101.Stationary.JetSampleLists

/-!
# The second (whole-wire) sampler

`E101.Stationary.JetSample.exists_wholeWire_sampler` is the deterministic
family entry point. Use `A i` for the space of static codes `(v,z)` of port
`i`, `v i` for its speed projection. The inputs are the *actual* extended
measures in a single sample, over the static convergences `StaticLimit`.

* `LabWire.entry`, `wholeList_fst`, `sample_wholeList`: `H=h/R`, the radial
  jet encodes `(k,R*slope)` in that order in Euclidean two-space. At
  `q=(τ,η)=X/R` it reads `k+X_t*slope` in `E101.Radial.Fiber ℝ`.
  Frozen scale/gauge choices can vary arbitrarily from list to list.
* `wireLaw` is `(volume.prod ρ) ⊗ₘ L`; `fst_wireLaw` gives its exact
  marginal. `LocalWeak` is on all real bounded slabs, not only the unit box.
* `weak_meet` gives the unevaluated law. `WeakFinite.tests` and `.tendsto`
  give bounded continuous test convergence and bundled weak convergence.
  `baseLaw` is `dq |v-w| ρ(da) σ(db)`; `scalarKernel_apply` gives the product
  at `q,a,b`, with offsets `η-vτ,η-wτ`. `conditional_eq_of_joint_eq`
  compares any other disintegration on the **unweighted** product base.
  `identify_scalar_on_window` does this directly from common weak limits.
* `ae_good_time`, `ae_good_line`, `ae_good_pair`, `finite_eval_iff`,
  `ae_scalarAt_finite_on_line`: boundary cancellation can occur at one time,
  not on a positive-time blind set. `signed_escape` proves raw divergence
  with moving clocks and the correct sign. `ae_scalarKernel_finite` is the product
  finite-event formula in the `a.e. q, product-a.e. codes` order.

There is no joint-role stationarity assumption, moment of a coefficient,
uniform bound on strip counts, normalization by observed counts, or sampling
of compatible rows in this experiment. The speed cap is the `IsStripKernel`
coordinate convention; it localizes the two lists on bounded area windows.
-/
namespace E101.Stationary.JetSample
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ProbabilityTheory
noncomputable section

/-- A single extraction, over all roles and the whole offset axis. On this very
subsequence, every transverse pair on every bounded continuity window has the
stated evaluated conditional product law. In particular `I` may be `Fin 4`.
No bound on the size of the finite vectors attached to the lists is required. -/
theorem exists_wholeWire_sampler {I : Type*} [Countable I] {A : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
    (M : ∀ i, ℕ → Measure (Wire (A i) Jet)) (ρ : ∀ i, Measure (A i)) [∀ i, IsFiniteMeasure (ρ i)]
    (h : ∀ i, StaticLimit (M i) (ρ i)) (v : ∀ i, A i → ℝ) (hv : ∀ i, Continuous (v i)) (cap : ∀ i a, |v i a| ≤ 1) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ L : ∀ i, Kernel (ℝ × A i) Jet, (∀ i, IsMarkovKernel (L i)) ∧
      (∀ i, LocalWeak (M i ∘ s) (wireLaw (ρ i) (L i))) ∧ ∀ i j, Transverse (v i) (v j) →
      ∀ U, CrossWindow U → WeakFinite (fun n => (sample (v i) (v j) (M i (s n)) (M j (s n))).restrict (region U))
        ((baseLaw (v i) (v j) (ρ i) (ρ j) ⊗ₘ scalarKernel (hv i).measurable (hv j).measurable (L i) (L j)).restrict (region U)) := by
  obtain ⟨s,hs,L,hL,hlim⟩ := exists_local_kernel_subseq M ρ h
  exact ⟨s,hs,L,hL,hlim, fun i j sep _ hu => weak_sample (hv i) (hv j) (cap i) (cap j) sep _ _ (L i) (L j)
    (M i ∘ s) (M j ∘ s) (fun n => (h i).finite_slab (s n)) (fun n => (h j).finite_slab (s n)) (hlim i) (hlim j) hu⟩

end
end E101.Stationary.JetSample
