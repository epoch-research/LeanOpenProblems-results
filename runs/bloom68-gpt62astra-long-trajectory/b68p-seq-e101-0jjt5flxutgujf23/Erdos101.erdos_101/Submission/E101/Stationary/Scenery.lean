import Submission.E101.Stationary.SceneryPolish
import Submission.E101.Stationary.SceneryClosed
import Submission.E101.Stationary.SceneryLaw

/-!
# Pathwise stable scenery for a frozen, covariantly transported mark

`Scenery.exists_caratheodory_scenery` is the unbundled, standard Borel
interface. Start with **any deterministic sequence** of real scales tending to
infinity. On one good base event, for every choice of one seed per scale, a
subsequence and a whole-plane spatial Markov kernel work for every rational
rectangle and every specified reading. `jointLaw` at shift zero is the actual
`1/R²`-weighted corner measure, not its cell interpolation. `restrict_globalLaw`,
`fst_globalLaw`, `spatial_base_law` identify the spatial restrictions and the
spatial/base joint marginal. `StationaryOver` uses one spatial conull set for
all microscopic shifts, without assuming the marks are independent of the base.

`exists_frozen_scenery` also accepts tests `Ω → C(A × K, ℝ)` and a compact
macroscopic tag `a : C(Plane,A)` evaluated at the corner. For instance this
permits prescribed continuous spatial weights or clipped evaluation coordinates.
`exists_frozen_polish` gives joint weak convergence in **any preassigned
compatible Polish base topology** together with the specified stable tests on
the same extraction. `closed_mass_of_probes` passes a lower mass bound for a
closed sublevel test by including its continuous cutoffs; it does not require
convergence of its indicator. No continuity of the action in the base
presentation is required.

The test list, envelopes, determining tests, and the base approximation errors
are selected **before** the sample. This is neither full-sequence pointwise
ergodicity nor stable convergence for all Borel readings on a selected path.
There is no measurability claim for a sample's chosen fits or further extraction.

With `Stable` and `BoxMean` built, from `kernel/`:
```
./build.sh E101/Stationary/Scenery{Window,Compact,Test,Grid,Identify,Cocycle,Closed,Base,Extract,Marked,Law,Invariant,Borel,Weak,Polish,,Audit}
```
-/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Function Set
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {X K J : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Site X] [MeasurableConstVAdd Site X]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Sample/scale-dependent seeds, explicit sum at the genuine lattice sites,
and iterated limit integral. The majorants may be unbounded and need not be
uniform across the countable list. -/
theorem exists_caratheodory_scenery [Countable J] (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicVAdd Site X μ]
    (T : Cocycle X K) (f : J → X → K → ℝ) (hf : ∀ i c, Measurable fun x => f i x c)
    (hc : ∀ i x, Continuous (f i x)) (b : J → X → ℝ) (hb : ∀ i, Integrable (b i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ∀ c, ‖f i x c‖ ≤ b i x) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᵐ x ∂μ, ∀ seed : ℕ → K, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (X × K),
      IsMarkovKernel κ ∧ StationaryOver κ μ T ∧ ∀ (W : Window) i,
        Tendsto (fun n => (mass (R (s n)) : ℝ) * ∑ l ∈ Finset.range (W.width (R (s n))), ∑ m ∈ Finset.range (W.height (R (s n))),
          let p := W.site (R (s n)) l m
          f i (p +ᵥ x) (T.transport p x (seed (s n)))) atTop
            (𝓝 (∫ q in W.region, ∫ z, f i z.1 z.2 ∂κ q)) := by
  rcases isEmpty_or_nonempty K with h | h
  · exact ae_of_all _ fun _ seed => isEmptyElim (seed 0)
  let F i (x : X) : C(Unit × K,ℝ) := ⟨fun c => f i x c.2, (hc i x).comp continuous_snd⟩
  have hi i : Integrable (F i) μ := integrable_test_of_envelope _ (fun c => hf i c.2) (hb i)
    ((hbound i).mono fun _ hx c => hx c.2)
  filter_upwards [exists_frozen_scenery μ T (.const Plane ()) F hi hR] with x hx seed
  obtain ⟨s,hs,κ,hκ,hm,hp⟩ := hx seed
  refine ⟨s,hs,κ,hκ,hm,fun W i => ?_⟩
  have hmeas : Measurable (fun v : Plane × (X × K) => f i v.2.1 v.2.2) :=
    (measurable_uncurry_of_continuous_of_measurable (hc i) (hf i)).comp (measurable_swap.comp measurable_snd)
  have hi' := integrable_local_reading κ μ (hm.mono fun _ h => h.1) W hmeas (hb i) ((hbound i).mono fun _ h _ c => h c)
  have he := hp W i
  simpa only [jointLaw, integral_areaLaw, zero_add, reading, F, ContinuousMap.coe_mk, Cocycle.frozen,
    localLaw, Measure.integral_compProd hi'] using he

end
end E101.Stationary.Scenery
