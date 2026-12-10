import Submission.JointRep8
import Submission.Sample8
import Submission.Shift8

/-! # From five continuous positive vector profiles to a measurable coloring -/

open MeasureTheory Filter Set

namespace HN

/-- A continuous fractional partition on a probability space, with orthogonal
profiles across all displacements in a countable dense set of unit shifts,
gives one measurable coloring on the plane avoiding each unit shift a.e. -/
theorem ae_coloring_of_L2_partition {Ω D : Type*} [MeasurableSpace Ω] [Countable D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u : D → ℂ)
    (hd : ∀ v : ℂ, ‖v‖ = 1 → v ∈ closure (range u))
    (f : Fin 5 → ℂ → Lp ℝ 2 μ) (hc : ∀ i, Continuous (f i))
    (hn : ∀ i z, 0 ≤ f i z) (hs : ∀ z, ∑ i, f i z = Lp.const 2 μ 1)
    (he : ∀ d z i, inner ℝ (f i z) (f i (z+u d)) = 0) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ v : ℂ, ‖v‖=1 → ∀ᵐ z ∂volume, c z ≠ c (z+v) := by
  classical
  choose F hm hF using fun i => jointRep μ (f i) (hc i)
  have cov (z : ℂ) : ∀ᵐ ω ∂μ, ∃ i, 0 < F i (z,ω) := by
    have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun i => f i z)
    rw [hs z] at hsum
    have hsum' : (fun ω => ∑ i, f i z ω) =ᵐ[μ] fun _ => (1:ℝ) :=
      hsum.symm.trans (Lp.coeFn_const 2 μ 1)
    filter_upwards [hsum',ae_all_iff.2 (fun i => hF i z)] with ω h1 h2
    by_contra! hh
    have hz := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => (h2 i ▸ hh i))
    change ∑ i, f i z ω = 1 at h1
    linarith
  have edge (d : D) (z : ℂ) (i : Fin 5) : ∀ᵐ ω ∂μ, F i (z,ω) * F i (z+u d,ω) = 0 := by
    have h := ae_mul_eq_zero_of_inner_zero ((Lp.coeFn_nonneg _).2 (hn i z))
      ((Lp.coeFn_nonneg _).2 (hn i (z+u d))) (he d z i)
    filter_upwards [hF i z, hF i (z+u d), h] with ω hx hy hxy
    rw [hx, hy]; exact hxy

  obtain ⟨c,hcm,hcp⟩ := sample_of_random_weights μ u F hm cov edge
  exact ⟨c,hcm,ae_proper_of_dense_shifts u hd hcm hcp⟩

/-- All-displacements variant matching `HN.RatPlane.continuous_simplex_unit_orbits`. -/
theorem ae_coloring_of_all_L2_profiles {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Fin 5 → ℂ → Lp ℝ 2 μ)
    (hc : ∀ i, Continuous (f i)) (hn : ∀ z i, 0 ≤ f i z)
    (hs : ∀ z, ∑ i, f i z = Lp.const 2 μ 1)
    (he : ∀ i z u, ‖u‖=1 → inner ℝ (f i z) (f i (z+u)) = 0) :
    ∃ c : ℂ → Fin 5, Measurable c ∧ ∀ v : ℂ, ‖v‖=1 → ∀ᵐ z ∂volume, c z ≠ c (z+v) := by
  let t := TopologicalSpace.denseSeq Circle
  let u (n : ℕ) : ℂ := (t n : ℂ)
  apply ae_coloring_of_L2_partition μ u ?_ f hc (fun i z => hn z i) hs
    (fun d z i => he i z (u d) (Circle.norm_coe _))
  intro v hv
  let w : Circle := ⟨v, by simpa [Submonoid.unitSphere, Metric.mem_sphere] using hv⟩
  exact (TopologicalSpace.denseRange_denseSeq Circle).induction_on w
    (p:=fun z : Circle => (z:ℂ) ∈ closure (range u)) (isClosed_closure.preimage continuous_subtype_val)
    (fun n => subset_closure (mem_range_self n))

end HN
