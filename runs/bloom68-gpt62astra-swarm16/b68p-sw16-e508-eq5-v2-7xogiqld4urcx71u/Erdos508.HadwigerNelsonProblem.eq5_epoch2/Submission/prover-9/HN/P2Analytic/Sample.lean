import Submission.HN.P2Analytic.Repair
import Submission.HN.P2Analytic.Representative

/-!
# Sampling a proper plane coloring from continuous `L²` fields

Choose jointly measurable representatives and take the least positive hue at each site,
using `0` when none is positive. For each fixed unit edge, almost surely the two sampled
colors differ. Fubini then gives a single measurable spatial coloring that is a.e. proper
for each direction of a countable dense family. `repair_of_dense_directions` turns this
into a coloring proper on every unit edge.
-/

open Set MeasureTheory Filter

noncomputable section
namespace P2Analytic

/-- Least element of the positive palette, with `0` as the empty-palette fallback. -/
private def leastHue {k : ℕ} [NeZero k] (s : Set (Fin k)) : Fin k := by
  classical
  exact if h : s.Nonempty then wellFounded_lt.min s h else 0

private theorem isLeast_leastHue {k : ℕ} [NeZero k] {s : Set (Fin k)} (hs : s.Nonempty) :
    IsLeast s (leastHue s) := by
  classical
  rw [leastHue, dif_pos hs]
  exact ⟨wellFounded_lt.min_mem _ _, fun _ hi ↦ wellFounded_lt.min_le hi⟩

/-- The least-positive coloring is jointly measurable for the product σ-algebra. At each
fixed site it is a.s. the least index positive in the original `Lp` representatives; at
each fixed unit edge it is a.s. proper. Neither assertion needs a common exceptional set
for uncountably many sites. -/
theorem exists_jointlyMeasurable_sample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} [NeZero k] (g : Fin k → ℂ → Lp ℝ 2 μ) (hg : ∀ i, Continuous (g i))
    (hc : ∀ z, ∀ᵐ ω ∂μ, ∃ i, 0 < g i z ω)
    (hx : ∀ z (u : Circle), ∀ᵐ ω ∂μ, ∀ i, ¬(0 < g i z ω ∧ 0 < g i (z + (u : ℂ)) ω)) :
    ∃ f : ℂ × Ω → Fin k, Measurable f ∧
      (∀ z, ∀ᵐ ω ∂μ, IsLeast {i | 0 < g i z ω} (f (z, ω))) ∧
      ∀ z (u : Circle), ∀ᵐ ω ∂μ, f (z, ω) ≠ f (z + (u : ℂ), ω) := by
  choose r hr hrep using fun i ↦ exists_jointlyMeasurable_L2_rep (g i) (hg i)
  let pos (p : ℂ × Ω) : Set (Fin k) := {i | 0 < r i p}
  have hpos : Measurable pos := measurable_set_iff.mpr fun i ↦ measurable_const.lt (hr i)
  let f (p : ℂ × Ω) := leastHue (pos p)
  have hf : Measurable f := (measurable_of_finite leastHue).comp hpos
  have hleast (z : ℂ) : ∀ᵐ ω ∂μ, IsLeast {i | 0 < g i z ω} (f (z, ω)) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, r i (z, ω) = g i z ω := ae_all_iff.mpr fun i ↦ hrep i z
    filter_upwards [hall, hc z] with ω hω hcov
    have hs : pos (z, ω) = {i | 0 < g i z ω} := Set.ext fun i ↦ by
      change (0 < r i (z, ω)) ↔ 0 < g i z ω
      rw [hω i]
    change IsLeast _ (leastHue (pos (z, ω)))
    rw [hs]
    exact isLeast_leastHue hcov
  refine ⟨f, hf, hleast, fun z u ↦ ?_⟩
  filter_upwards [hleast z, hleast (z + (u : ℂ)), hx z u] with ω h₁ h₂ hsep
  intro h
  exact hsep _ ⟨h₁.1, h ▸ h₂.1⟩

/-- Fubini for the measurable two-site events. A single conull set of samples works for
all the specified directions; the spatial null set is allowed to depend on the direction. -/
theorem ae_sample_countable_directions {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] [Countable ι] {k : ℕ} (f : ℂ × Ω → Fin k) (hf : Measurable f)
    (v : ι → Circle) (hv : ∀ n z, ∀ᵐ ω ∂μ, f (z, ω) ≠ f (z + (v n : ℂ), ω)) :
    ∀ᵐ ω ∂μ, ∀ n, ∀ᵐ z ∂(volume : Measure ℂ), f (z, ω) ≠ f (z + (v n : ℂ), ω) := by
  apply ae_all_iff.mpr
  intro n
  have hm : MeasurableSet {p : ℂ × Ω | f p ≠ f (p.1 + (v n : ℂ), p.2)} :=
    (measurableSet_eq_fun hf (hf.comp ((measurable_fst.add_const _).prodMk measurable_snd))).compl
  exact (Measure.ae_ae_comm (p := fun z ω ↦ f (z, ω) ≠ f (z + (v n : ℂ), ω)) hm).mp
    (.of_forall (hv n))

open TopologicalSpace in
/-- Continuous `L²` fields on an arbitrary probability space that cover by positivity and
exclude common positive hues along each unit edge yield an a.e.-measurable plane coloring
that is proper at **every** unit edge. -/
theorem exists_proper_AEMeasurable_of_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} [NeZero k] (g : Fin k → ℂ → Lp ℝ 2 μ)
    (hg : ∀ i, Continuous (g i)) (hc : ∀ z, ∀ᵐ ω ∂μ, ∃ i, 0 < g i z ω)
    (hx : ∀ z (u : Circle), ∀ᵐ ω ∂μ, ∀ i, ¬(0 < g i z ω ∧ 0 < g i (z + (u : ℂ)) ω)) :
    ∃ c' : ℂ → Fin k, AEMeasurable c' volume ∧ ∀ x y, ‖x - y‖ = 1 → c' x ≠ c' y := by
  obtain ⟨f, hf, _, hedge⟩ := exists_jointlyMeasurable_sample g hg hc hx
  let v := denseSeq Circle
  obtain ⟨ω, hω⟩ := (ae_sample_countable_directions f hf v fun n z ↦ hedge z (v n)).exists
  obtain ⟨c', hproper, _, hm⟩ := repair_of_dense_directions (fun z ↦ f (z, ω))
    (hf.comp measurable_prodMk_right) v (denseRange_denseSeq Circle) hω
  exact ⟨c', hm, hproper⟩

end P2Analytic
