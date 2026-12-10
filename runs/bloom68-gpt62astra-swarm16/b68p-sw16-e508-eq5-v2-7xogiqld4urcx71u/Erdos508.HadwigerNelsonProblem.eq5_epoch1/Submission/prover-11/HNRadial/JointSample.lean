import FormalConjecturesUtil

/-!
# Sampling a measurable coloring from continuous `L²` weights

The jointly measurable representative below represents a continuous `Lᵖ`-valued map
on **every** parameter slice, not just almost every slice. No measurable evaluation map
on the whole of `Lᵖ × Ω`, nor any completeness of the measure on `Ω`, is assumed.
-/

namespace JointSample

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A summable sequence of errors in `Lᵖ` gives convergence a.e. of the full sequence
of representatives. The a.e. subtractions must be identified for all `n` together. -/
private theorem ae_tendsto_of_summable_dist {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (g : ℕ → Lp ℝ p μ) (v : Lp ℝ p μ) (h : Summable (fun n ↦ dist (g n) v)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (v ω)) := by
  have hs : ∑' n, eLpNorm (⇑(g n - v)) p μ ≠ ∞ := by
    simp_rw [← Lp.enorm_def]
    exact tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa only [dist_eq_norm] using h)
  have hpt := summable_norm_of_tsum_eLpNorm_ne_top hp.out
    (fun n ↦ Lp.aestronglyMeasurable (g n - v)) hs
  have heq : ∀ᵐ ω ∂μ, ∀ n, (g n - v) ω = g n ω - v ω :=
    ae_all_iff.mpr (fun n ↦ Lp.coeFn_sub (g n) v)
  filter_upwards [hpt, heq] with ω hω hsub
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [hsub] using hω.tendsto_atTop_zero

/-- A continuous real `Lᵖ`-valued map on a nonempty separable parameter space has a
product-measurable representative which represents it `μ`-a.e. at **each** parameter. -/
theorem exists_jointly_measurable_rep {X : Type*} [TopologicalSpace X] [Nonempty X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : X → Lp ℝ p μ) (hf : Continuous f) :
    ∃ b : X × Ω → ℝ, Measurable b ∧ ∀ x, (fun ω ↦ b (x, ω)) =ᵐ[μ] ⇑(f x) := by
  classical
  let q := denseSeq X
  have cover (n : ℕ) (x : X) : ∃ j, dist (f (q j)) (f x) < (1 / 2 : ℝ) ^ n := by
    let U := {y : X | dist (f y) (f x) < (1 / 2 : ℝ) ^ n}
    have ho : IsOpen U := isOpen_lt (hf.dist continuous_const) continuous_const
    exact (denseRange_denseSeq X).exists_mem_open ho ⟨x, by simp [U]⟩
  let J (n : ℕ) (x : X) := Nat.find (cover n x)
  have hJ (n : ℕ) : Measurable (J n) :=
    measurable_find (cover n) fun j ↦
      (isOpen_lt (continuous_const.dist hf) continuous_const).measurableSet
  -- Only the representatives at the countably many values `f (q j)` are used here.
  let u (n : ℕ) (z : X × Ω) := f (q (J n z.1)) z.2
  have hev : Measurable (fun z : ℕ × Ω ↦ f (q z.1) z.2) :=
    measurable_from_prod_countable_right fun j ↦ (Lp.stronglyMeasurable (f (q j))).measurable
  have hu (n : ℕ) : Measurable (u n) :=
    hev.comp (((hJ n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun z ↦ limsup (fun n ↦ u n z) atTop, Measurable.limsup hu, ?_⟩
  intro x
  have hs : Summable (fun n ↦ dist (f (q (J n x))) (f x)) :=
    summable_geometric_two.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun n ↦ (Nat.find_spec (cover n x)).le)
  filter_upwards [ae_tendsto_of_summable_dist (fun n ↦ f (q (J n x))) (f x) hs]
    with ω hω using hω.limsup_eq

/-- Take the first positive coordinate, with `i₀` as a default. The finite Boolean mask
of positive coordinates is measurable; *every* selector on the mask space is measurable. -/
private theorem exists_measurable_positive_choice {Z : Type*} [MeasurableSpace Z]
    {k : ℕ} (i₀ : Fin k) (b : Fin k → Z → ℝ) (hb : ∀ i, Measurable (b i)) :
    ∃ C : Z → Fin k, Measurable C ∧ ∀ z, (∃ i, 0 < b i z) → 0 < b (C z) z := by
  classical
  let mask (z : Z) (i : Fin k) : Bool := decide (0 < b i z)
  have hm : Measurable mask := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_to_bool
    simpa only [mask, preimage, mem_singleton_iff, Bool.decide_iff] using
      (measurableSet_lt (measurable_const (a := (0 : ℝ))) (hb i))
  let pick (m : Fin k → Bool) := if h : ∃ i, m i = true then Fin.find _ h else i₀
  refine ⟨fun z ↦ pick (mask z), (measurable_of_countable pick).comp hm, ?_⟩
  intro z hz
  have h : ∃ i, mask z i = true := by simpa only [mask, Bool.decide_iff] using hz
  have h' : mask z (pick (mask z)) = true := by
    simpa only [pick, dif_pos h] using Fin.find_spec h
  simpa only [mask, Bool.decide_iff] using h'

/-- The Euclidean plane, with its Borel measurable space and volume. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Sample a single measurable coloring, proper volume-a.e. for every displacement in
any given countable set of unit vectors. The exceptional set of sites may depend on `d`. -/
theorem exists_measurable_coloring (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) (Φ : Fin k → E → Lp ℝ 2 μ) (hΦ : ∀ i, Continuous (Φ i))
    (hpos : ∀ i x, ∀ᵐ ω ∂μ, 0 ≤ Φ i x ω)
    (hsum : ∀ x, ∀ᵐ ω ∂μ, (∑ i, Φ i x ω) = 1)
    (hdisj : ∀ i x d, ‖d‖ = 1 → ∀ᵐ ω ∂μ, Φ i x ω = 0 ∨ Φ i (x + d) ω = 0)
    (D : Set E) (hDcount : D.Countable) (hnorm : ∀ d ∈ D, ‖d‖ = 1) :
    ∃ c : E → Fin k, Measurable c ∧ ∀ d ∈ D, ∀ᵐ x ∂volume, c x ≠ c (x + d) := by
  classical
  choose b hb hrep using fun i ↦ exists_jointly_measurable_rep (Φ i) (hΦ i)
  obtain ⟨C, hC, hsel⟩ := exists_measurable_positive_choice ⟨0, hk⟩ b hb
  -- First select a measurable color on the product; slicing it later preserves measurability.
  have hchosen (x : E) : ∀ᵐ ω ∂μ, 0 < Φ (C (x, ω)) x ω := by
    filter_upwards [ae_all_iff.mpr (fun i ↦ hrep i x), ae_all_iff.mpr (fun i ↦ hpos i x),
      hsum x] with ω hr hn hs
    have hne : (∑ i, Φ i x ω) ≠ 0 := by rw [hs]; exact one_ne_zero
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hp : 0 < b i (x, ω) := (hr i).symm ▸ lt_of_le_of_ne (hn i) hi.symm
    exact (hr (C (x, ω))) ▸ hsel (x, ω) ⟨i, hp⟩
  have hedge (d : E) (hd : ‖d‖ = 1) (x : E) : ∀ᵐ ω ∂μ, C (x, ω) ≠ C (x + d, ω) := by
    filter_upwards [hchosen x, hchosen (x + d), ae_all_iff.mpr (fun i ↦ hdisj i x d hd)]
      with ω hx hy hzero
    intro heq
    rcases hzero (C (x, ω)) with h | h
    · exact hx.ne' h
    · rw [heq] at h
      exact hy.ne' h
  -- Swap only the measurable edge event. Its two color maps are jointly measurable.
  have hsample (d : E) (hd : d ∈ D) : ∀ᵐ ω ∂μ, ∀ᵐ x ∂volume, C (x, ω) ≠ C (x + d, ω) := by
    have hshift : Measurable (fun z : E × Ω ↦ (z.1 + d, z.2)) :=
      (measurable_fst.add_const d).prodMk measurable_snd
    have hm : MeasurableSet {z : E × Ω | C z ≠ C (z.1 + d, z.2)} :=
      (measurableSet_eq_fun hC (hC.comp hshift)).compl
    exact (Measure.ae_ae_comm (p := fun x ω ↦ C (x, ω) ≠ C (x + d, ω)) hm).mp
      (ae_of_all _ (hedge d (hnorm d hd)))
  obtain ⟨ω, hω⟩ := ((ae_ball_iff hDcount).mpr hsample).exists
  exact ⟨fun x ↦ C (x, ω), hC.comp measurable_prodMk_right, hω⟩

end JointSample
