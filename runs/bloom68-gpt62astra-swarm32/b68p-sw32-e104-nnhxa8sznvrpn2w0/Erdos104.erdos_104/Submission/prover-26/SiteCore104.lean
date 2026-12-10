import Submission.MarkClock104

/-!
# Joining a uniform three-slot Palm law to the positive-frequency core

`μ` counts sites, `π` counts active slots (no normalization). `e` follows a
track, while `rot` stays at *the same site* and cycles its three slots. They
need not commute. After peeling tracks, it is the set of **marks**, not the
set of kept tracks, that is saturated over sites.

The generic interface only asks for the weights of measurable sets. See
`Work5.Peers.SiteCorePalm104` for the application to `DiscretePalm.Shift`.
-/

namespace Erdos104.SiteCore

open MeasureTheory Set Filter MarkClock Work5.Pointwise104
open scoped ENNReal MeasureTheory Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω}
  {π : Measure (Ω × Fin 3)} {e : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)}

/-- The unnormalized Palm weights when each site in `A` carries one of each role. -/
def UniformWeights (μ : Measure Ω) (A : Set Ω) (π : Measure (Ω × Fin 3)) : Prop :=
  ∀ T : Set (Ω × Fin 3), MeasurableSet T →
    π T = ∑ i : Fin 3, μ (A ∩ {ω | (ω, i) ∈ T})

/-- Rotation of siblings, not track succession. -/
def rot (x : Ω × Fin 3) : Ω × Fin 3 := (x.1, x.2 + 1)

lemma measurable_rot : Measurable (rot (Ω := Ω)) :=
  measurable_fst.prodMk ((measurable_of_countable (fun i : Fin 3 => i + 1)).comp measurable_snd)

omit [MeasurableSpace Ω] in
lemma rot_three (x : Ω × Fin 3) : rot (rot (rot x)) = x :=
  congrArg (Prod.mk x.1) ((by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i) x.2)

lemma UniformWeights.preserving_rot (h : UniformWeights μ A π) : MeasurePreserving rot π π := by
  refine ⟨measurable_rot, Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply measurable_rot hT, h _ (measurable_rot hT), h T hT]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun j => μ (A ∩ {ω | (ω, j) ∈ T}))

lemma UniformWeights.fst_preimage (h : UniformWeights μ A π) (hB : MeasurableSet B) :
    π (Prod.fst ⁻¹' B) = 3 * μ (A ∩ B) := by
  rw [h _ (measurable_fst hB)]
  change (∑ _i : Fin 3, μ (A ∩ B)) = _
  simp

lemma UniformWeights.finite (h : UniformWeights μ A π) (hfin : μ A ≠ ∞ := by finiteness) :
    IsFiniteMeasure π := by
  have htot : π univ = 3 * μ A := by simpa using h.fst_preimage (B := univ) MeasurableSet.univ
  exact ⟨htot ▸ ENNReal.mul_lt_top (by norm_num) hfin.lt_top⟩

/-- Equivalent interface if a transport API gives an equality of measures. -/
theorem uniformWeights_iff_eq_sum : UniformWeights μ A π ↔
    π = Measure.sum (fun i : Fin 3 => (μ.restrict A).map (fun ω => (ω, i))) := by
  have hsum : UniformWeights μ A (Measure.sum (fun i : Fin 3 =>
      (μ.restrict A).map (fun ω => (ω, i)))) := by
    intro T hT
    rw [Measure.sum_apply _ hT, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply measurable_prodMk_right hT,
      Measure.restrict_apply (measurable_prodMk_right hT)]
    exact congrArg μ (inter_comm _ _)
  exact ⟨fun h => Measure.ext fun T hT => (h T hT).trans (hsum T hT).symm, fun heq => heq ▸ hsum⟩

/-- No measurability is needed for `P`. Identify the measures first, rather
than applying the measurable-set weight formula to an arbitrary null event. -/
lemma UniformWeights.ae_iff (h : UniformWeights μ A π) (hA : MeasurableSet A)
    {P : Ω × Fin 3 → Prop} :
    (∀ᵐ x ∂π, P x) ↔ ∀ᵐ ω ∂μ, ω ∈ A → ∀ i, P (ω, i) := by
  rw [uniformWeights_iff_eq_sum.mp h, Measure.ae_sum_iff, ← ae_restrict_iff' hA, ae_all_iff]
  exact forall_congr' fun i => (measurableEmbedding_prod_mk_right i).ae_map_iff

/-- A single conull set suffices for all recenterings in a countable family. -/
lemma UniformWeights.ae_all_shifts {G : Type*} [Countable G] (h : UniformWeights μ A π)
    (hA : MeasurableSet A) {τ : G → Ω → Ω} (hτ : ∀ g, MeasurePreserving (τ g) μ μ)
    {P : Ω × Fin 3 → Prop} (hp : ∀ᵐ x ∂π, P x) :
    ∀ᵐ ω ∂μ, ∀ g, τ g ω ∈ A → ∀ i, P (τ g ω, i) :=
  ae_all_iff.mpr fun g => (hτ g).quasiMeasurePreserving.tendsto_ae.eventually ((h.ae_iff hA).mp hp)

/-- Sites in the cut with *all* their incident tracks kept. -/
def survivors (C : Core π e (Prod.fst ⁻¹' B) rot) : Set Ω :=
  {ω | ω ∈ B ∧ ∀ i : Fin 3, (ω, i) ∈ C.kept}

lemma survivors_subset (C : Core π e (Prod.fst ⁻¹' B) rot) : survivors C ⊆ B := fun _ h => h.1

/-- Pointwise saturation, including at exceptional sites for any a.e. assertion. -/
lemma marked_eq_preimage (C : Core π e (Prod.fst ⁻¹' B) rot) :
    C.marked = Prod.fst ⁻¹' survivors C := by
  rw [C.marked_def]
  ext ⟨ω, i⟩
  change (ω ∈ B ∧ (ω, i) ∈ C.kept ∧ (ω, i + 1) ∈ C.kept ∧ (ω, i + 1 + 1) ∈ C.kept) ↔
    ω ∈ B ∧ ∀ j, (ω, j) ∈ C.kept
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨h _, h _, h _⟩⟩
  rintro ⟨h₀, h₁, h₂⟩ j
  rcases (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 1 + 1) i j with rfl | rfl | rfl <;> assumption

lemma measurable_survivors (C : Core π e (Prod.fst ⁻¹' B) rot) : MeasurableSet (survivors C) := by
  have hm := C.marked_meas
  rw [marked_eq_preimage C] at hm
  exact measurable_prodMk_right (y := (0 : Fin 3)) hm

/-- The actual signed counts of complete marks along the **original** track,
normalized at positive and negative times, converge to the same slope `d ≥ κ`. -/
def Frequent (C : Core π e (Prod.fst ⁻¹' B) rot) (x : Ω × Fin 3) : Prop :=
  let φ := C.marked.indicator (1 : Ω × Fin 3 → ℝ)
  let d := slope π e φ x
  let f := fun k : ℤ => signedBirkhoffSum e.toEquiv φ k x / (k : ℝ)
  C.threshold ≤ d ∧ Tendsto f atTop (𝓝 d) ∧ Tendsto f atBot (𝓝 d)

/-- Site conclusions for a core. No ergodicity, or invariance of the site cut
under taking the next track step, is required. -/
structure SiteFacts (μ : Measure Ω) (A : Set Ω) (C : Core π e (Prod.fst ⁻¹' B) rot) : Prop where
  marked_eq : C.marked = Prod.fst ⁻¹' survivors C
  site_meas : MeasurableSet (survivors C)
  marked_mass : π C.marked = 3 * μ (survivors C)
  site_pos : 0 < μ (survivors C)
  kept_frequent : ∀ᵐ ω ∂μ, ω ∈ A → ∀ i, (ω, i) ∈ C.kept → Frequent C (ω, i)

lemma SiteFacts.survivors_frequent {C : Core π e (Prod.fst ⁻¹' B) rot}
    (s : SiteFacts μ A C) (hBA : B ⊆ A) :
    ∀ᵐ ω ∂μ, ω ∈ survivors C → ∀ i, Frequent C (ω, i) :=
  s.kept_frequent.mono fun _ h hω i => h (hBA hω.1) i (hω.2 i)

/-- Reuse any already-peeled core at this cut. -/
theorem UniformWeights.siteFacts [IsFiniteMeasure π] (h : UniformWeights μ A π)
    (he : MeasurePreserving e π π) (hA : MeasurableSet A) (hBA : B ⊆ A)
    (C : Core π e (Prod.fst ⁻¹' B) rot) : SiteFacts μ A C := by
  have hm : π C.marked = 3 * μ (survivors C) := by
    rw [marked_eq_preimage C, h.fst_preimage (measurable_survivors C),
      inter_eq_right.mpr ((survivors_subset C).trans hBA)]
  refine ⟨marked_eq_preimage C, measurable_survivors C, hm, ?_,
    (h.ae_iff hA (P := fun x => x ∈ C.kept → Frequent C x)).mp ?_⟩
  · refine pos_iff_ne_zero.mpr fun hzero => C.marked_pos.ne' ?_
    simp [measureReal_def, hm, hzero]
  · have hlim := signedBirkhoffSum_slopes π e he ((integrable_const (1 : ℝ)).indicator C.marked_meas)
    filter_upwards [C.frequency_lower, hlim] with x hfreq hx hkept using ⟨hfreq hkept, hx⟩

/-- Generic Palm→core join, using just the measurable-set weights, a stationary
track equivalence and a positive measurable site cut `B ⊆ A`. It is enough
that the active site intensity is finite (automatic for a finite base law). -/
theorem UniformWeights.exists_site_core (h : UniformWeights μ A π)
    (e : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)) (he : MeasurePreserving e π π)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) (hpos : 0 < μ B)
    (hfin : μ A ≠ ∞ := by finiteness) :
    ∃ C : Core π e (Prod.fst ⁻¹' B) rot, SiteFacts μ A C := by
  have := h.finite hfin
  have hu : 0 < π (Prod.fst ⁻¹' B) := by
    rw [h.fst_preimage hB, inter_eq_right.mpr hBA]
    exact ENNReal.mul_pos (by norm_num) hpos.ne'
  obtain ⟨C⟩ := nonempty_core e (measurable_fst hB)
    (ENNReal.toReal_pos hu.ne' (measure_ne_top π _)) h.preserving_rot
    (fun _ hx => hx) (fun x _ => rot_three x)
  exact ⟨C, h.siteFacts he hA hBA C⟩

/-- At an active site, *one* finite buffer serves every slot and every clock
in the given finite family (e.g. the mark count and coordinate increments). -/
theorem UniformWeights.ae_site_buffer {ι : Type*} [Finite ι] [IsFiniteMeasure π]
    (h : UniformWeights μ A π) (hA : MeasurableSet A) (he : MeasurePreserving e π π)
    (φ : ι → Ω × Fin 3 → ℝ) (hφ : ∀ j, Integrable (φ j) π) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∃ T, ∀ i, (ω, i) ∈ regularSet π e φ ε T := by
  filter_upwards [(h.ae_iff hA).mp (ae_exists_regular π e he φ hφ hε)] with ω hω ha
  choose T hT using hω ha
  exact ⟨∑ i, T i, fun i => regularSet_mono π e φ ε
    (Finset.single_le_sum (f := T) (fun j _ => Nat.zero_le (T j)) (Finset.mem_univ i)) (hT i)⟩

end Erdos104.SiteCore
