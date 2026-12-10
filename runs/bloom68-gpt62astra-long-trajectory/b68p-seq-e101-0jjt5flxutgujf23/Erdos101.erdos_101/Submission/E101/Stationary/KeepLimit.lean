import Submission.E101.Stationary.KeepBasic
import Submission.E101.Stationary.StableFoelner

/-!
# Stable limits of the keep experiments

A Borel failure event in the base times a finite keep cylinder is a stable
test, although it need not be a continuity set for weak convergence. All such
tests and the root score pass on the *same* subsequence of window laws.
-/

namespace E101.Stationary.Keep

open E101.Process MeasureTheory Filter Function
open scoped Pointwise symmDiff Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A Borel base event times a clopen bit cylinder has convergent probability. -/
theorem tendsto_real_rectangle {ι : Type*} {l : Filter ι} {m : ι → Measure (Ω × Bits)}
    {q : Measure (Ω × Bits)} (h : StableLimit μ m l q) {A : Set Ω} (hA : MeasurableSet A)
    {C : Set Bits} (hC : IsClopen C) :
    Tendsto (fun n => (m n).real (A ×ˢ C)) l (𝓝 (q.real (A ×ˢ C))) := by
  classical
  let f := (BoundedContinuousFunction.indicator C hC).toContinuousMap
  let F := A.indicator (fun _ : Ω => f)
  have hF : Integrable F μ := (integrable_const f).indicator hA
  have he (v : Measure (Ω × Bits)) : stableIntegral v F = v.real (A ×ˢ C) := by
    rw [← integral_indicator_one (hA.prod hC.isOpen.measurableSet)]
    apply integral_congr_ae; apply Eventually.of_forall; intro z
    by_cases ha : z.1 ∈ A <;> by_cases hc : z.2 ∈ C <;>
      simp [F, f, Set.indicator, ha, hc]
  simpa only [he] using h.tendsto_integral F hF

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]

/-- The invariant limit of the actual uniformly translated choices. `r n` can grow along
any sequence, e.g. dyadic radii. The choices need not be covariant or nested. -/
theorem exists_invariant_limit [StandardBorelSpace Ω] [VAddInvariantMeasure Cell Ω μ]
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (k : ℕ → Ω → Bits) (hk : ∀ n, Measurable (k n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (Ω × Bits),
      StableLimit μ (fun n => windowLaw μ (rootWindow (r (s n))) (k (s n))) atTop (q : Measure _) ∧
      ∀ g : Cell, MeasurePreserving (g +ᵥ ·) (q : Measure (Ω × Bits)) q := by
  let b (g : Multiplicative Cell) : Ω → Ω := (g.toAdd +ᵥ ·)
  let T (g : Multiplicative Cell) (_ : Ω) : C(Bits, Bits) := ⟨shift g.toAdd, continuous_shift _⟩
  let S (n : ℕ) : Finset (Multiplicative Cell) := rootWindow (r n)
  let graph (n : ℕ) (ω : Ω) := (ω, k n ω)
  have hm (n : ℕ) : Measurable (graph n) := measurable_id.prodMk (hk n)
  let p (n : ℕ) : ProbabilityMeasure (Ω × Bits) :=
    ⟨μ.map (graph n), Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩
  have hp (n : ℕ) : (p n : Measure (Ω × Bits)).fst = μ :=
    (Measure.fst_map_prodMk (μ := μ) (X := id) (hk n)).trans Measure.map_id
  have hact (g h : Multiplicative Cell) :
      skewMap (b g) (T g) ∘ skewMap (b h) (T h) = skewMap (b (g*h)) (T (g*h)) := by
    funext z; exact (add_vadd g.toAdd h.toAdd z).symm
  obtain ⟨s, hs, q, hlim, hinv⟩ := exists_invariant_stableLimit_averages μ b T
    (fun g => measurePreserving_vadd g.toAdd μ) (fun _ _ => measurable_const) hact S
    (fun n => rootWindow_nonempty _) (fun g => (tendsto_rootWindow_boundary g.toAdd).comp hr) p hp
  have he (n : ℕ) : rerootAverage b T (S n) (p n) = windowLaw μ (rootWindow (r n)) (k n) := by
    apply congrArg (finsetLawAverage (S n)); funext g
    exact Measure.map_map (measurable_const_vadd (α := Ω × Bits) g.toAdd) (hm n)
  exact ⟨s, hs, q, by simpa only [he] using hlim, fun g => hinv (Multiplicative.ofAdd g)⟩

variable {k : ℕ → Ω → Bits} {W : ℕ → Finset Cell} {s : ℕ → ℕ} {q : Measure (Ω × Bits)}

/-- Transfer one finite-list implication from vanishing *average* defect. -/
theorem ae_rule_of_defect [IsFiniteMeasure q] (hs : StrictMono s)
    (h : StableLimit μ (fun n => windowLaw μ (W (s n)) (k (s n))) atTop q)
    (hk : ∀ n, Measurable (k n)) (P : List Cell) {A : Set Ω} (hA : MeasurableSet A)
    (hz : Tendsto (fun n => defect μ (W n) (k n) P A) atTop (𝓝 0)) :
    ∀ᵐ z ∂q, (∀ p ∈ P, z.2 p = true) → z.1 ∈ A := by
  have hlim := tendsto_real_rectangle h hA.compl (isClopen_cylinder P)
  simp_rw [real_windowLaw_violation _ (hk _) P hA] at hlim
  have he := tendsto_nhds_unique hlim (hz.comp hs.tendsto_atTop)
  have hn := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
  apply ae_iff.2
  apply measure_mono_null _ hn
  intro z hz'; exact ⟨fun ha => hz' (fun _ => ha), (Classical.not_imp.mp hz').1⟩

/-- A lower bound on the expected fraction kept is a lower bound on the stable root score. -/
theorem score_ge_of_density (hs : StrictMono s)
    (h : StableLimit μ (fun n => windowLaw μ (W (s n)) (k (s n))) atTop q)
    (hk : ∀ n, Measurable (k n)) {a : ℝ}
    (hd : ∀ᶠ n in atTop, a ≤ ∫ ω, density (W n) (k n ω) ∂μ) : a ≤ ∫ z, score z.2 ∂q := by
  let f : C(Bits, ℝ) := ⟨score, continuous_score⟩
  have ht := h.tendsto_integral (fun _ => f) (integrable_const f)
  change Tendsto (fun n => ∫ z, score z.2 ∂windowLaw μ (W (s n)) (k (s n))) atTop (𝓝 _) at ht
  simp_rw [integral_score_windowLaw _ (hk _)] at ht
  exact ge_of_tendsto ht (hs.tendsto_atTop.eventually hd)

end E101.Stationary.Keep
