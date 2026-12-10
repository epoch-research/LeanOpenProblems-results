import Submission.E101.Stationary.KeepLimit
import Submission.E101.Stationary.ErgComponent

/-!
# Relative ergodic extraction for keep bits

No new base is chosen. Almost every component of the invariant limit still
projects to `μ`, by ergodicity of the *base*. Avoid the exceptional component
labels when selecting a component with at least the original root score. There is no assertion
that the selected component is itself a stable limit of the source laws.
-/

namespace E101.Stationary.Keep

open E101.Process MeasureTheory Filter Function
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]

/-- An ergodic marked law over the original base, keeping only live cells. A single
conull set works for the whole list of tests. Take `ι := List Cell`, `P := id` for
one base predicate per list; general indices allow multiple rules for the same list. -/
structure IsExtension (μ : Measure Ω) (ν : Measure (Ω × Bits)) (live : Ω → Bits)
    (P : ι → List Cell) (Good : ι → Set Ω) (a : ℝ) : Prop where
  projection : MeasurePreserving Prod.fst ν μ
  ergodic : PairErgodic (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) ν
  retained : ∀ᵐ z ∂ν, ∀ p, z.2 p = true → live z.1 p = true
  good : ∀ᵐ z ∂ν, ∀ i, (∀ p ∈ P i, z.2 p = true) → z.1 ∈ Good i
  score_ge : a ≤ ∫ z, score z.2 ∂ν

variable {μ : Measure Ω} {ν : Measure (Ω × Bits)} {live : Ω → Bits}
    {P : ι → List Cell} {Good : ι → Set Ω} {a : ℝ}

theorem IsExtension.score_pos (h : IsExtension μ ν live P Good a) (ha : 0 < a) :
    0 < ∫ z, score z.2 ∂ν := ha.trans_le h.score_ge

/-- Quantitative retention, as an actual probability rather than an integral. -/
theorem IsExtension.retention_ge (h : IsExtension μ ν live P Good a) :
    a ≤ ν.real {z | z.2 0 = true} := h.score_ge.trans_eq (integral_score_eq_real measurable_snd)

/-- Exact missed-live mass at the root. Thus if `a ≥ μ(live at zero) - ε`, the
unconditional probability of losing a live bit is at most `ε`. -/
theorem IsExtension.loss_eq [IsFiniteMeasure ν] (h : IsExtension μ ν live P Good a)
    (hlive : Measurable live) : ν.real {z | live z.1 0 = true ∧ z.2 0 = false} =
      μ.real {ω | live ω 0 = true} - ν.real {z | z.2 0 = true} := by
  let L := {ω | live ω 0 = true}
  let B := {z : Ω × Bits | z.2 0 = true}
  have hL : MeasurableSet L := measurableSet_eq_fun ((measurable_pi_apply _).comp hlive) measurable_const
  have hB : MeasurableSet B := measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const
  have e : {z : Ω × Bits | live z.1 0 = true ∧ z.2 0 = false} = Prod.fst ⁻¹' L \ B := by
    ext z; simp [L, B]
  have he : ((Prod.fst ⁻¹' L) ∪ B : Set (Ω × Bits)) =ᵐ[ν] Prod.fst ⁻¹' L := by
    filter_upwards [h.retained] with z hz
    exact propext ⟨fun hx => hx.elim id (hz 0), Or.inl⟩
  rw [e, measureReal_sdiff' hB, measureReal_congr he, h.projection.measureReal_preimage hL.nullMeasurableSet]

theorem IsExtension.loss_le [IsFiniteMeasure ν] (h : IsExtension μ ν live P Good a)
    (hlive : Measurable live) : ν.real {z | live z.1 0 = true ∧ z.2 0 = false} ≤
      μ.real {ω | live ω 0 = true} - a := by
  rw [h.loss_eq hlive]; exact sub_le_sub_left h.retention_ge _

variable [MeasurableConstVAdd Cell Ω]

/-- In particular the output is stationary for every lattice translation. -/
theorem IsExtension.invariant (h : IsExtension μ ν live P Good a) (g : Cell) :
    MeasurePreserving (g +ᵥ ·) ν ν := by
  let := (pairInvariant_iff_z2 ν).mp h.ergodic.toPairInvariant
  exact measurePreserving_vadd g ν

/-- The retention probability bound holds at each lab cell, not just at zero. -/
theorem IsExtension.retention_ge_at (h : IsExtension μ ν live P Good a) (p : Cell) :
    a ≤ ν.real {z | z.2 p = true} := by
  let B := {z : Ω × Bits | z.2 0 = true}
  have hm : MeasurableSet B := measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const
  have he : (p +ᵥ ·) ⁻¹' B = {z : Ω × Bits | z.2 p = true} := by
    ext z; change z.2 (p + 0) = true ↔ z.2 p = true; rw [add_zero]
  rw [← he, (h.invariant p).measureReal_preimage hm.nullMeasurableSet]; exact h.retention_ge

variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

omit [MeasurableConstVAdd Cell Ω] in
/-- Select an actual component of `q` with all conull data and no loss of root score.
`Prod.fst` intertwines both generators everywhere, by the product action. -/
theorem exists_component_extension {q : Measure (Ω × Bits)} [IsProbabilityMeasure q]
    (hμ : PairErgodic (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) μ)
    (H : PairInvariant (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) q)
    (hπ : MeasurePreserving Prod.fst q μ)
    (hl : ∀ᵐ z ∂q, ∀ p, z.2 p = true → live z.1 p = true)
    (hg : ∀ᵐ z ∂q, ∀ i, (∀ p ∈ P i, z.2 p = true) → z.1 ∈ Good i)
    (ha : a ≤ ∫ z, score z.2 ∂q) : ∃ c, IsExtension μ (H.componentKernel c) live P Good a := by
  have hf := H.ae_component_factor hμ hπ .rfl .rfl
  obtain ⟨c, ⟨he, hproj, hret, hgood⟩, _, hscore⟩ := H.exists_component_ge_of_ae
    (integrable_score (μ := q) measurable_snd)
    (H.ae_component_ergodic.and (hf.and ((H.ae_component_of_ae hl).and (H.ae_component_of_ae hg))))
  exact ⟨c, hproj, he, hret, hgood, ha.trans hscore⟩

section Experiments
variable [Countable ι]
    (hμ : PairErgodic (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) μ)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {k : ℕ → Ω → Bits} (hk : ∀ n, Measurable (k n))
    (hlive : Measurable live) (hm : ∀ i, MeasurableSet (Good i))
    (hd : ∀ᶠ n in atTop, a ≤ ∫ ω, density (rootWindow (r n)) (k n ω) ∂μ)
    (hl : ∀ p, Tendsto (fun n => defect μ (rootWindow (r n)) (k n) [p] {ω | live ω p = true}) atTop (𝓝 0))
    (hg : ∀ i, Tendsto (fun n => defect μ (rootWindow (r n)) (k n) (P i) (Good i)) atTop (𝓝 0))
include hμ hr hk hlive hm hd hl hg

/-- The invariant stable limit and an actual selected component, with the subsequence
chosen before all tests. This version exposes the two different laws. -/
theorem exists_limit_component_of_defect :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (Ω × Bits),
      StableLimit μ (fun n => windowLaw μ (rootWindow (r (s n))) (k (s n))) atTop (q : Measure _) ∧
      ∃ H : PairInvariant (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) (q : Measure (Ω × Bits)),
        ∃ c, IsExtension μ (H.componentKernel c) live P Good a := by
  let := (pairInvariant_iff_z2 μ).mp hμ.toPairInvariant
  obtain ⟨s, hs, q, h, hinv⟩ := exists_invariant_limit (μ := μ) hr k hk
  have H : PairInvariant (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) (q : Measure (Ω × Bits)) :=
    ⟨hinv (1, 0), hinv (0, 1)⟩
  have hret : ∀ᵐ z ∂(q : Measure (Ω × Bits)), ∀ p, z.2 p = true → live z.1 p = true := by
    apply ae_all_iff.2; intro p
    have hA : MeasurableSet {ω | live ω p = true} :=
      measurableSet_eq_fun ((measurable_pi_apply p).comp hlive) measurable_const
    simpa only [List.forall_mem_singleton, Set.mem_ofPred_eq] using
      ae_rule_of_defect (W := fun n => rootWindow (r n)) hs h hk [p] hA (hl p)
  refine ⟨s, hs, q, h, H, ?_⟩
  exact exists_component_extension hμ H ⟨measurable_fst, h.fst_limit⟩ hret
    (ae_all_iff.2 fun i => ae_rule_of_defect (W := fun n => rootWindow (r n)) hs h hk (P i) (hm i) (hg i))
    (score_ge_of_density (W := fun n => rootWindow (r n)) hs h hk hd)

/-- Fixed-marginal keep extension from expected density and vanishing average defects.
The singleton live tests can have vanishing defect as well. No topology, rank, or
covariance assumption on the Borel events `Good i` is used. -/
theorem exists_extension_of_defect :
    ∃ ν : ProbabilityMeasure (Ω × Bits), IsExtension μ ν live P Good a := by
  obtain ⟨_, _, _, _, H, c, hc⟩ := exists_limit_component_of_defect hμ hr hk hlive hm hd hl hg
  exact ⟨⟨H.componentKernel c, inferInstance⟩, hc⟩

end Experiments
end E101.Stationary.Keep
