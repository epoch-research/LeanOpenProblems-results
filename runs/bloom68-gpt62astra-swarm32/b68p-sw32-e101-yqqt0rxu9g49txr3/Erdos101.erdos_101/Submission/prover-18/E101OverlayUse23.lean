import Submission.ChartClosureAPI29
import Submission.E101SyncPort23

/-! # Terminal full-column data on the original overlay

The pencil is in the full column space. No quotient, choice of lift, or invariant
normalization of columns is used to change the ordered pair of slots.
-/

namespace Erdos101.SyncTerminal
open Submodule Set MeasureTheory Ordinary29 OrdinaryTerminal GainObstruction

/-- Every ordered chord spans the pencil, and neither coordinate of a third ray vanishes. -/
theorem pencil_units {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v : Fin 4 → V) (hn : ∀ i, v i ≠ 0)
    (hd : Function.Injective fun i => span F {v i})
    (hp : ∀ i, v i ∈ span F {v 0, v 1})
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ a b : Fˣ, v k = (a : F) • v i + (b : F) • v j := by
  classical
  have not_mult {s t : Fin 4} (hst : s ≠ t) (c : F) : c • v s ≠ v t := by
    intro h
    have hc : c ≠ 0 := fun h0 => hn t (by simpa [h0] using h.symm)
    exact hst (hd (span_singleton_eq_span_singleton.mpr ⟨Units.mk0 c hc, h⟩))
  have rank_two {s t : Fin 4} (hst : s ≠ t) : Module.finrank F (span F {v s, v t}) = 2 := by
    have li := (LinearIndependent.pair_iff' (hn s)).mpr (not_mult hst)
    rw [← Matrix.range_cons_cons_empty _ _ ![]]
    exact (finrank_span_eq_card li).trans (Fintype.card_fin 2)
  have := Module.Finite.span_of_finite F (Set.toFinite {v 0, v 1})
  have eq_span : span F {v i, v j} = span F {v 0, v 1} :=
    Submodule.eq_of_le_of_finrank_eq (span_le.mpr (pair_subset (hp i) (hp j)))
      ((rank_two hij).trans (rank_two (by decide : (0 : Fin 4) ≠ 1)).symm)
  obtain ⟨a, b, h⟩ := mem_span_pair.mp (eq_span ▸ hp k : v k ∈ span F {v i, v j})
  have ha : a ≠ 0 := fun h0 => not_mult hjk b (by simpa [h0] using h)
  have hb : b ≠ 0 := fun h0 => not_mult hik a (by simpa [h0] using h)
  exact ⟨Units.mk0 a ha, Units.mk0 b hb, h.symm⟩

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
    {μ : Measure X} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)
    {K : IntermediateField ℚ ℝ} {r : ℕ} (A : ChartClosure29.RayOverlay O K r)

/-- The overlay pencil gives terminal unit rows for every ordering of three distinct slots. -/
theorem overlay_rows : ∀ᵐ x ∂μ, Rows (K := K) O (A.col x) x := by
  filter_upwards [A.nz, A.distinct, A.pencils] with x nz distinct pencil
  intro e he i j k hij hik hjk
  have live := O.layout.live x e he
  refine pencil_units (fun s => A.col x (O.layout.edge x e s)) (fun s => nz _ (live s))
    ?_ (pencil e he) hij hik hjk
  intro s t h
  simpa only [O.types x e he] using congrArg (O.layout.slot x) (distinct (live s) (live t) h)

/-- Apply the overlay bound to the tested subwindow `J`, not to its ambient window `I`. -/
theorem overlay_cap : ∀ᵐ x ∂μ, ∀ I : Finset ℕ, ↑I ⊆ O.layout.line x →
    ProjectiveCap K 4 I (A.col x) := by
  filter_upwards [A.cap] with x cap I hI p v J hJI hspan
  exact cap J (fun _ hi => hI (hJI hi)) p v hspan

/-- Terminal data with the very same move and columns; participation is the only extra input. -/
theorem fullData_of_overlay
    (hpart : ∀ᵐ x ∂μ, ∀ i ∈ O.layout.line x, ∃ e ∈ O.layout.event x, ∃ j,
      O.layout.edge x e j = i) : FullData O A.move A.col 4 where
  measurable_fiber := A.hcol
  carries := A.carries
  participates := hpart
  rows := overlay_rows O A
  distinct := A.distinct
  spans := A.spans
  cap := overlay_cap O A

/-- On a connected ordinary sample, use the chart API's participation theorem. -/
theorem fullData_of_connected_overlay
    (hc : ∀ᵐ x ∂μ, ChartClosure29.Connected (O.layout.sample x)) : FullData O A.move A.col 4 :=
  fullData_of_overlay O A (ChartClosure29.ae_participates O hc)

end Erdos101.SyncTerminal
