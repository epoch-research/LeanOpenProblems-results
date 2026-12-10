import Submission.E101.Process.Core
import Submission.E101.Stationary.Keep

/-! # Optional fixed-marginal stationary keep extension of an actual crop

Average one finite choice over roots, not the law of drawings conditioned
on successful peeling. The limiting keep bits need not be a function of the
base sample. The rank is a test of *that base's full parent*, not of a motion
system rebuilt from only the kept sites.
-/
namespace E101.Process.Core
open MeasureTheory Filter Stationary Motion
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
    {μ : Measure Ω} {gap : ℝ} {X : Ω → Code} {D : IsDrawing μ gap X}

/-- Each row in the spatial source contributes exactly one scoring origin. -/
theorem Source.window_count (Q : Source D) (n : ℕ) (z : Ω) :
    Keep.count (rootWindow n) (Q.keep n z) = (Q.cells n z).card := by
  change Keep.count _ (Keep.ofFinset (Q.cells n z)) = _
  rw [Keep.count_ofFinset,Finset.inter_eq_right.mpr ((Q.sub_liveRows n z).trans
    ((Finset.filter_subset ..).trans (square_sub_root n)))]

/-- Apply the generic Stable Keep theorem to *these* actual finite sources.
The named parent is still a drawing over the new ergodic probability base. -/
theorem Source.exists_extension [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    (Q : Source D) : ∃ ν : ProbabilityMeasure (Ω × Keep.Bits),
      Keep.IsExtension μ (ν : Measure (Ω × Keep.Bits)) (fun z => (X z).live) testCells (Good X Q.rank)
        ((2*(∫ z, liveAtZero (X z) ∂μ))/49) ∧ IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (X ∘ Prod.fst) := by
  have hm : Measurable (fun z => (X z).live) :=
    measurable_pi_lambda _ fun p => (Code.continuous_live p).measurable.comp D.measurable
  obtain ⟨ν,hν⟩ := Keep.exists_extension (r := id) (k := Q.keep) D.erg tendsto_id Q.measurable_keep hm
    (fun g => (D.equivariant g).mono fun z hz => by rw [hz]; rfl)
    (fun n => .of_forall fun _ _ hp => (Q.located hp).2) (measurableSet_good D.measurable Q.rank)
    (fun q n g _ => Q.translated.mono fun _ hz => hz n g q)
    (Q.root_density.mono fun n hn => by simpa only [id_eq,Q.window_count] using hn)
  exact ⟨ν,hν,D.comap hν.projection hν.ergodic fun _ => .of_forall fun _ => rfl⟩

/-- Endpoint without source parameters: a positive ergodic thinning over the
unchanged marginal and a single rank bound on all finite retained witness
lists. The rank, activity, and live containment refer to the same law. -/
theorem exists_ranked_extension [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    (D : IsDrawing μ gap X) (hg : 0 < gap) : ∃ r : ℕ, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits),
    MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧ IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (X ∘ Prod.fst) ∧
    0 < (∫ z, Keep.score z.2 ∂(ν : Measure (Ω × Keep.Bits))) ∧
    (∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), ∀ p, z.2 p = true → (X z.1).live p = true) ∧
    ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), ∀ (m : ℕ) (l : Fin m → FlagSlot),
      (∀ i, z.2 (l i).1.1 = true) → restrictionRank (flagRows (X z.1)) l ≤ r := by
  obtain ⟨Q⟩ := exists_source D hg
  obtain ⟨ν,hν,parent⟩ := Q.exists_extension
  refine ⟨Q.rank,ν,hν.projection,parent,hν.score_pos (div_pos (mul_pos (by norm_num) D.active) (by norm_num)),
    hν.retained,?_⟩
  filter_upwards [hν.good] with z hz m l hl
  exact hz ⟨m,l⟩ ((List.forall_mem_ofFn_iff (P := fun p => z.2 p = true)).mpr hl)

end
end E101.Process.Core
