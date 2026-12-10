import Submission.E101.Camera.ChartBuild

/-! # The critical specialization and the marginal-preserving endpoint -/
namespace E101.Camera
open Process Periods Periods.CodeGraph Periods.Crop Stationary MeasureTheory Module
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {Z : Ω → Base} {r m : ℕ}

omit [MeasurableConstVAdd Cell Ω] in
/-- Recover deterministic rank in the actual dependent parent name type. -/
theorem FromParent.rank {k : Subfield ℝ} [Countable k] {L : Law k μ gap (output ∘ Z) m} (P : FromParent Z L) :
    ∀ᵐ z ∂μ, FiniteDimensional k (NameSpan k (usedCol (Z z))) ∧ finrank k (NameSpan k (usedCol (Z z))) = m := by
  filter_upwards [P.presents] with z h
  rw [← raw_span,h.range_eq.symm]
  let e := LinearEquiv.ofInjective _ h.faithful
  exact ⟨Module.Finite.equiv e,e.finrank_eq.symm.trans (finrank_fin_fun k)⟩

/-- Direct client of a `postCritical_thinning` handoff; same extension,
same active masked drawing, no new choice of periods or thinning. -/
theorem law_of_handoff (D : IsDrawing μ gap (output ∘ Z)) (hg : 0 < gap) (mZ : Measurable Z)
    (equiv : ParentFactor Z μ) (handoff : ∀ᵐ z ∂μ, Handoff r hg (Z z)) :
    ∃ m ≤ r, ∃ L : Law k₀ μ gap (output ∘ Z) m, FromParent Z L :=
  exists_law_of_ranked D hg mZ equiv (handoff.mono fun _ h => ⟨h.valid,closed_parent h.periods,h.ranked⟩)

abbrev parentBits (X : Ω → Code) (z : Ω × Keep.Bits) : Base := (X z.1,z.2)

/-- End to end, including the original marginal. The `Law.drawing` factor is
exactly `(X z.1).mask z.2`; its name rank is `m`, not the ceiling `r`. -/
theorem postCritical_chart [StandardBorelSpace Ω] (D : IsDrawing μ gap X) (hg : 0 < gap)
    (periods : ∀ᵐ z ∂μ, ∀ V : Valid gap (X z), AlgebraicPeriods (X z) V hg) :
    ∃ r : ℕ, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧
      (∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), Handoff r hg (parentBits X z)) ∧
      ∃ m ≤ r, ∃ L : Law k₀ (ν : Measure (Ω × Keep.Bits)) gap (output ∘ parentBits X) m, FromParent (parentBits X) L := by
  obtain ⟨r,ν,hπ,draw,h⟩ := postCritical_thinning D hg periods
  have eqn : ParentFactor (parentBits X) (ν : Measure (Ω × Keep.Bits)) := by
    intro g; filter_upwards [hπ.quasiMeasurePreserving.tendsto_ae (D.equivariant g)] with z he
    exact Prod.ext he rfl
  exact ⟨r,ν,hπ,h,law_of_handoff (Z := parentBits X) draw hg ((D.measurable.comp measurable_fst).prodMk measurable_snd) eqn h⟩

end
end E101.Camera
