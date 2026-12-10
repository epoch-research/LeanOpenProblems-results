import Submission.E101.Camera.BreadthDescent

/-! # Whole-row test on the unmasked parent of a touching selection

An incidental whole row in the span need not itself have been marked in
the first limiting incidence experiment. It too can drive rank descent. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Submodule Module Finset
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m d : ℕ} {M : Model k m μ gap X} {J : Finset Role}
variable {ν : ProbabilityMeasure (Ω × Keep.Bits)} (H : Selection M J d ν)

/-- Projection *before* discarding any rows. -/
def Selection.parent : Cut μ gap X where
  Base := Ω × Keep.Bits
  prob := ν
  π := Prod.fst
  projection := H.projection
  equivariant _ := .of_forall fun _ => rfl
  Y := X ∘ Prod.fst
  drawing := M.drawing.comap H.projection H.erg (fun _ => .of_forall fun _ => rfl)
  sub := .of_forall fun z => ⟨fun _ => true,by ext1 <;> simp [Code.mask,Code.live,Code.same]⟩

omit [IsProbabilityMeasure μ] in
/-- Test *all* parent rows, not just the rows used to generate the span. -/
theorem Selection.lower_of_parent_whole (pos : 0 < (ν : Measure (Ω × Keep.Bits)).real
    {z | (X z.1).live 0 = true ∧ ∀ j : Role, M.q z.1 (0,j) ∈ H.space z}) :
    ∃ B : Cut μ gap X, ∀ᵐ z ∂B.law, finrank k ((B.model M).carrier z) ≤ d := by
  let C := H.parent; let N := C.model M
  let P (z : Ω × Keep.Bits) p := (X z.1).live p = true ∧ ∀ j : Role, M.q z.1 (p,j) ∈ H.space z
  have mP p : Measurable fun z => P z p := (((measurable_pi_apply p).comp N.measurable_live).eq_const true).and
    (.forall fun a => (measurable_of_countable (fun x : V k m × Flat k m => x.1 ∈ x.2)).comp ((N.read (p,a)).prodMk H.measurable_space))
  have move (g : Cell) : ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), ∀ p, P (g +ᵥ z) p ↔ P z (g+p) := by
    have eqv : ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), X (g +ᵥ z.1) = Code.shift g (X z.1) := H.projection.quasiMeasurePreserving.tendsto_ae (M.drawing.equivariant g)
    have rays : ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), ∀ i, RayEq (M.q (g +ᵥ z.1) i) (M.move g z.1 (M.q z.1 (Code.moveFlag g i))) :=
      H.projection.quasiMeasurePreserving.tendsto_ae (M.transport g)
    filter_upwards [eqv,rays,H.space_move g] with z eqn h tr p
    change ((X (g +ᵥ z.1)).live p = true ∧ ∀ j : Role, M.q (g +ᵥ z.1) (p,j) ∈ H.space (g +ᵥ z)) ↔ _
    rw [eqn,Code.shift_live]; apply and_congr_right; intro _
    apply forall_congr'; intro j; rw [tr,ray_mem_iff (h (p,j))]
    exact ⟨fun ⟨v,hv,e⟩ => (M.move g z.1).injective e ▸ hv, fun hv => ⟨_,hv,rfl⟩⟩
  let B := rowCut N mP move (.of_forall fun _ _ h => h.1) pos
  refine ⟨C.comp B,?_⟩
  filter_upwards [H.bound] with z bound
  apply le_trans _ bound; apply Submodule.finrank_mono; apply rowSpan_le.mpr; intro p hp a _
  exact (mark_read.mp (Code.mask_live_iff.mp hp).1 : P z p).2 a

end
end E101.Camera.Breadth
