import Submission.E101.Camera.BreadthSelection
import Submission.E101.Process.MarkedMarginal

/-! # Competitors for integer rank descent

A competitor remembers an actual probability-preserving extension and a
whole-row thinning, not just an abstract model of lower rank. Composing
competitors preserves the named camera readings in their original chart.
The `Site` base action is strict; factor equations, lifts, and inclusions
are only a.e. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Function
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m : ℕ}

structure Cut (μ : Measure Ω) (gap : ℝ) (X : Ω → Code) where
  Base : Type
  [ms : MeasurableSpace Base]
  [std : StandardBorelSpace Base]
  [action : AddAction Cell Base]
  [mact : MeasurableConstVAdd Cell Base]
  prob : ProbabilityMeasure Base
  π : Base → Ω
  projection : MeasurePreserving π (prob : Measure Base) μ
  equivariant (g : Cell) : ∀ᵐ z ∂(prob : Measure Base), π (g +ᵥ z) = g +ᵥ π z
  Y : Base → Code
  drawing : IsDrawing (prob : Measure Base) gap Y
  sub : ∀ᵐ z ∂(prob : Measure Base), ∃ b : Keep.Bits, Y z = (X (π z)).mask b

attribute [instance] Cut.ms Cut.std Cut.action Cut.mact
namespace Cut
variable (C : Cut μ gap X)
abbrev law := (C.prob : Measure C.Base)

def model (M : Model k m μ gap X) : Model k m C.law gap C.Y where
  drawing := C.drawing
  q z := M.q (C.π z)
  read i := (M.read i).comp C.projection.measurable
  move g z := M.move g (C.π z)
  measurable_move g := (M.measurable_move g).comp C.projection.measurable
  transport g := by
    filter_upwards [C.equivariant g,C.projection.quasiMeasurePreserving.tendsto_ae (M.transport g)] with z e h
    rw [e]; exact h
  names := by
    filter_upwards [C.sub,C.projection.quasiMeasurePreserving.tendsto_ae M.names] with z ⟨b,h⟩ named i j hi hj
    rw [h] at hi hj ⊢
    rw [Code.mask_same_of_keep (Code.mask_live_iff.mp hi).1 (Code.mask_live_iff.mp hj).1]
    exact named i j (Code.mask_live_iff.mp hi).2 (Code.mask_live_iff.mp hj).2
  pairs := by
    filter_upwards [C.sub,C.projection.quasiMeasurePreserving.tendsto_ae M.pairs] with z ⟨b,h⟩ H p hp
    exact H p (Code.mask_live_iff.mp (h ▸ hp)).2
  centers := by
    filter_upwards [C.sub,C.projection.quasiMeasurePreserving.tendsto_ae M.centers] with z ⟨b,h⟩ H p t hp ht
    exact H p t (Code.mask_live_iff.mp (h ▸ hp)).2 (Code.mask_live_iff.mp (h ▸ ht)).2

omit [Countable k] in
theorem carrier_le (M : Model k m μ gap X) : ∀ᵐ z ∂C.law, (C.model M).carrier z ≤ M.carrier (C.π z) := by
  filter_upwards [C.sub] with z ⟨b,h⟩; apply rowSpan_le.mpr; intro p hp a ha
  exact mem_rowSpan (q := M.q _) (b := (X (C.π z)).live) (p := p) (Code.mask_live_iff.mp (h ▸ hp)).2 ha

def comp (B : Cut C.law gap C.Y) : Cut μ gap X where
  Base := B.Base
  prob := B.prob
  π := C.π ∘ B.π
  projection := C.projection.comp B.projection
  equivariant g := by
    filter_upwards [B.equivariant g,B.projection.quasiMeasurePreserving.tendsto_ae (C.equivariant g)] with z hb hc
    change C.π (B.π _) = _; rw [hb,hc]; rfl
  Y := B.Y
  drawing := B.drawing
  sub := by
    filter_upwards [B.sub,B.projection.quasiMeasurePreserving.tendsto_ae C.sub] with z ⟨b,h⟩ ⟨c,e⟩
    refine ⟨fun p => b p && c p,?_⟩; rw [h,e]; apply Prod.ext
    · funext p; simp only [Code.mask,Code.live,Bool.and_assoc]; rfl
    · funext i; simp only [Code.mask,Code.same,Function.comp_apply,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

def refl (D : IsDrawing μ gap X) : Cut μ gap X where
  Base := Ω
  prob := ⟨μ,inferInstance⟩
  π := id
  projection := MeasurePreserving.id _
  equivariant _ := .of_forall fun _ => rfl
  Y := X
  drawing := D
  sub := .of_forall fun z => ⟨fun _ => true,by ext1 <;> simp [Code.mask,Code.live,Code.same]⟩

def mask (D : IsDrawing μ gap X) {b : Ω → Keep.Bits} (mb : Measurable b)
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z))
    (hl : ∀ᵐ z ∂μ, ∀ p, b z p = true → (X z).live p = true) (ha : 0 < μ.real {z | b z 0 = true}) : Cut μ gap X where
  Base := Ω
  prob := ⟨μ,inferInstance⟩
  π := id
  projection := MeasurePreserving.id _
  equivariant _ := .of_forall fun _ => rfl
  Y z := (X z).mask (b z)
  drawing := D.mask mb he hl ((Keep.integral_score_eq_real mb).symm ▸ ha)
  sub := .of_forall fun z => ⟨b z,rfl⟩

end Cut

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] {M : Model k m μ gap X}
variable {J : Finset Role} {d : ℕ} {ν : ProbabilityMeasure (Ω × Keep.Bits)}

def Selection.cut (H : Selection M J d ν) : Cut μ gap X where
  Base := Ω × Keep.Bits
  prob := ν
  π := Prod.fst
  projection := H.projection
  equivariant _ := .of_forall fun _ => rfl
  Y z := (X z.1).mask z.2
  drawing := (M.drawing.comap H.projection H.erg (fun _ => .of_forall fun _ => rfl)).mask measurable_snd
    (fun _ => .of_forall fun _ => rfl) H.live ((Keep.integral_score_eq_real (μ := (ν : Measure (Ω × Keep.Bits))) (k := Prod.snd) measurable_snd).symm ▸ H.active)
  sub := .of_forall fun z => ⟨z.2,rfl⟩

omit [Countable k] [IsProbabilityMeasure μ] in
theorem Selection.cut_span (H : Selection M J d ν) : ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)),
    (H.cut.model M).carrier z = rowSpan (M.q z.1) z.2 Finset.univ := by
  filter_upwards [H.live] with z hl
  have eqn : ((X z.1).mask z.2).live = z.2 := by funext p; cases h : z.2 p <;> simp [h,hl p]
  exact congrArg (fun b => rowSpan (M.q z.1) b Finset.univ) eqn

omit [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem Model.rank (M : Model k m μ gap X) : ∃ r : ℕ, ∀ᵐ z ∂μ, finrank k (M.carrier z) = r := by
  let f z := finrank k (M.carrier z)
  have mf : Measurable f := (measurable_of_countable (fun S : Flat k m => finrank k S)).comp M.measurable_carrier
  have inv (g : Cell) : f ∘ (g +ᵥ ·) =ᵐ[μ] f := (M.carrier_move g).mono fun z h => by
    change finrank k (M.carrier (g +ᵥ z)) = _; rw [h,LinearEquiv.finrank_map_eq]
  exact M.drawing.erg.ae_eq_const mf (inv _) (inv _)

/-- Minimum over *all* extensions with actual positive whole-row thinnings.
Any further such experiment can be composed with the chosen competitor. -/
theorem minimize (M : Model k m μ gap X) : ∃ (C : Cut μ gap X) (r : ℕ),
    (∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) = r) ∧ ∀ (B : Cut μ gap X) (t : ℕ),
    (∀ᵐ z ∂B.law, finrank k ((B.model M).carrier z) ≤ t) → r ≤ t := by
  let P r := ∃ C : Cut μ gap X, ∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) = r
  have ex : ∃ r, P r := by
    let C := Cut.refl M.drawing
    obtain ⟨r,hr⟩ := (C.model M).rank; exact ⟨r,C,hr⟩
  obtain ⟨C,hC⟩ := Nat.find_spec ex
  refine ⟨C,Nat.find ex,hC,fun B t ht => ?_⟩
  obtain ⟨s,hs⟩ := (B.model M).rank; obtain ⟨z,e,h⟩ := (hs.and ht).exists
  exact (Nat.find_min' ex (show P s from ⟨B,hs⟩)).trans (e ▸ h)

end
end E101.Camera.Breadth
