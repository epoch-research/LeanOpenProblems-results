import Submission.OrdinaryRosterAPI29

/-!
# Change of measured base for an ordinary named line layout

A factor map of pmp observers (even over a change of observer group) lifts the entire
finite-stencil model without changing any line, event, or name.  Ergodicity is not needed;
it is the caller's task to choose a suitable component when ergodicity is required.
-/

namespace Erdos101.Ordinary29
open Function Set Filter MeasureTheory
noncomputable section
variable {Γ G Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Read all ordinary data at the factor point, drawing no new names. -/
def Layout.pullback (D : Layout Ω) (p : Y → Ω) (hp : Measurable p) : Layout Y where
  line := D.line ∘ p
  event := D.event ∘ p
  m := D.m ∘ p
  b := D.b ∘ p
  u := D.u ∘ p
  slot := D.slot ∘ p
  pos := D.pos ∘ p
  edge := D.edge ∘ p
  hline i := hp (D.hline i)
  hevent e := hp (D.hevent e)
  hm i := (D.hm i).comp hp
  hb i := (D.hb i).comp hp
  hu i := (D.hu i).comp hp
  hslot i := (D.hslot i).comp hp
  hpos e := (D.hpos e).comp hp
  hedge e j := (D.hedge e j).comp hp
  live y := D.live (p y)
  finiteLines y := D.finiteLines (p y)
  finiteEvents y := D.finiteEvents (p y)

namespace Layout
variable (D : Layout Ω) (p : Y → Ω) (hp : Measurable p) (y : Y)
@[simp] theorem sample_pullback : (D.pullback p hp).sample y = D.sample (p y) := rfl
@[simp] theorem slab_pullback (R : ℝ) : (D.pullback p hp).slab y R = D.slab (p y) R := rfl
@[simp] theorem box_pullback (R : ℝ) : (D.pullback p hp).box y R = D.box (p y) R := rfl
@[simp] theorem cell_pullback : (D.pullback p hp).cell y = D.cell (p y) := rfl
end Layout

variable [AddGroup Γ] [AddGroup G] [MeasurableSpace Γ] [MeasurableSpace G] [AddAction Γ Ω] [AddAction G Y]

/-- Pull a total old-to-new name permutation to the new observer action. -/
def NameMove.pullback {L : Ω → Set ℕ} (N : NameMove (Γ := Γ) L)
    (χ : G →+ Γ) (hχ : Measurable χ) (p : Y → Ω) (hp : Measurable p)
    (heq : ∀ g y, p (g +ᵥ y) = χ g +ᵥ p y) : NameMove (Γ := G) (L ∘ p) where
  perm g y := N.perm (χ g) (p y)
  joint i := (N.joint i).comp ((hχ.comp measurable_fst).prodMk (hp.comp measurable_snd))
  zero y i := by simpa using N.zero (p y) i
  add g h y i := by rw [map_add, heq, N.add]
  live g y i := by simpa only [comp_apply,heq] using N.live (χ g) (p y) i

variable [StandardBorelSpace Ω] [StandardBorelSpace Y]
variable {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]
variable {Q : Measure Y} [IsProbabilityMeasure Q]

/-- The full ordinary model on any strict pmp factor extension. All samples, finite rosters,
cap-approximability assertions and local intensity statistics are the same as on the factor.
The observer displacement on the extension is `v.comp χ`, so the construction also restricts
a real observer model to its integer subgroup when actions and factor law are supplied. -/
def OrdinaryModel.pullbackAlong (D : OrdinaryModel v P) (χ : G →+ Γ) (hχ : Measurable χ)
    (p : Y → Ω) (hp : MeasurePreserving p Q P) (heq : ∀ g y, p (g +ᵥ y) = χ g +ᵥ p y)
    (hm : Measurable (fun z : G × Y ↦ z.1 +ᵥ z.2))
    (hQ : ∀ g : G, MeasurePreserving (fun y : Y ↦ g +ᵥ y) Q Q) : OrdinaryModel (v.comp χ) Q where
  layout := D.layout.pullback p hp.measurable
  joint := hm
  preserving := hQ
  lineMove := D.lineMove.pullback χ hχ p hp.measurable heq
  eventMove := D.eventMove.pullback χ hχ p hp.measurable heq
  m_cov g y i hi := by
    change D.layout.m (p (g +ᵥ y)) _ = _
    rw [heq]; exact D.m_cov (χ g) (p y) i hi
  b_cov g y i hi := by
    change D.layout.b (p (g +ᵥ y)) _ = _
    rw [heq]; exact D.b_cov (χ g) (p y) i hi
  u_cov g y i hi := by
    change D.layout.u (p (g +ᵥ y)) _ = _
    rw [heq]; exact D.u_cov (χ g) (p y) i hi
  slot_cov g y i hi := by
    change D.layout.slot (p (g +ᵥ y)) _ = _
    rw [heq]; exact D.slot_cov (χ g) (p y) i hi
  pos_cov g y e he := by
    change D.layout.pos (p (g +ᵥ y)) _ = _
    rw [heq]; exact D.pos_cov (χ g) (p y) e he
  edge_cov g y e he k := by
    change D.layout.edge (p (g +ᵥ y)) _ k = _
    rw [heq]; exact D.edge_cov (χ g) (p y) e he k
  M := D.M
  Δ := D.Δ
  gap_pos := D.gap_pos
  bound y := D.bound (p y)
  gap y := D.gap (p y)
  simple y := D.simple (p y)
  distinct_sites y := D.distinct_sites (p y)
  types y := D.types (p y)
  meet y := D.meet (p y)
  finite_first n := hp.integrable_comp_of_integrable (D.finite_first n)
  integrable_cell := hp.integrable_comp_of_integrable D.integrable_cell
  positive_cell := by
    change 0 < ∫ y, ((D.layout.cell (p y)).card : ℝ) ∂Q
    have hi : AEStronglyMeasurable (fun x ↦ ((D.layout.cell x).card : ℝ)) (Q.map p) := by
      rw [hp.map_eq]; exact D.integrable_cell.aestronglyMeasurable
    rw [← integral_map hp.aemeasurable hi, hp.map_eq]
    exact D.positive_cell
  cap_liftable := hp.quasiMeasurePreserving.ae (p := fun x ↦ (D.layout.sample x).CapLift) D.cap_liftable

/-- Same group and displacement on both sides. -/
abbrev OrdinaryModel.pullback [AddAction Γ Y] (D : OrdinaryModel v P)
    (p : Y → Ω) (hp : MeasurePreserving p Q P) (heq : ∀ g : Γ, ∀ y, p (g +ᵥ y) = g +ᵥ p y)
    (hm : Measurable (fun z : Γ × Y ↦ z.1 +ᵥ z.2))
    (hQ : ∀ g : Γ, MeasurePreserving (fun y : Y ↦ g +ᵥ y) Q Q) : OrdinaryModel v Q :=
  pullbackAlong D (AddMonoidHom.id Γ) measurable_id p hp heq hm hQ
end
end Erdos101.Ordinary29
