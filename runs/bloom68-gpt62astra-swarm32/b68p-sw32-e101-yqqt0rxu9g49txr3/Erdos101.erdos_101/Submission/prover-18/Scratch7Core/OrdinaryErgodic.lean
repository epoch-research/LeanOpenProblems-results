import Submission.OrdinaryRosterAPI29
import Submission.ErgodicComponent11

/-! # Choosing an ergodic law for an ordinary model

Only the measure changes. `C.model` uses the old layout, both *entire* name moves,
`M` and `Δ` by definitional equality, not just almost everywhere. A prescribed a.e.
property is selected **together** with cap liftability, all first moments and positive
cell intensity. No measurability of that property or absolute continuity of `C.law`
with respect to the old law is needed.

Use `D.exists_ergodic_countable hH` for the given countable action (in particular the
lattice), and `D.exists_ergodic_plane hH` for the given jointly Borel full plane action.
Neither conclusion is ergodicity for a different group.
-/

namespace Erdos101.Ordinary29.OrdinaryModel

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Put the unit cell and all slabs in a single countable family for disintegration. -/
private noncomputable def moment (L : Layout Ω) : ℕ → Ω → ℝ
  | 0, x => (L.cell x).card
  | n+1, x => (L.slab x n).card

private noncomputable def cellMass (L : Layout Ω) (x : Ω) : ℝ≥0∞ := (L.cell x).card

private theorem measurable_cellMass (L : Layout Ω) : Measurable (cellMass L) :=
  (measurable_of_countable (fun s : Finset ℕ => (s.card : ℝ≥0∞))).comp L.measurable_cell

private theorem pos_cellMass_iff (L : Layout Ω) {ν : Measure Ω}
    (hi : Integrable (fun x => ((L.cell x).card : ℝ)) ν) :
    0 < ∫⁻ x, cellMass L x ∂ν ↔ 0 < ∫ x, ((L.cell x).card : ℝ) ∂ν := by
  rw [← ENNReal.ofReal_pos, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  simp only [cellMass, ENNReal.ofReal_natCast]

variable {Γ : Type*} [AddGroup Γ] [MeasurableSpace Γ]
  [StandardBorelSpace Ω] [AddAction Γ Ω] {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Just the law and the measure-dependent certificates. The sample space and its
strict action are parameters, not part of the choice. -/
structure ErgodicComponent (D : OrdinaryModel v P) where
  law : Measure Ω
  probability : IsProbabilityMeasure law
  ergodic : ErgodicVAdd Γ Ω law
  preserving : ∀ g : Γ, MeasurePreserving (fun x : Ω => g +ᵥ x) law law
  finite_first : ∀ n : ℕ, Integrable (fun x => ((D.layout.slab x n).card : ℝ)) law
  integrable_cell : Integrable (fun x => ((D.layout.cell x).card : ℝ)) law
  positive_cell : 0 < ∫ x, ((D.layout.cell x).card : ℝ) ∂law
  cap_liftable : ∀ᵐ x ∂law, (D.layout.sample x).CapLift

attribute [instance] ErgodicComponent.probability ErgodicComponent.ergodic

/-- The literal f558 roster on the chosen law. All non-measure fields are copied. -/
def ErgodicComponent.model {D : OrdinaryModel v P} (C : D.ErgodicComponent) :
    OrdinaryModel v C.law :=
  { D with preserving := C.preserving, finite_first := C.finite_first,
           integrable_cell := C.integrable_cell, positive_cell := C.positive_cell,
           cap_liftable := C.cap_liftable }

/-- Unbundled existential interface if the consumer wants to bind `ν` and the actual
ordinary model separately. With `C.model` the displayed identifications are all `rfl`. -/
theorem ErgodicComponent.exists_model {D : OrdinaryModel v P} (C : D.ErgodicComponent)
    {H : Ω → Prop} (hH : ∀ᵐ x ∂C.law, H x) :
    ∃ (ν : Measure Ω) (p : IsProbabilityMeasure ν),
      letI := p
      ErgodicVAdd Γ Ω ν ∧ ∃ N : OrdinaryModel v ν,
        N.layout = D.layout ∧ HEq N.lineMove D.lineMove ∧ HEq N.eventMove D.eventMove ∧
        N.M = D.M ∧ N.Δ = D.Δ ∧ ∀ᵐ x ∂ν, H x :=
  ⟨C.law, C.probability, C.ergodic, C.model, rfl, HEq.rfl, HEq.rfl, rfl, rfl, hH⟩

private theorem integrable_moment (D : OrdinaryModel v P) : ∀ n, Integrable (moment D.layout n) P
  | 0 => D.integrable_cell
  | n+1 => D.finite_first n

private def componentOfTests (D : OrdinaryModel v P) (ν : Measure Ω) (hν : IsProbabilityMeasure ν)
    (hp : ∀ g : Γ, MeasurePreserving (fun x : Ω => g +ᵥ x) ν ν)
    (he : EC11.AEActionErgodic (fun (g : Γ) (x : Ω) => g +ᵥ x) ν)
    (hcap : ∀ᵐ x ∂ν, (D.layout.sample x).CapLift)
    (hI : ∀ n, Integrable (moment D.layout n) ν) (hmass : 0 < ∫⁻ x, cellMass D.layout x ∂ν) :
    D.ErgodicComponent where
  law := ν
  probability := hν
  ergodic := EC11.ergodicVAdd_of_measurePreserving_of_aeActionErgodic hp he
  preserving := hp
  finite_first n := hI (n+1)
  integrable_cell := hI 0
  positive_cell := (pos_cellMass_iff D.layout (hI 0)).mp hmass
  cap_liftable := hcap

/-- A component of a countable action with positive cell intensity. The strict test is
applied on the intersection of the good kernel events; an arbitrary ergodic component
need not have positive intensity. -/
theorem exists_ergodic_countable [Countable Γ] (D : OrdinaryModel v P) {H : Ω → Prop}
    (hH : ∀ᵐ x ∂P, H x) : ∃ C : D.ErgodicComponent, ∀ᵐ x ∂C.law, H x := by
  let T (g : Γ) (x : Ω) := g +ᵥ x
  have hI : ∀ᵐ x ∂P, ∀ n, Integrable (moment D.layout n) (EC11.invKernel T P x) :=
    ae_all_iff.mpr fun n => (integrable_moment D n).condExpKernel_ae
  obtain ⟨x, ⟨⟨hp, he⟩, hCH, hIx⟩, hm⟩ := EC11.exists_invKernel_test T P
    ((EC11.ae_ergodic_components_add P T (zero_vadd Γ) add_vadd D.preserving).and
      ((EC11.ae_transfer T P (D.cap_liftable.and hH)).and hI))
    _ (measurable_cellMass D.layout) ((pos_cellMass_iff D.layout D.integrable_cell).mpr D.positive_cell)
  exact ⟨componentOfTests D _ inferInstance hp he (hCH.mono fun _ h => h.1) hIx hm,
    hCH.mono fun _ h => h.2⟩

/-- A component for the *full* plane action. This uses the jointly Borel plane selector
(which passes through rational translations), not a claim of full stationarity for an
integer-lattice component. In particular `v` can be `AddMonoidHom.id Plane`. -/
theorem exists_ergodic_plane [AddAction Plane Ω] {v : Plane →+ Plane} (D : OrdinaryModel v P)
    {H : Ω → Prop} (hH : ∀ᵐ x ∂P, H x) : ∃ C : D.ErgodicComponent, ∀ᵐ x ∂C.law, H x := by
  obtain ⟨ν, hν, hp, he, hCH, hI, hm⟩ := EC11.exists_ergodic_plane
    (fun (g : Plane) (x : Ω) => g +ᵥ x) P D.joint (zero_vadd Plane) add_vadd D.preserving
    _ (measurable_cellMass D.layout) ((pos_cellMass_iff D.layout D.integrable_cell).mpr D.positive_cell)
    (D.cap_liftable.and hH) (moment D.layout) (integrable_moment D)
  exact ⟨componentOfTests D ν hν hp he (hCH.mono fun _ h => h.1) hI hm,
    hCH.mono fun _ h => h.2⟩

end Erdos101.Ordinary29.OrdinaryModel
