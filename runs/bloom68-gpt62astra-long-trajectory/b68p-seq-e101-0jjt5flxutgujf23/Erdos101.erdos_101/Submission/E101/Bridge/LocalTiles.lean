import Submission.E101.Bridge.LocalData

/-! # The same local data at every translated tile

`G` and `Y` are measurable observables, not just predicates on a particular
finite crop. `At` holds simultaneously on all tiles, so the finite bank or
halo may be selected afterwards. -/
namespace E101.Bridge.Local
open Camera Weld Arithmetic Process Stationary MeasureTheory Filter Finset
open scoped Classical ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ}
namespace Data
variable (d : Data L A a B ε β s)

abbrev cat := listCatalogue d.menu

-- Explicit `d` arguments allow field notation and fix the side and strip.
abbrev key (_d : Data L A a B ε β s) := Local.key L A s
abbrev num (_d : Data L A a B ε β s) := Local.num X A s
abbrev frame (_d : Data L A a B ε β s) := Local.frame L s

def G (z : Ω) (u : Weld.Tile) : Bool := decide (corner s u +ᵥ z ∈ d.pass)

def Y (u : Weld.Tile) (z : Ω) : ℝ := d.passᶜ.indicator (fun y => bill s (0,0) (X y)) (corner s u +ᵥ z)

theorem good_iff (z : Ω) (u : Weld.Tile) : d.G z u = true ↔ corner s u +ᵥ z ∈ d.pass := by simp [G]

theorem member_at {z : Ω} {u : Weld.Tile} (hu : d.G z u = true) : d.key z u ∈ d.menu := d.member _ ((d.good_iff z u).1 hu)

variable [MeasurableConstVAdd Cell Ω]

theorem measurable_G (u : Weld.Tile) : Measurable (fun z => d.G z u) :=
  Measurable.ite (d.measurable_pass.preimage (measurable_const_vadd _)) measurable_const measurable_const

theorem measurable_G_pair : Measurable (fun p : Ω × Weld.Tile => d.G p.1 p.2) := measurable_from_prod_countable_left d.measurable_G

theorem measurable_key (u : Weld.Tile) : @Measurable _ _ _ ⊤ (fun z => d.key z u) :=
  (measurable_rootKey L A s).comp (measurable_const_vadd _)

theorem measurable_num (u : Weld.Tile) (i : Flag) : Measurable (fun z => d.num z u i) := by
  let g := corner s u
  have old : Measurable fun z => receive g (X z) i :=
    (measurable_repOf _).comp ((Code.measurable_shift _).comp L.drawing.measurable)
  exact (measurable_of_countable (Function.uncurry number)).comp
    (((measurable_strip _).comp (L.drawing.measurable.comp (measurable_const_vadd g))).prodMk old)

theorem measurable_Y (u : Weld.Tile) : Measurable (d.Y u) :=
  (((measurable_bill _ _).comp L.drawing.measurable).indicator d.measurable_pass.compl).comp (measurable_const_vadd _)

theorem integrable_Y (u : Weld.Tile) : Integrable (d.Y u) μ := by
  let _ := (pairInvariant_iff_z2 μ).mp L.drawing.erg.toPairInvariant
  exact (measurePreserving_vadd (corner s u) μ).integrable_comp_of_integrable (d.integrable.indicator d.measurable_pass.compl)

theorem mean_Y (u : Weld.Tile) : ∫ z, d.Y u z ∂μ ≤ β := by
  let _ := (pairInvariant_iff_z2 μ).mp L.drawing.erg.toPairInvariant
  unfold Y; rw [(measurePreserving_vadd (corner s u) μ).integral_comp (MeasurableEquiv.vadd _).measurableEmbedding,
    integral_indicator d.measurable_pass.compl]; exact d.badCost

omit [MeasurableConstVAdd Cell Ω] in
theorem Y_nonneg (u : Weld.Tile) (z : Ω) : 0 ≤ d.Y u z := by
  apply Set.indicator_nonneg; exact fun _ _ => zero_le_one.trans (one_le_bill ..)

/-- Valid on a common conull set. Slot bijectivity refers to *every* wire
in the full translated physical strip, whether or not witnessed in a row. -/
structure At (d : Data L A a B ε β s) (z : Ω) : Prop where
  valid : Valid gap (X z)
  loc : LocallyFinite (X z)
  geom : Geometry (X z) (L.view z)
  slots : ∀ u, Set.BijOn (d.num z u) (wires A s u (X z)) (range (d.key z u).1)
  literal : ∀ u, ∀ i ∈ wires A s u (X z), entry (d.key z u) (d.num z u i) =
    (L.view (corner s u +ᵥ z)).q (receive (corner s u) (X z) i)
  placed : ∀ u, ∀ i ∈ wires A s u (X z), ∃ c : k, c ≠ 0 ∧ (L.view z).q i =
    c • (d.frame z u : Matrix (Fin m) (Fin m) k).mulVec (entry (d.key z u) (d.num z u i))
  width : ∀ u, d.G z u = true → ((wires A s u (X z)).card:ℝ) ≤ B*s
  density : ∀ u, d.G z u = true → 2*a*s^2 ≤ ((rows s u (X z)).card:ℝ)
  finiteMass : ∀ u, pairMass s u (X z) < ∞
  cost_eq : ∀ u, d.Y u z = if d.G z u then 0 else bill s u (X z)

theorem ae_tiles : ∀ᵐ z ∂μ, d.At z := by
  filter_upwards [L.drawing.valid,L.drawing.locallyFinite,L.geometry,chart_tiles L A s,d.reroot,ae_all_iff.mpr L.drawing.equivariant]
    with z v loc geom charts reroot shift
  refine ⟨v,loc,geom,fun u => (charts u).1,fun u => (charts u).2.1,fun u => (charts u).2.2,?_,?_,fun u => (reroot u).2,?_⟩
  · intro u hu
    have eqn := (charts u).1.ncard_eq
    simp only [Set.ncard_coe_finset,card_range] at eqn
    rw [eqn]; exact d.width _ ((d.good_iff _ _).1 hu)
  · intro u hu; have h := d.density _ ((d.good_iff _ _).1 hu)
    rw [shift] at h
    rwa [← rows_shift d.hs,card_image_of_injective _ (add_right_injective _)]
  · intro u; by_cases h : corner s u +ᵥ z ∈ d.pass
    · simp [Y,G,h]
    · simp [Y,G,h,bill,(reroot u).1]

include d in
/-- The strip for the **whole central crop** grows linearly with physical
side. Uniform over deterministic centers, with the same `B` as at a tile.
This is not a sum of local arities. -/
theorem central_strip {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ R : ℕ in atTop, ∀ o : Weld.Tile,
    μ.real {z | B*(side s R) < ((wires (2*(2*(R:ℝ)+1)) s o (X z)).card:ℝ)} < γ := by
  let _ := (pairInvariant_iff_z2 μ).mp L.drawing.erg.toPairInvariant
  have grow : Tendsto (side s) atTop atTop := tendsto_atTop_mono (fun R => (show R ≤ 2*R+1 by omega).trans
    (Nat.le_mul_of_pos_right _ d.hs)) tendsto_id
  filter_upwards [grow.eventually (d.largeStrip γ hγ)] with R hR o
  let g := corner s o; let n := side s R
  let E := {z | B*(n:ℝ) < ((strip (A*n) (X z)).card:ℝ)}
  have mE : MeasurableSet E := measurableSet_lt measurable_const ((measurable_of_countable (fun U : Finset Flag => (U.card:ℝ))).comp ((measurable_strip _).comp L.drawing.measurable))
  apply lt_of_le_of_lt (b := μ.real ((g +ᵥ ·) ⁻¹' E)) _ ((measurePreserving_vadd g μ).measureReal_preimage mE.nullMeasurableSet ▸ hR)
  apply real_mono_ae; filter_upwards [L.drawing.valid,L.drawing.locallyFinite,L.drawing.equivariant g,
    (measurePreserving_vadd g μ).quasiMeasurePreserving.tendsto_ae L.drawing.locallyFinite] with z valid loc hx newLoc h
  change LocallyFinite (X (g +ᵥ z)) at newLoc
  let width := 2*(2*(R:ℝ)+1)
  have eqn := (strip_receive (A := width) valid.nameLaw loc o (hx ▸ newLoc)).ncard_eq
  simp only [Set.ncard_coe_finset] at eqn
  change (wires width s o (X z)).card = (strip (width*s) (Code.shift g (X z))).card at eqn
  rw [← hx] at eqn
  have mono : strip (width*s) (X (g +ᵥ z)) ⊆ strip (A*n) (X (g +ᵥ z)) := by
    intro i hi; obtain ⟨rep,small⟩ := (mem_strip newLoc _ _).mp hi
    have le : width*s ≤ A*n := by
      have := mul_le_mul_of_nonneg_right d.hA (Nat.cast_nonneg (α := ℝ) n)
      simpa [n,side,width,mul_assoc] using this
    exact (mem_strip newLoc _ _).mpr ⟨rep,small.trans le⟩
  change B*(n:ℝ) < ((wires width s o (X z)).card:ℝ) at h
  exact h.trans_le (Nat.cast_le.mpr (eqn.le.trans (card_le_card mono)))

end Data
end
end E101.Bridge.Local
