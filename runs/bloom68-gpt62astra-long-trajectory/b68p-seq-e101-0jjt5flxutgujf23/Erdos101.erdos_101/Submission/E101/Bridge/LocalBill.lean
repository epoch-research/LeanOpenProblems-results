import Submission.E101.Bridge.LocalMass

/-! # Rerooting the physical bill and paying it using the crossing L¹ law -/
namespace E101.Bridge.Local
open Process Weld MeasureTheory Stationary Filter Finset
open scoped Classical ENNReal Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  (D : IsDrawing μ gap X) {Z : Role → Type} [∀ j, MeasurableSpace (Z j)] (M : StaticMarks μ X Z)
variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- A measure-level grid identity. Kept separate so the proof does not
expand either of the concrete enumerated kernels during a change of lab. -/
private theorem grid_measure {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {s : ℕ} (hs : 0 < s) (u : Weld.Tile) {F F' : Measure (MarkedCross A B)}
    (move : F' = F.map (crossShift (corner s u))) :
    F' (physicalTile s (0,0) ×ˢ Set.univ) = F (physicalTile s u ×ˢ Set.univ) := by
  have eqset : crossShift (A := A) (B := B) (corner s u) ⁻¹' (crossSquare s ×ˢ Set.univ) = physicalTile s u ×ˢ Set.univ := by
    ext p; exact and_congr (addr_iff hs u p.1).symm Iff.rfl
  rw [physicalTile_zero hs,move,Measure.map_apply (measurable_crossShift _) ((measurableSet_crossSquare _).prod MeasurableSet.univ),eqset]

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
private theorem grid_count {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (F : Ω → Measure (MarkedCross A B)) (J : Weld.Tile → Ω → ℝ≥0∞) {s : ℕ} (hs : 0 < s) (u : Weld.Tile)
    (pres : MeasurePreserving (fun z : Ω => corner s u +ᵥ z) μ μ)
    (eqn : ∀ᵐ z ∂μ, ∀ u, J u z = F z (physicalTile s u ×ˢ Set.univ))
    (move : ∀ᵐ z ∂μ, F (corner s u +ᵥ z) = (F z).map (crossShift (corner s u)))
    (fin : ∀ᵐ z ∂μ, F z (physicalTile s (0,0) ×ˢ Set.univ) < ∞) :
    ∀ᵐ z ∂μ, J u z = J (0,0) (corner s u +ᵥ z) ∧ J u z < ∞ := by
  filter_upwards [eqn,pres.quasiMeasurePreserving.tendsto_ae eqn,move,pres.quasiMeasurePreserving.tendsto_ae fin] with z h₁ h₂ hm hf
  have e := (h₁ u).trans (grid_measure hs u hm).symm
  exact ⟨e.trans (h₂ (0,0)).symm,e.trans_lt hf⟩

include M D in
omit [IsProbabilityMeasure μ] in
theorem pairMass_reroot (s : ℕ) (hs : 0 < s) : ∀ᵐ z ∂μ, ∀ u : Weld.Tile,
    pairMass s u (X z) = pairMass s (0,0) (X (corner s u +ᵥ z)) ∧ pairMass s u (X z) < ∞ := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  let F z := crossing (M.speed 0) (M.speed 1) (M.kernel D 0 z) (M.kernel D 1 z)
  have K := M.isStripKernel D 0; have H := M.isStripKernel D 1
  have sep := M.transverse 0 1 (by decide)
  apply ae_all_iff.mpr; intro u
  apply grid_count F (fun u z => pairMass s u (X z)) hs u (measurePreserving_vadd _ μ)
    ((pairMass_eq D M).mono fun _ eqn => eqn s) (K.ae_crossShift H sep _)
  rw [physicalTile_zero hs]; exact (K.ae_square_finite H sep).mono fun _ fin => fin _ _

include D M in
theorem integrable_bill (s : ℕ) (hs : 0 < s) : Integrable (fun z => bill s (0,0) (X z)) μ := by
  have K := M.isStripKernel D 0; have H := M.isStripKernel D 1
  obtain ⟨r,hr⟩ := crossSquare_bounded s
  have hi := K.integrable_local_crossings H (M.transverse 0 1 (by decide)) D.erg
    ((measurableSet_crossSquare (s:ℝ)).prod (MeasurableSet.univ (α := Z 0 × Z 1)))
    (D := r) (fun p hp => (hr _ hp.1).le)
  apply (integrable_const _).add
  apply Integrable.div_const; apply hi.congr
  filter_upwards [pairMass_eq D M] with z hz; simp [hz,physicalTile_zero hs,measureReal_def]

include M D in
/-- Uniform over *all* chart-dependent exceptional events. The rate is
fixed before the error and before the side. -/
theorem bill_rate : ∃ c ≥ (1:ℝ), ∀ γ > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ E : Set Ω,
    ∫ z in E, bill s (0,0) (X z) ∂μ ≤ c*μ.real E + γ := by
  have K := M.isStripKernel D 0; have H := M.isStripKernel D 1
  refine ⟨1+(crossIntensity (M.speed 0) (M.speed 1) (M.rho D 0) (M.rho D 1)).real Set.univ,le_add_of_nonneg_right measureReal_nonneg,fun γ hγ => ?_⟩
  filter_upwards [eventually_bad_crossing_bill K H (M.transverse 0 1 (by decide)) D.erg hγ,eventually_ge_atTop 1] with s bound hs E
  apply le_trans _ (bound E); apply le_of_eq; apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ := μ) (pairMass_eq D M)] with z hz
  simp only [bill,hz,physicalTile_zero hs,measureReal_def,sq,div_eq_inv_mul]

end
end E101.Bridge.Local
