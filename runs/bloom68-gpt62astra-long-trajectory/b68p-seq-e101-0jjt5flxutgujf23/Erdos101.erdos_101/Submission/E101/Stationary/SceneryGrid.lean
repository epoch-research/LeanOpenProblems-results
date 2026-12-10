import Submission.E101.Stationary.SceneryWindow

/-! # The atomic lattice law, exactly a rounded-window cell interpolation -/
namespace E101.Stationary.Scenery
open MeasureTheory Filter Topology TopologicalSpace Function Set Finset
open scoped ENNReal NNReal
noncomputable section

def cell (R : ℝ) (q : Plane) : Site := (⌊q.1 * R⌋, ⌊q.2 * R⌋)
@[fun_prop] theorem measurable_cell (R : ℝ) : Measurable (cell R) := by unfold cell; fun_prop

def Window.site (W : Window) (R : ℝ) (i j : ℕ) : Site := W.start R + ((i:ℤ),(j:ℤ))

/-- The actual macro-coordinate of an atom (not a random point of its cell). -/
def location (R : ℝ) (p : Site) : Plane := ((p.1:ℝ)/R,(p.2:ℝ)/R)

private theorem axis_index (I : Interval) {R : ℝ} (hR : 0 < R) (p : ℤ) : (p:ℝ)/R ∈ Set.Ico (I.1.1:ℝ) (I.1.2:ℝ) ↔
    ∃ i : ℕ, i < sideAt I.1.1 I.1.2 R ∧ startAt I.1.1 R + i = p := by
  simp only [Set.mem_Ico, le_div_iff₀ hR, div_lt_iff₀ hR, mul_comm _ R, ← Int.ceil_le, ← Int.lt_ceil]
  change startAt I.1.1 R ≤ p ∧ p < startAt I.1.2 R ↔ _
  have he := start_add_side I hR.le
  constructor
  · intro h; exact ⟨(p-startAt I.1.1 R).toNat, by omega, by omega⟩
  · rintro ⟨i,hi,he'⟩; omega

/-- No missing or extra boundary points at arbitrary positive real scales. -/
theorem location_mem_region_iff (W : Window) {R : ℝ} (hR : 0 < R) (p : Site) : location R p ∈ W.region ↔
    ∃ i < W.width R, ∃ j < W.height R, W.site R i j = p := by
  change _ ∈ Set.Ico _ _ ∧ _ ∈ Set.Ico _ _ ↔ _
  dsimp only [location]
  rw [axis_index W.1 hR p.1, axis_index W.2 hR p.2]
  constructor
  · rintro ⟨⟨i,hi,he⟩,j,hj,hf⟩; exact ⟨i,hi,j,hj,Prod.ext he hf⟩
  · rintro ⟨i,hi,j,hj,rfl⟩; exact ⟨⟨i,hi,rfl⟩,j,hj,rfl⟩

theorem Window.site_injective (W : Window) (R : ℝ) : Injective (fun ij : ℕ × ℕ => W.site R ij.1 ij.2) := by
  intro a b h
  have he := add_left_cancel (show W.start R + ((a.1:ℤ),(a.2:ℤ)) = W.start R + ((b.1:ℤ),(b.2:ℤ)) from h)
  exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst he)) (Int.ofNat_inj.mp (congrArg Prod.snd he))

def mass (R : ℝ) : ℝ≥0 := ⟨(R:ℝ)⁻¹ ^ 2, by positivity⟩

/-- Atoms are at the indicated sites in `[R a,R b) × [R c,R d)`, with
weight `1/R²`, not the reciprocal of the rounded cardinality. -/
def areaLaw {Y : Type*} [MeasurableSpace Y] (W : Window) (R : ℝ) (z : Site → Y) : Measure Y :=
  mass R • ∑ i ∈ range (W.width R), ∑ j ∈ range (W.height R), Measure.dirac (z (W.site R i j))

instance {Y : Type*} [MeasurableSpace Y] (W : Window) (R : ℝ) (z : Site → Y) : IsFiniteMeasure (areaLaw W R z) := by
  unfold areaLaw; infer_instance

theorem integrable_areaLaw {Y E : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [NormedAddCommGroup E]
    (W : Window) (R : ℝ) (z : Site → Y) (f : Y → E) : Integrable f (areaLaw W R z) := by
  unfold areaLaw
  apply Integrable.smul_measure_nnreal (ε := E)
  exact integrable_finsetSum_measure.mpr fun _ _ => integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by finiteness)

theorem map_areaLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (W : Window) (R : ℝ) (z : Site → X)
    {f : X → Y} (hf : Measurable f) : (areaLaw W R z).map f = areaLaw W R (f ∘ z) := by
  unfold areaLaw; rw [Measure.map_smul]
  simp only [← Measure.mapₗ_apply_of_measurable hf, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf, comp_apply]

theorem integral_areaLaw {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : Window) (R : ℝ) (z : Site → Y) (f : Y → ℝ) : ∫ y, f y ∂areaLaw W R z =
      (mass R : ℝ) * ∑ i ∈ range (W.width R), ∑ j ∈ range (W.height R), f (z (W.site R i j)) := by
  simp only [areaLaw, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure fun _ _ => integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by finiteness)]
  apply sum_congr rfl; intro i _
  rw [integral_finsetSum_measure fun _ _ => integrable_dirac (by finiteness)]
  simp only [integral_dirac]

private def axis (s : ℤ) (w : ℕ) (R : ℝ) := Set.Ico ((s:ℝ)/R) (((s:ℝ)+w)/R)
private def axisLaw (s : ℤ) (w : ℕ) := ∑ i ∈ range w, Measure.dirac (s+(i:ℤ))
private theorem map_axis (s : ℤ) (w : ℕ) (R : ℝ) (hR : 0 < R) :
    (volume.restrict (axis s w R)).map (fun t => ⌊t*(R:ℝ)⌋) = ENNReal.ofReal (R:ℝ)⁻¹ • axisLaw s w := by
  have h : 0 < R := hR
  induction w with
  | zero => simp [axis, axisLaw]
  | succ w ih =>
    let a := ((s:ℝ)+w)/R
    let b := ((s:ℝ)+w+1)/R
    let U := Set.Ico a b
    have hu : axis s (w+1) R = axis s w R ∪ U := by
      dsimp [axis, U, a, b]; rw [Set.Ico_union_Ico_eq_Ico]
      · push_cast; rw [add_assoc]
      · apply div_le_div_of_nonneg_right _ h.le; linarith
      · apply div_le_div_of_nonneg_right _ h.le; linarith
    rw [hu, Measure.restrict_union (show Disjoint (axis s w R) U from Set.Ico_disjoint_Ico_same) (show MeasurableSet U from measurableSet_Ico), Measure.map_add _ _ (by fun_prop), ih]
    have he : (volume.restrict U).map (fun t => ⌊t*(R:ℝ)⌋) = (volume.restrict U).map (fun _ => s+(w:ℤ)) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet U from measurableSet_Ico)] with t ht
      apply Int.floor_eq_iff.mpr
      exact ⟨by simpa [a] using (div_le_iff₀ h).mp ht.1, by simpa [b] using (lt_div_iff₀ h).mp ht.2⟩
    rw [he, Measure.map_const, Measure.restrict_apply_univ, Real.volume_Ico]
    have hab : b-a = (R:ℝ)⁻¹ := by dsimp [a,b]; ring
    simp only [hab, axisLaw, sum_range_succ, smul_add]

private theorem prod_axisLaw (s t : ℤ) (w d : ℕ) : (axisLaw s w).prod (axisLaw t d) =
    ∑ i ∈ range w, ∑ j ∈ range d, Measure.dirac (s+(i:ℤ), t+(j:ℤ)) := by
  have (a : ℤ) : (Measure.dirac a).prod (axisLaw t d) = ∑ j ∈ range d, Measure.dirac (a,t+(j:ℤ)) := by
    rw [Measure.dirac_prod, axisLaw, ← Measure.mapₗ_apply_of_measurable measurable_prodMk_left, map_sum]
    simp only [Measure.mapₗ_apply_of_measurable measurable_prodMk_left, Measure.map_dirac' measurable_prodMk_left]
  have : IsFiniteMeasure (axisLaw t d) := by unfold axisLaw; infer_instance
  induction w with
  | zero => simp [axisLaw]
  | succ w ih =>
    have : IsFiniteMeasure (axisLaw s w) := by unfold axisLaw; infer_instance
    rw [show axisLaw s (w+1) = axisLaw s w + Measure.dirac (s+(w:ℤ)) from sum_range_succ .., Measure.add_prod, ih, sum_range_succ]; congr 1; apply_assumption

private theorem axis_rounded (I : Interval) (g : ℤ) (R : ℝ) (hR : 0 < R) : Set.Ico (edge I.1.1 g R) (edge I.1.2 g R) =
    axis (startAt I.1.1 R + g) (sideAt I.1.1 I.1.2 R) R := by
  unfold axis edge; congr 2; push_cast
  have h := congrArg (fun z : ℤ => (z:ℝ)) (start_add_side I hR.le); push_cast at h; linarith

/-- Exact identity of measures, including boundary lattice points. `g` is a
fixed microscopic shift of the summation indices. -/
theorem map_cell_rounded {Y : Type*} [MeasurableSpace Y] (W : Window) (g : Site) (R : ℝ) (hR : 0 < R) (z : Site → Y) :
    (volume.restrict (W.rounded g R)).map (z ∘ cell R) = areaLaw W R (fun p => z (g+p)) := by
  have hz : Measurable z := measurable_of_countable z
  rw [← Measure.map_map hz (measurable_cell _), Window.rounded, rect, axis_rounded _ _ _ hR, axis_rounded _ _ _ hR, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  change Measure.map z (Measure.map (Prod.map (fun t : ℝ => ⌊t*(R:ℝ)⌋) (fun t : ℝ => ⌊t*(R:ℝ)⌋)) _) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_axis _ _ _ hR, map_axis _ _ _ hR,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, prod_axisLaw]
  unfold areaLaw; rw [Measure.map_smul]
  simp only [← Measure.mapₗ_apply_of_measurable hz, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hz, Measure.map_dirac' hz]
  rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (R:ℝ)⁻¹)]
  have hc : (mass R : ℝ≥0∞) = ENNReal.ofReal ((R:ℝ)⁻¹ * (R:ℝ)⁻¹) := by
    calc _ = ENNReal.ofReal (mass R : ℝ) := ENNReal.ofReal_coe_nnreal.symm
         _ = _ := congrArg ENNReal.ofReal (sq _)
  rw [← hc]; congr 1
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  congr 2; ext <;> simp [Window.site,Window.start] <;> abel

end
end E101.Stationary.Scenery
