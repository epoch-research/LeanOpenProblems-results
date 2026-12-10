import Submission.E101.Model.SceneSampleBasic

/-! # A single preliminary extraction for all four static offset lists -/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory E101.Bundle Filter Set
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Code} {gap : ℝ} {r : ℕ} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]

def StaticCells (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (R : ℕ → ℝ) (z : Ω) (i : Role) : Prop :=
  ∀ (k : ℤ) (f : (ℝ × A i) →ᵇ ℝ), Tendsto (fun n => ∫ p in offsetSlab k (k+1), f p ∂empiricalOffset (M.kernel D i z) (R n))
    atTop (𝓝 (∫ p in offsetSlab k (k+1), f p ∂volume.prod (M.rho D i)))

/-- Actual lists on the preliminary extraction: finite on slabs, with all
real bounded slab limits already fixed before attaching any coefficients. -/
structure StaticOffsets (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (R : ℕ → ℝ) (z : Ω) (i : Role) : Prop where
  finite : ∀ a b, M.kernel D i z (offsetSlab a b) < ∞
  tests : ∀ (a b : ℝ) (f : (ℝ × A i) →ᵇ ℝ), Tendsto (fun n => ∫ p in offsetSlab a b, f p ∂empiricalOffset (M.kernel D i z) (R n))
    atTop (𝓝 (∫ p in offsetSlab a b, f p ∂volume.prod (M.rho D i)))

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)] in
theorem StaticOffsets.cells {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {R : ℕ → ℝ} {z : Ω} {i : Role}
    (h : StaticOffsets D M R z i) : StaticCells D M R z i := fun k => h.tests k (k+1)

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
private theorem staticOffsets_of_boxes (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (R : ℕ → ℝ) (z : Ω) (i : Role)
    (fin : ∀ a b, M.kernel D i z (offsetSlab a b) < ∞)
    (h : ∀ (k : ℕ) (f : (ℝ × A i) →ᵇ ℝ), Tendsto (fun n => ∫ p in offsetSlab (-k) k, f p ∂empiricalOffset (M.kernel D i z) (R n))
      atTop (𝓝 (∫ p in offsetSlab (-k) k, f p ∂volume.prod (M.rho D i)))) : StaticOffsets D M R z i := by
  refine ⟨fin,fun a b f => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (max (-a) b)
  let U := offsetSlab (A := A i) (-k) k
  let P n := JetSample.windowMeasure (empiricalOffset (M.kernel D i z) (R n)) U (empiricalOffset_finite fin ..)
  let m := JetSample.windowMeasure (volume.prod (M.rho D i)) U (JetSample.finite_static_slab ..)
  have hw : Tendsto P atTop (𝓝 m) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr (h k)
  have sub : offsetSlab a b ⊆ U := preimage_mono (Ico_subset_Ico (by linarith [le_max_left (-a) b]) ((le_max_right (-a) b).trans hk.le))
  have hbd : volume.prod (M.rho D i) (frontier (offsetSlab a b)) = 0 := by
    rw [offsetSlab,← prod_univ,frontier_prod_univ_eq,Measure.prod_prod]
    by_cases hab : a < b
    · rw [frontier_Ico hab,(Set.toFinite ({a,b} : Set ℝ)).countable.measure_zero volume,zero_mul]
    · simp [Ico_eq_empty hab]
  have ht := CrossWeakTools.tendsto_cut hw (measurableSet_offsetSlab a b) (Measure.restrict_le_self.absolutelyContinuous hbd)
  simpa only [P,m,CrossWeakTools.cut,JetSample.windowMeasure,FiniteMeasure.toMeasure_mk,Measure.restrict_restrict_of_subset sub] using
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht f

theorem exists_static_preliminary (D : IsDrawing μ gap X) (M : StaticMarks μ X A) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂μ, ∀ i, StaticOffsets D M (R ∘ t) z i := by
  classical
  suffices H : ∀ S : Finset Role, ∀ {R : ℕ → ℝ}, Tendsto R atTop atTop →
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂μ, ∀ i ∈ S, StaticOffsets D M (R ∘ t) z i by
    obtain ⟨t,ht,h⟩ := H Finset.univ hR; exact ⟨t,ht,h.mono fun z hz i => hz i (Finset.mem_univ _)⟩
  intro S; induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨id,strictMono_id,ae_of_all _ fun _ i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i S _ ih =>
    intro R hR
    obtain ⟨t,ht,H⟩ := (M.isStripKernel D i).exists_localWeak_subseq D.erg (fun k : ℕ => -(k:ℝ)) (fun k => (k:ℝ)) hR
    obtain ⟨u,hu,H'⟩ := ih (hR.comp ht.tendsto_atTop)
    refine ⟨t ∘ u,ht.comp hu,?_⟩
    filter_upwards [H,H',(M.isStripKernel D i).ae_locallyFinite] with z hz hz' hf j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact staticOffsets_of_boxes D M _ z _ hf (fun k f => (hz k f).comp hu.tendsto_atTop)
    · exact hz' j h

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)] in
theorem staticLimit_labList (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (R : ℕ → ℝ) (z : Ω) (i : Role) (cells : StaticCells D M R z i) (fin : ∀ a b, M.kernel D i z (offsetSlab a b) < ∞)
    (c : ℕ → Coeff r) (s : ℕ → ℕ) (hs : StrictMono s) :
    JetSample.StaticLimit (fun n => labList M F z (c (s n)) (R (s n)) i) (M.rho D i) :=
  JetSample.StaticLimit.of_empiricalOffset _ fin _ _ _ (fun _ => labList_fst D M F z _ _ i) (fun k f => (cells k f).comp hs.tendsto_atTop)

end
end E101.Model
