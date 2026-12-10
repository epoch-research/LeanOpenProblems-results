import Submission.E101.Stationary.CrossMean

/-! # Local first moments from whole lattice cells

Only integer translates of the unit square have the identified microscopic
mark measure. Covering a bounded observation by such cells gives local
integrability, without identifying its expectation with area times intensity.
-/

namespace E101.Stationary
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)} {v : A → ℝ} {w : B → ℝ}
  (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w) (sep : Transverse v w)
  (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include K L sep erg

theorem IsStripKernel.lintegral_lattice_cell (g : ℤ × ℤ) {T : Set (A × B)} (hT : MeasurableSet T) :
    (∫⁻ x, crossing v w (ν x) (κ x) (crossShift g ⁻¹' (crossSquare 1 ×ˢ T)) ∂μ) =
    crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ) T := by
  let _ := (pairInvariant_iff_z2 μ).mp erg.toPairInvariant
  rw [← K.crossMarkMean_eq L sep erg, K.crossMarkMean_apply L hT,
    ← (measurePreserving_vadd g μ).lintegral_comp_emb (MeasurableEquiv.vadd g).measurableEmbedding
      (fun x => crossing v w (ν x) (κ x) (crossSquare 1 ×ˢ T))]
  apply lintegral_congr_ae
  filter_upwards [K.ae_crossShift L sep g] with x hx
  rw [hx, Measure.map_apply (measurable_crossShift _) ((measurableSet_crossSquare _).prod hT)]

/-- Finite first moment on *every* bounded spatial window (all marks allowed). -/
theorem IsStripKernel.cross_local_moment {S : Set (MarkedCross A B)} {D : ℝ} (hS : ∀ p ∈ S, |p.1.1| + |p.1.2| ≤ D) :
    (∫⁻ x, crossing v w (ν x) (κ x) S ∂μ) < ∞ := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let _ := finite_crossIntensity K.speed_bound L.speed_bound (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  obtain ⟨N,hN⟩ := exists_nat_gt D
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let F := I ×ˢ I
  let cell (g : ℤ × ℤ) : Set (MarkedCross A B) := crossShift g ⁻¹' (crossSquare 1 ×ˢ univ)
  have hm g : MeasurableSet (cell g) := ((measurableSet_crossSquare _).prod MeasurableSet.univ).preimage (measurable_crossShift _)
  have hu : S ⊆ ⋃ g ∈ F, cell g := by
    intro p hp
    have hq := (hS p hp).trans_lt hN
    have axis (r : ℝ) (hr : |r| < N) : ⌊r⌋ ∈ I := by
      have hlo : (-(N:ℤ) : ℤ) ≤ ⌊r⌋ := Int.le_floor.mpr (by push_cast; exact (abs_lt.mp hr).1.le)
      have hhi : ⌊r⌋ < (N:ℤ) := Int.floor_lt.mpr (by exact_mod_cast (abs_lt.mp hr).2)
      exact Finset.mem_Icc.mpr ⟨hlo,hhi.le⟩
    have hF : (⌊p.1.1⌋, ⌊p.1.2⌋) ∈ F := Finset.mem_product.mpr ⟨axis _ (by linarith [abs_nonneg p.1.2]),
      axis _ (by linarith [abs_nonneg p.1.1])⟩
    refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hF, ?_⟩⟩
    have h (r : ℝ) : r - ⌊r⌋ ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one r]⟩
    exact ⟨⟨h _,h _⟩,mem_univ _⟩
  calc _ ≤ ∫⁻ x, ∑ g ∈ F, crossing v w (ν x) (κ x) (cell g) ∂μ :=
          lintegral_mono fun _ => (measure_mono hu).trans (measure_biUnion_finset_le F cell)
       _ = ∑ g ∈ F, ∫⁻ x, crossing v w (ν x) (κ x) (cell g) ∂μ := lintegral_finsetSum' _ fun g _ =>
          (Measure.measurable_coe (hm g)).comp_aemeasurable (K.aemeasurable_crossing L)
       _ < ∞ := ENNReal.sum_lt_top.mpr fun g _ => (K.lintegral_lattice_cell L sep erg g MeasurableSet.univ).trans_lt (measure_lt_top _ _)

theorem IsStripKernel.integrable_local_crossings {S : Set (MarkedCross A B)} (hm : MeasurableSet S) {D : ℝ}
    (hS : ∀ p ∈ S, |p.1.1| + |p.1.2| ≤ D) : Integrable (fun x => (crossing v w (ν x) (κ x)).real S) μ :=
  integrable_toReal_of_lintegral_ne_top ((Measure.measurable_coe hm).comp_aemeasurable (K.aemeasurable_crossing L))
    (K.cross_local_moment L sep erg hS).ne

end
end E101.Stationary
