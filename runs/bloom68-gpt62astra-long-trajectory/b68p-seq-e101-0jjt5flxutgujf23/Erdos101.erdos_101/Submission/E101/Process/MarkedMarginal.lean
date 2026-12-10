import Submission.E101.Process.MarkedKernel

/-! # The row measure and the two directions of singleton sampling

A live flag has a representative somewhere in the plane, and its *intercept*
belongs to exactly one integer bin. Conversely every sampled representative
is itself a live slot at some lattice cell. These are different countable
rerootings; neither asserts equality of the two biased mark laws.
-/
namespace E101.Process
open MeasureTheory ProbabilityTheory Stationary Set Filter
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Code}

def liveEvent (X : Ω → Code) (p : Cell) : Set Ω := {z | (X z).live p = true}

theorem measurableSet_liveEvent (hX : Measurable X) (p : Cell) : MeasurableSet (liveEvent X p) :=
  measurableSet_eq_fun ((Code.continuous_live p).measurable.comp hX) measurable_const

/-- Intensity of true rows at the designated lattice cell (not normalized). -/
def rowMeasure (μ : Measure Ω) (X : Ω → Code) : Measure Ω := μ.restrict (liveEvent X 0)

instance [IsFiniteMeasure μ] : IsFiniteMeasure (rowMeasure μ X) := inferInstanceAs (IsFiniteMeasure (μ.restrict _))

theorem integral_liveAtZero_eq (hX : Measurable X) :
    (∫ z, liveAtZero (X z) ∂μ) = μ.real (liveEvent X 0) := by
  calc _ = ∫ z, (liveEvent X 0).indicator 1 z ∂μ := by
         apply integral_congr_ae; exact ae_of_all _ fun z => by
           by_cases h : (X z).live 0 = true <;> simp [liveAtZero,liveEvent,h]
       _ = _ := integral_indicator_one (measurableSet_liveEvent hX _)

variable [AddAction Cell Ω] {gap : ℝ} {A : Role → Type*} [∀ k, MeasurableSpace (A k)]

theorem IsDrawing.liveEvent_pos (D : IsDrawing μ gap X) : 0 < μ (liveEvent X 0) := by
  have h := D.active; rw [integral_liveAtZero_eq D.measurable,measureReal_def] at h
  exact (ENNReal.toReal_pos_iff.mp h).1

theorem IsDrawing.rowMeasure_ne_zero (D : IsDrawing μ gap X) : rowMeasure μ X ≠ 0 :=
  mt Measure.restrict_eq_zero.mp D.liveEvent_pos.ne'

namespace StaticMarks
variable (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
include D

/-- Lookup of the very same height and mark in the global role enumeration. -/
theorem ae_rep_at_live : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → ∃ r : RoleRep (X z) k,
    (X z).off (r,k) = (X z).off (p,k) ∧ M.mark z r k = M.mark z p k := by
  filter_upwards [D.valid,M.ae_role_of_same D,M.named] with z v role hn p k hl
  let t := repOf (X z) (p,k)
  have bit : (X z).same (p,k) t = true := v.nameLaw.same_repOf hl
  have e : (t.1,k) = t := Prod.ext rfl (role (p,k) t bit)
  have bit' : (X z).same (p,k) (t.1,k) = true := e.symm ▸ bit
  refine ⟨⟨t.1, e.symm ▸ v.nameLaw.isRep_repOf (i := (p,k)) hl⟩, (v.same_data bit').2.2.2.symm,
    (hn _ _ _ bit').symm⟩

/-- Even at a height or mark atom, the incidence supplies a whole unit of
mass in the counting kernel. -/
theorem ae_dirac_le_kernel : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true →
    Measure.dirac ((X z).off (p,k),M.mark z p k) ≤ M.kernel D k z := by
  filter_upwards [M.ae_rep_at_live D] with z hz p k hl
  obtain ⟨r,hr,hm⟩ := hz p k hl
  rw [← hr, ← hm, M.kernel_apply]
  exact Measure.le_sum _ r

theorem code_null_iff (k : Role) {s : Set (A k)} (hs : MeasurableSet s) :
    (rowMeasure μ X).map (M.code k) s = 0 ↔ ∀ᵐ z ∂μ, (X z).live 0 = true → M.code k z ∉ s := by
  rw [Measure.map_apply (M.measurable_code k) hs, measure_eq_zero_iff_ae_notMem, rowMeasure,
    ae_restrict_iff' (measurableSet_liveEvent D.measurable 0)]; rfl

theorem rho_apply (k : Role) {s : Set (A k)} (hs : MeasurableSet s) :
    M.rho D k s = ∫⁻ z, (M.kernel D k z) (Ico 0 1 ×ˢ s) ∂μ := by
  have e : Prod.snd ⁻¹' s ∩ offsetSlab 0 1 = Ico 0 1 ×ˢ s := by ext p; exact and_comm
  rw [rho, stripMarkMarginal, Measure.map_apply measurable_snd hs, Measure.restrict_apply (hs.preimage measurable_snd),
    e, Measure.bind_apply (measurableSet_Ico.prod hs) (M.kernel D k).measurable.aemeasurable]

variable [MeasurableConstVAdd Cell Ω]

/-- Every integer strip has the same mean, including intercepts exactly on
its left endpoint. This is vertical stationarity, not vertical ergodicity. -/
theorem rho_apply_bin (k : Role) (n : ℤ) {s : Set (A k)} (hs : MeasurableSet s) :
    M.rho D k s = ∫⁻ z, (M.kernel D k z) (Ico (n:ℝ) (n+1) ×ˢ s) ∂μ := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  let g : Cell := (0,n)
  rw [M.rho_apply D k hs, ← (measurePreserving_vadd g μ).lintegral_comp_emb (MeasurableEquiv.vadd g).measurableEmbedding
    (fun z => M.kernel D k z (Ico 0 1 ×ˢ s))]
  have e : offsetShear (M.speed k) g ⁻¹' (Ico 0 1 ×ˢ s) = Ico (n:ℝ) (n+1) ×ˢ s := by
    ext p; simp only [g, mem_preimage, offsetShear, mem_prod, mem_Ico, Int.cast_zero, mul_zero, add_zero]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,hs'⟩ <;> exact ⟨⟨by linarith, by linarith⟩,hs'⟩
  apply lintegral_congr_ae; filter_upwards [(M.isStripKernel D k).map_shift g] with z hz
  rw [hz, Measure.map_apply (measurable_offsetShear (M.measurable_speed k) g) (measurableSet_Ico.prod hs), e]

/-- A null unit-strip mark set misses *all* live flags a.s., not only those
whose representatives happen to lie in the designated height bin. -/
theorem ae_avoid_of_rho_null (k : Role) {s : Set (A k)} (hs : MeasurableSet s) (h0 : M.rho D k s = 0) :
    ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.mark z p k ∉ s := by
  have hn (n : ℤ) : ∀ᵐ z ∂μ, M.kernel D k z (Ico (n:ℝ) (n+1) ×ˢ s) = 0 :=
    (lintegral_eq_zero_iff ((M.kernel D k).measurable_coe (measurableSet_Ico.prod hs))).mp
      ((M.rho_apply_bin D k n hs).symm.trans h0)
  filter_upwards [ae_all_iff.mpr hn,M.ae_dirac_le_kernel D] with z hz hd p hl hm
  let h := (X z).off (p,k)
  let slab := Ico (⌊h⌋ : ℝ) ((⌊h⌋ : ℝ)+1) ×ˢ s
  have mem : (h,M.mark z p k) ∈ slab := ⟨⟨Int.floor_le h,Int.lt_floor_add_one h⟩,hm⟩
  have bad := (hd p k hl) slab
  rw [Measure.dirac_apply' _ (measurableSet_Ico.prod hs), indicator_of_mem mem, hz ⌊h⌋] at bad
  exact one_ne_zero (nonpos_iff_eq_zero.mp bad)

theorem code_ac_rho (k : Role) : (rowMeasure μ X).map (M.code k) ≪ M.rho D k :=
  .mk fun _ hs h0 => (M.code_null_iff D k hs).mpr ((M.ae_avoid_of_rho_null D k hs h0).mono fun _ h => h 0)

instance nonzero_rho (k : Role) : NeZero (M.rho D k) := by
  refine ⟨fun h => ?_⟩
  have ac := M.code_ac_rho D k; rw [h, Measure.absolutelyContinuous_zero_iff] at ac
  exact ((Measure.map_ne_zero_iff (M.measurable_code k).aemeasurable).mpr D.rowMeasure_ne_zero) ac

/-- First moment of every role is strictly between zero and infinity. -/
theorem rho_mass (k : Role) : 0 < M.rho D k univ ∧ M.rho D k univ < ∞ :=
  ⟨Measure.measure_univ_pos.mpr (NeZero.ne _),measure_lt_top _ _⟩

/-- Conversely, if a mark set misses typical true rows, it misses live slots
at every lattice cell simultaneously. In particular it misses the selected
representatives, whose cells need not be close to the root. -/
theorem ae_avoid_of_code_null (k : Role) {s : Set (A k)} (hs : MeasurableSet s)
    (h0 : (rowMeasure μ X).map (M.code k) s = 0) :
    ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.mark z p k ∉ s := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  have hroot := (M.code_null_iff D k hs).mp h0
  apply ae_all_iff.mpr; intro p
  filter_upwards [(measurePreserving_vadd p μ).quasiMeasurePreserving.ae hroot, D.equivariant p,M.covariant p]
    with z hz hx hm hl
  have he : M.code k (p +ᵥ z) = M.mark z p k := by
    simpa only [code,add_zero] using hm 0 k (by simpa only [add_zero] using hl)
  exact he ▸ hz (by simpa only [hx,Code.shift_live,add_zero] using hl)

/-- The reverse singleton domination required for essential spanning. -/
theorem single_ac (k : Role) : M.rho D k ≪ (rowMeasure μ X).map (M.code k) := by
  apply Measure.AbsolutelyContinuous.mk; intro s hs h0
  rw [M.rho_apply D k hs]; apply (lintegral_eq_zero_iff ((M.kernel D k).measurable_coe (measurableSet_Ico.prod hs))).mpr
  filter_upwards [M.ae_avoid_of_code_null D k hs h0] with z hz
  rw [M.kernel_apply,Measure.sum_apply _ (measurableSet_Ico.prod hs)]
  apply ENNReal.tsum_eq_zero.mpr; intro r
  exact (Measure.dirac_apply' _ (measurableSet_Ico.prod hs)).trans
    (indicator_of_notMem (fun h => hz r r.property.1 h.2) _)

end StaticMarks
end
end E101.Process
