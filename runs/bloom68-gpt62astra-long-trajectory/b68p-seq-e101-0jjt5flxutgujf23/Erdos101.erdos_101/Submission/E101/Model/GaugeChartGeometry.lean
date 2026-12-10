import Submission.E101.Model.GaugeChartPoly
import Submission.E101.Model.Probe
import Submission.E101.Field.GaugeFit
import Submission.E101.Field.GaugeSpace

/-! # Physical substitution on the live named drawing

The parameter space is cut out by the deterministic *joint* speed/feature
supports. Dead flags have feature zero, regardless of the default mark.
-/
namespace E101.Model
open Process Stationary MeasureTheory E101.Bundle E101.Gauge Motion Set Matrix
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}

structure GaugeSetup (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (φ : ∀ k, A k → Coeff b) : Prop where
  meas : ∀ k, Measurable (φ k)
  spans : FitLaw.EssentiallySpans (M.rho D) φ
  affine : M.AffineOnRows φ

variable {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
namespace GaugeSetup
private theorem slot_cases (k : Fin 2) : k = 0 ∨ k = 1 := by decide +revert
variable (S : GaugeSetup D M φ)

abbrev law := M.rowLaw D φ S.meas S.spans S.affine
abbrev codes := codeSupport S.law
abbrev E := QPoly.symbolSpace S.codes

/-- The mark at a dead flag contributes no constant or slope. -/
def paddedFeature (M : StaticMarks μ X A) (φ : ∀ k, A k → Coeff b) (z : Ω) (i : Flag) : Coeff b :=
  if (X z).live i.1 then φ i.2 (M.mark z i.1 i.2) else 0

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
include S in
theorem measurable_feature (i : Flag) : Measurable fun z => paddedFeature M φ z i :=
  Measurable.ite (measurableSet_liveEvent D.measurable i.1) ((S.meas i.2).comp (M.measurable_mark ..)) measurable_const

/-- All flag slots in the lab of `z`. -/
def subst (z : Ω) : S.E →ₗ[ℝ] Profile :=
  (profileMap (X z).off (X z).vel (paddedFeature M φ z)).domRestrict S.E

/-- Generators in a fixed basis of the **source**, not a choice of basis on the drawing. -/
def gens : Generators Ω (Fin (Module.finrank ℝ S.E)) FlagSlot :=
  generators S.E (fun z => (X z).off) (fun z => (X z).vel) (paddedFeature M φ)
    (fun i => (Code.measurable_off i).comp D.measurable) (fun i => (Code.measurable_vel i).comp D.measurable) S.measurable_feature

theorem gens_space (z : Ω) : S.gens.space z = LinearMap.range (S.subst z) := by
  rw [gens,generators_space,subst,LinearMap.range_domRestrict]

@[simp] theorem subst_k (z : Ω) (P : S.E) (i : Flag) :
    S.subst z P (i,0) = P.val.offset ((X z).off i) (paddedFeature M φ z i) := rfl
@[simp] theorem subst_a (z : Ω) (P : S.E) (i : Flag) :
    S.subst z P (i,1) = P.val.slope ((X z).off i) ((X z).vel i) (paddedFeature M φ z i) := rfl

theorem measurable_subst (P : S.E) : Measurable fun z => S.subst z P := by
  apply measurable_pi_lambda; rintro ⟨i,c⟩
  have mf := S.measurable_feature i
  have mh := (Code.measurable_off i).comp D.measurable
  have mv := (Code.measurable_vel i).comp D.measurable
  rcases slot_cases c with rfl|rfl
  · simp only [subst_k,QPoly.offset,dotProduct]; fun_prop
  · simp only [subst_a,QPoly.slope,QPoly.wireL,dotProduct]; fun_prop

/-- One conull event for all code supports, hence all polynomials. -/
theorem ae_codes : ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true →
    ((X z).vel i, paddedFeature M φ z i) ∈ S.codes := by
  let f k (a : A k) := (M.speed k a,φ k a)
  have H k : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → f k (M.mark z p k) ∈ ((M.rho D k).map (f k)).support := by
    have mf : Measurable (f k) := (M.measurable_speed k).prodMk (S.meas k)
    have hm := (((M.rho D k).map (f k)).isClosed_support.measurableSet.compl).preimage mf
    simpa only [mem_preimage,mem_compl_iff,not_not] using M.ae_avoid_of_rho_null D k hm (by rw [← Measure.map_apply mf ((Measure.isClosed_support).measurableSet.compl)]; exact Measure.measure_compl_support)
  filter_upwards [ae_all_iff.mpr H,M.speed_eq] with z hz hs ⟨p,k⟩ hl
  apply mem_iUnion.mpr; refine ⟨k,?_⟩
  simpa only [f,hs p k hl,paddedFeature,hl,if_true] using hz k p hl

theorem ae_symbols : ∀ᵐ z ∂μ, ∀ (P : S.E) (i : Flag), P.val.symbol ((X z).vel i) (paddedFeature M φ z i) = 0 := by
  filter_upwards [S.ae_codes] with z h P i
  by_cases hl : (X z).live i.1 = true
  · exact P.property _ (h i hl)
  · simp [paddedFeature,hl,QPoly.symbol]

/-- Every time, including off the fourfolds. -/
theorem ae_reads : ∀ᵐ z ∂μ, ∀ (P : S.E) (i : Flag) (t : ℝ),
    S.subst z P (i,0) + t * S.subst z P (i,1) =
      paddedFeature M φ z i ⬝ᵥ P.val.eval (t,(X z).off i + (X z).vel i*t) :=
  S.ae_symbols.mono fun _ h P i t => (P.val.affine_on_wire _ _ _ (h P i) t).symm

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
include D in
private theorem ae_feature_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ i : Flag,
    paddedFeature M φ (g +ᵥ z) i = paddedFeature M φ z (Code.moveFlag g i) := by
  filter_upwards [D.equivariant g,M.covariant g] with z hx hm ⟨p,k⟩
  by_cases h : (X z).live (g+p) = true <;> simp [paddedFeature,hx,Code.moveFlag,h,hm]

/-- Translation acts on the full symbol chart, not just its image space. -/
theorem ae_subst_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ P : S.E,
    S.subst (g +ᵥ z) (GaugePoly.shift S.codes (g.1,g.2) P) = lab g (S.subst z P) := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  filter_upwards [S.ae_reads,(measurePreserving_vadd g μ).quasiMeasurePreserving.ae S.ae_reads,
    D.equivariant g,ae_feature_shift (D := D) (M := M) (φ := φ) g] with z old new hx hf P
  let Q := GaugePoly.shift S.codes (g.1,g.2) P
  have eq (i : Flag) (t : ℝ) : S.subst (g +ᵥ z) Q (i,0) + t*S.subst (g +ᵥ z) Q (i,1) =
      S.subst z P (Code.moveFlag g i,0) + ((g.1 : ℝ)+t)*S.subst z P (Code.moveFlag g i,1) := by
    rw [new Q i t,old,hf,hx,Code.shift_off,Code.shift_vel]
    simp only [Q,GaugePoly.shift_val,QPoly.eval_translate]
    congr 2; exact Prod.ext rfl (by dsimp; ring)
  funext ⟨i,c⟩; have h := eq i 0; have h' := eq i 1
  rcases slot_cases c with rfl|rfl
  · simpa only [zero_mul,add_zero,lab_apply,labMap_k] using h
  · change S.subst (g +ᵥ z) Q (i,1) = S.subst z P (Code.moveFlag g i,1); linarith

theorem covariant : Covariant μ S.gens.space := fun g => by
  filter_upwards [S.ae_subst_shift g] with z h
  rw [S.gens_space,S.gens_space]; ext w; constructor
  · rintro ⟨_,⟨P,rfl⟩,rfl⟩; exact ⟨_,h P⟩
  · rintro ⟨Q,rfl⟩; obtain ⟨P,rfl⟩ := (GaugePoly.shift S.codes (g.1,g.2)).surjective Q
    exact ⟨_,⟨P,rfl⟩,(h P).symm⟩

omit [IsProbabilityMeasure μ] in
include S in
private theorem ae_rows : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → ∃ U V : Coeff b, ∀ k : Role,
    paddedFeature M φ z (p,k) = V - (X z).vel (p,k) • U := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  apply ae_all_iff.mpr; intro p
  filter_upwards [(measurePreserving_vadd p μ).quasiMeasurePreserving.ae S.affine,D.equivariant p,M.covariant p]
    with z ha hx hm hp
  have live : (X (p +ᵥ z)).live 0 = true := by simpa [hx] using hp
  obtain ⟨U,V,h⟩ := ha live
  refine ⟨U,V,fun k => ?_⟩
  simpa [paddedFeature,hp,StaticMarks.code,hm 0 k (by simpa using hp),hx,Code.moveFlag] using h k

/-- The physical generator property needed to adjoin/reframe, with no rigidity input. -/
theorem ae_mem_full (hg : 0 < gap) : ∀ᵐ z ∂μ, ∀ P : S.E, S.subst z P ∈ full (flagRows (X z)) := by
  filter_upwards [S.ae_reads,S.ae_rows,D.valid,M.named,M.ae_role_of_same D] with z read rows v names roles P
  apply (mem_full_flagRows_iff _ _ (live_vel_ne v hg)).mpr
  refine ⟨?_,?_,?_⟩
  · intro p hp; obtain ⟨U,V,h⟩ := rows p hp
    let q := (X z).pos p
    refine ⟨V ⬝ᵥ P.val.eval q,-(U ⬝ᵥ P.val.eval q),fun k => ?_⟩
    rw [read,h k,show ((X z).off (p,k) + (X z).vel (p,k) * ((X z).pos p).1) = q.2 by dsimp [Code.off,q]; ring]
    simp [q,sub_dotProduct,smul_dotProduct]; ring
  · rintro ⟨p,i⟩ ⟨q,j⟩ h c; obtain rfl : i = j := roles _ _ h
    obtain ⟨hi,hj,hv,ho⟩ := v.same_data h
    have hf : paddedFeature M φ z (p,i) = paddedFeature M φ z (q,i) := by simp [paddedFeature,hi,hj,names p q i h]
    rcases slot_cases c with rfl|rfl <;> simp only [subst_k,subst_a,hv,ho,hf]
  · intro i hi c; rcases slot_cases c with rfl|rfl <;> simp [paddedFeature,hi,QPoly.offset,QPoly.slope,QPoly.wireL]

/-- Ready for the first sampler: adjoin the real gauge and keep physicality. -/
theorem exists_frame [StandardBorelSpace Ω] (hg : 0 < gap) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∃ d ≤ r + Module.finrank ℝ S.E, ∃ H : ProfileFrame Ω d,
      (H.Frames μ fun z => LinearMap.range (F.synth z) ⊔ S.gens.space z) ∧ H.Physical μ X :=
  F.exists_addGauge_physical D.erg D hg phys S.gens S.covariant ((S.ae_mem_full hg).mono fun _ h j => h (Module.finBasis ℝ S.E j))

end GaugeSetup
end
end E101.Model
