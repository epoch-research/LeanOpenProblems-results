import Submission.E101.Model.GaugeChartFaithful
import Submission.E101.Model.GaugeChartEmbedding

/-! # Coordinates of the physical gauge in a moving frame

Only faithfulness of the frame and inclusion of the geometric generators
are needed (in particular a frame of `U ⊔ G` suffices). The field is an
injection everywhere, using one actual injection off a conull Borel set.
-/
namespace E101.Model
open Process Stationary MeasureTheory E101.Bundle E101.Gauge Motion Set Function Matrix Radial
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}

structure GaugeField (S : GaugeSetup D M φ) (F : ProfileFrame Ω r) extends LinearChart Ω S.E (Coeff r) where
  represents : ∀ᵐ z ∂μ, ∀ P, F.synth z (map z P) = S.subst z P
  frame_injective : ∀ᵐ z ∂μ, Injective (F.synth z)

/-- Construct the Borel field in the *given* frame by inverting its joint synthesis map on
one Borel conull set. In particular no continuity of the moving frame on the base is used. -/
theorem GaugeSetup.exists_field [StandardBorelSpace Ω] (S : GaugeSetup D M φ) (F : ProfileFrame Ω r)
    (inc : ∀ᵐ z ∂μ, Injective (F.synth z) ∧ S.gens.space z ≤ LinearMap.range (F.synth z)) :
    Nonempty (GaugeField S F) := by
  classical
  obtain ⟨s,hs,ms,h⟩ := (inc.and S.ae_injective).exists_measurable_mem
  let _ := ms.standardBorel
  let e (z : s) := LinearEquiv.ofInjective (F.synth z.val) (h z z.property).1.1
  have mem (z : s) (P : S.E) : S.subst z P ∈ LinearMap.range (F.synth z) := by
    apply (h z z.property).1.2; rw [S.gens_space]; exact (S.subst z).mem_range_self P
  let L (z : s) := (e z).symm.toLinearMap.comp ((S.subst z).codRestrict _ (mem z))
  have read (z : s) (P : S.E) : F.synth z (L z P) = S.subst z P :=
    LinearEquiv.ofInjective_symm_apply (h := (h z z.property).1.1) _ _
  have inj (z : s) : Injective (L z) := fun P Q e => (h z z.property).2 <| by rw [← read,← read,e]
  let f (p : s × Coeff r) : s × Profile := (p.1,F.synth p.1.val p.2)
  have mf : Measurable f := by
    refine measurable_fst.prodMk (measurable_pi_lambda _ fun i => ?_)
    simp only [F.read_eq_sum]; apply Finset.measurable_fun_sum; intro j _
    exact ((measurable_pi_apply j).comp measurable_snd).mul ((F.measurable_eval i j).comp (measurable_subtype_coe.comp measurable_fst))
  have ef := mf.measurableEmbedding (show Injective f by
    rintro ⟨z,c⟩ ⟨w,d⟩ he; obtain rfl : z = w := congrArg Prod.fst he
    exact Prod.ext rfl ((h z z.property).1.1 (congrArg Prod.snd he)))
  have mL (P : S.E) : Measurable fun z => L z P := by
    have H : Measurable fun z : s => (z,L z P) := ef.measurable_comp_iff.mp (by
      change Measurable fun z : s => (z,F.synth z.val (L z P)); simp_rw [read]
      exact measurable_id.prodMk ((S.measurable_subst P).comp measurable_subtype_coe))
    exact H.snd
  obtain ⟨z₀,h₀⟩ := (show ∀ᵐ z ∂μ, z ∈ s from hs).exists
  let G (z : Ω) := if hz : z ∈ s then L ⟨z,hz⟩ else L ⟨z₀,h₀⟩
  refine ⟨{ map := G, inj := fun z => by dsimp only [G]; split <;> exact inj _
            meas := fun P => ?_, represents := ?_, frame_injective := inc.mono fun _ h => h.1 }⟩
  · simp only [G,apply_dite (fun f : S.E →ₗ[ℝ] Coeff r => f P)]
    exact (mL P).dite measurable_const ms
  · filter_upwards [hs] with z hz P; simpa only [G,dif_pos hz] using read ⟨z,hz⟩ P

theorem GaugeSetup.field_of_frames [StandardBorelSpace Ω] (S : GaugeSetup D M φ) (F : ProfileFrame Ω r)
    {U : Ω → Submodule ℝ Profile} (hF : F.Frames μ fun z => U z ⊔ S.gens.space z) : Nonempty (GaugeField S F) :=
  S.exists_field F (hF.mono fun _ h => ⟨h.1,h.2.symm ▸ le_sup_right⟩)

namespace GaugeField
variable {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

/-- The closed radial locus can equivalently be tested directly on the physical profile. -/
theorem ae_range_iff : ∀ᵐ z ∂μ, ∀ c, c ∈ LinearMap.range (G.map z) ↔ F.synth z c ∈ S.gens.space z := by
  filter_upwards [G.frame_injective,G.represents] with z inj rep c
  rw [S.gens_space]; constructor
  · rintro ⟨P,rfl⟩; exact ⟨P,(rep P).symm⟩
  · rintro ⟨P,hP⟩; exact ⟨P,inj ((rep P).trans hP)⟩

theorem ae_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ P,
    G.map (g +ᵥ z) (GaugePoly.shift S.codes (g.1,g.2) P) = F.T g z (G.map z P) := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  have mp := (measurePreserving_vadd g μ).quasiMeasurePreserving
  filter_upwards [G.represents,mp.ae G.represents,mp.ae G.frame_injective,S.ae_subst_shift g] with z rep rep' inj cov P
  exact inj (by rw [rep',F.shift,rep,cov])

theorem ae_radial_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ x,
    G.radial (g +ᵥ z) (transport (GaugePoly.shift S.codes (g.1,g.2)) x) =
      transport (F.T g z) (G.radial z x) := by
  filter_upwards [G.ae_shift g] with z h
  exact congrFun (denseRange_finite.equalizer ((G.radial _).continuous.comp (transport _).continuous)
    ((transport _).continuous.comp (G.radial _).continuous) (by funext P; simp [h]))

/-- The deterministic constant-polynomial inclusion, with its intrinsic radial normalization. -/
def constChart (S : GaugeSetup D M φ) : LinearChart Unit (Coeff b) S.E where
  map _ := GaugePoly.constMap S.codes
  inj _ := GaugePoly.constMap_injective _
  meas _ := measurable_const

/-- Constants represented in the actual moving coordinates (before compactification). -/
theorem ae_constant_read : ∀ᵐ z ∂μ, ∀ (i : Flag), (X z).live i.1 = true → ∀ t c,
    atTimeRead F z i t (G.map z (GaugePoly.constMap S.codes c)) = linearRead (φ i.2 (M.mark z i.1 i.2)) c := by
  filter_upwards [G.represents,S.ae_reads] with z hz read i hi t c
  simp only [atTimeRead_apply,ProfileFrame.atTime,hz,read,GaugePoly.constMap_val]
  simp [GaugeSetup.paddedFeature,hi,QPoly.eval,QPoly.quad,QPoly.mk,linearRead]

/-- The `Probe` interface, including blind boundary evaluations. -/
def constantChart [StandardBorelSpace Ω] : ConstantChart M φ F where
  put z := (G.radial z).comp ((constChart S).radial ())
  meas x := G.measurable_radial _
  take z x := (constChart S).radialTake () (G.radialTake z x)
  mTake := ((constChart S).measurable_radialTake.comp (measurable_const.prodMk G.measurable_radialTake))
  leftInv := .of_forall fun z => (G.radialTake_left z).comp ((constChart S).radialTake_left ())
  reads := by
    filter_upwards [G.ae_constant_read] with z h i hi t c y
    rw [ContinuousMap.comp_apply,G.radial_reads,(constChart S).radial_reads]
    have eq : ((atTimeRead F z i t).comp (G.map z)).comp ((constChart S).map ()) = linearRead (φ i.2 (M.mark z i.1 i.2)) :=
      LinearMap.ext (h i hi t)
    rw [eq]
  finite_height := .of_forall fun z c => by
    rw [ContinuousMap.comp_apply,G.radial_height,mul_pos_iff_of_pos_left (inv_pos.mpr (G.pos z _)),
      LinearChart.radial_height,mul_pos_iff_of_pos_left (inv_pos.mpr ((constChart S).pos () _))]

end GaugeField
end
end E101.Model
