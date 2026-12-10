import Submission.E101.Model.GaugeChartLocus
import Submission.E101.Stationary.ErgComponent

/-! # Positive outside charge gives an ergodic extension by an oriented direction

Condition on the invariant outside event in one stationary conditional.
Normalize the *entire* vector, whether finite or infinite. Absolute
continuity and stationarity recover the exact base probability, which is
then retained by relative ergodic-component selection.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial Set Function NormedSpace Metric
open scoped ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
  {S : GaugeSetup D M φ} {F : ProfileFrame Ω r}

/-- Install locally on the direction extension; the two generators below are its actual shifts. -/
@[instance_reducible] def directionAction (F : ProfileFrame Ω r) : AddAction Cell (Ω × Directions r) where
  vadd := F.directionCocycle.shift
  zero_vadd u := Prod.ext (zero_vadd _ u.1) (F.directionCocycle.zero u.1 u.2)
  add_vadd g h u := Prod.ext (add_vadd g h u.1) (F.directionCocycle.add g h u.1 u.2)

theorem directionAction_measurable (F : ProfileFrame Ω r) :
    let _ := directionAction F; MeasurableConstVAdd Cell (Ω × Directions r) := by
  let _ := directionAction F; exact ⟨F.directionCocycle.measurable_shift⟩

structure OutsideDirection (S : GaugeSetup D M φ) (F : ProfileFrame Ω r) (ν : Measure (Ω × Directions r)) : Prop where
  erg : PairErgodic (F.directionCocycle.shift (1,0)) (F.directionCocycle.shift (0,1)) ν
  base : MeasurePreserving Prod.fst ν μ
  outside : ∀ᵐ u ∂ν, F.synth u.1 u.2.val ∉ S.gens.space u.1

/-- The direction is a member of the actual tracked space, not a direction chosen from a quotient. -/
theorem OutsideDirection.mem_notMem {ν : Measure (Ω × Directions r)} (H : OutsideDirection S F ν)
    {W : Ω → Submodule ℝ Profile} (frame : F.Frames μ W) :
    ∀ᵐ u ∂ν, F.synth u.1 u.2.val ∈ W u.1 ∧ F.synth u.1 u.2.val ∉ S.gens.space u.1 := by
  filter_upwards [H.base.quasiMeasurePreserving.ae frame,H.outside] with u hf ho
  exact ⟨hf.2 ▸ (F.synth u.1).mem_range_self _,ho⟩

/-- The projected drawing on the actual skew-action extension has the original law. -/
theorem OutsideDirection.drawing {ν : Measure (Ω × Directions r)} (H : OutsideDirection S F ν) :
    let _ := directionAction F; IsDrawing ν gap (X ∘ Prod.fst) := by
  let _ := directionAction F
  exact D.comap H.base H.erg (fun _ => .of_forall fun _ => rfl)

namespace GaugeField
variable (G : GaugeField S F)

private def dir (d : Directions r) (v : Coeff r) : Directions r :=
  ⟨if v = 0 then d.val else normalize v,by
    split_ifs with h
    · exact d.property
    · exact mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

private theorem measurable_dir (d : Directions r) : Measurable (dir d) :=
  (Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.norm.inv.smul measurable_id)).subtype_mk

private theorem dir_val (d : Directions r) {v : Coeff r} (h : v ≠ 0) : (dir d v).val = normalize v := if_neg h

omit [MeasurableConstVAdd Cell Ω] in
private theorem dir_shift (d : Directions r) (g : Cell) (z : Ω) (a : Fiber (Coeff r)) (ha : a.val ≠ 0) :
    dir d (transport (F.T g z) a).val = F.directionMap g z (dir d a.val) := by
  let T := F.T g z
  have hp := inv_pos.mpr (denom_pos T a)
  have hn := T.map_ne_zero_iff.mpr ha
  apply Subtype.ext
  change (dir d ((denom T a)⁻¹ • T a.val)).val = normalize (T (dir d a.val).val)
  rw [dir_val d (smul_ne_zero hp.ne' hn),normalize_smul_of_pos hp,dir_val d ha]
  change _ = normalize (T (‖a.val‖⁻¹ • a.val))
  rw [map_smul,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha))]

private theorem dir_mem_iff (d : Directions r) {v : Coeff r} (h : v ≠ 0) (U : Submodule ℝ (Coeff r)) :
    (dir d v).val ∈ U ↔ v ∈ U := by
  rw [dir_val _ h]; exact U.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr h))

/-- Pointwise alternative, usable for any stationary probability with the specified marginal. -/
theorem outside_at [StandardBorelSpace Ω] (ν : Measure (Ω × Probed r)) [IsProbabilityMeasure ν]
    (base : ν.fst = μ) (inv : ∀ g : Cell, MeasurePreserving ((probedCocycle F).shift g) ν ν)
    (charge : ν G.locusᶜ ≠ 0) : ∃ m : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F m := by
  classical
  let B := G.locusᶜ
  have mb : MeasurableSet B := G.measurableSet_locus.compl
  have π : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst,base⟩
  have binv (g : Cell) : (probedCocycle F).shift g ⁻¹' B =ᵐ[ν] B := by
    filter_upwards [π.quasiMeasurePreserving.ae (G.ae_locus_shift g)] with u hu
    exact propext (not_congr (hu u.2))
  let H := (PairInvariant.mk (inv (1,0)) (inv (0,1))).restrict mb (binv (1,0)) (binv (0,1))
  let R := (ν B)⁻¹ • ν.restrict B
  have prob : IsProbabilityMeasure R := ⟨by dsimp only [R]; rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]; exact ENNReal.inv_mul_cancel charge (measure_ne_top ν B)⟩
  have hR : PairInvariant ((probedCocycle F).shift (1,0)) ((probedCocycle F).shift (0,1)) R :=
    ⟨H.time.smul_measure _,H.space.smul_measure _⟩
  have ac : R ≪ ν := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have mem : ∀ᵐ u ∂ R, u ∈ B := Measure.ae_smul_measure (ae_restrict_mem mb) _
  have nz (u : Ω × Probed r) (hu : u ∈ B) : u.2.1.val ≠ 0 := fun e => hu ((G.mem_locus_iff u).mpr (by rw [e]; exact Submodule.zero_mem _))
  obtain ⟨u₀,h₀⟩ := nonempty_of_measure_ne_zero charge
  let d : Directions r := ⟨normalize u₀.2.1.val,mem_sphere_zero_iff_norm.mpr (norm_normalize (nz u₀ h₀))⟩
  let proj (u : Ω × Probed r) : Ω × Directions r := (u.1,dir d u.2.1.val)
  have mProj : Measurable proj := measurable_fst.prodMk ((measurable_dir d).comp (measurable_subtype_coe.comp measurable_snd.fst))
  have comm (g : Cell) : proj ∘ (probedCocycle F).shift g =ᵐ[R] F.directionCocycle.shift g ∘ proj :=
    mem.mono fun u hu => Prod.ext rfl (dir_shift d g u.1 u.2.1 (nz u hu))
  let η := R.map proj
  have probη : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map mProj.aemeasurable
  have act : PairInvariant (F.directionCocycle.shift (1,0)) (F.directionCocycle.shift (0,1)) η :=
    hR.map_of_ae mProj (F.directionCocycle.measurable_shift _) (F.directionCocycle.measurable_shift _) (comm _) (comm _)
  have baseR : MeasurePreserving Prod.fst R μ := by
    have : IsProbabilityMeasure (R.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    obtain ⟨B',mB',good,unique⟩ := D.erg.exists_identifying_set
    exact ⟨measurable_fst,unique _ (hR.map_of_ae measurable_fst D.erg.time.measurable D.erg.space.measurable .rfl .rfl)
      ((ae_map_iff measurable_fst.aemeasurable mB').mpr (ac.ae_le (π.quasiMeasurePreserving.ae good)))⟩
  have baseη : MeasurePreserving Prod.fst η μ := MeasurePreserving.map_of_comp (f := proj) (g := Prod.fst) baseR measurable_fst mProj
  have test : ∀ᵐ u ∂η, F.synth u.1 u.2.val ∉ S.gens.space u.1 := by
    have hm : Measurable (fun u : Ω × Directions r => (u.1,F.synth u.1 u.2.val)) := by
      refine measurable_fst.prodMk (measurable_pi_lambda _ fun i => ?_)
      simp only [F.read_eq_sum]; apply Finset.measurable_fun_sum; intro j _
      exact ((measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)).mul ((F.measurable_eval i j).comp measurable_fst)
    apply (ae_map_iff mProj.aemeasurable ((S.gens.finiteField.graph.preimage hm).compl)).mpr
    filter_upwards [mem,baseR.quasiMeasurePreserving.ae G.ae_range_iff] with u hu hr
    exact fun e => hu ((G.mem_locus_iff u).mpr ((dir_mem_iff d (nz u hu) _).mp ((hr _).mpr e)))
  obtain ⟨c,he,hπ,ho⟩ := (act.ae_component_ergodic.and ((act.ae_component_factor D.erg baseη .rfl .rfl).and
    (act.ae_component_of_ae test))).exists
  exact ⟨⟨act.componentKernel c,inferInstance⟩,he,hπ,ho⟩

/-- Failure of a.e.-in-position, a.s.-in-state inclusion suffices: no condition on a preselected exceptional `q`. -/
theorem outside_of_not_inside [StandardBorelSpace Ω] (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ]
    (stat : StationaryOver κ μ (probedCocycle F)) (bad : ¬ G.Inside κ) :
    ∃ m : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F m := by
  have h : ∃ᶠ q in ae (volume : Measure Plane), ¬ (∀ᵐ u ∂κ q, u ∈ G.locus) := by simpa only [Filter.Frequently,not_not,Inside] using bad
  obtain ⟨q,hq,base,inv⟩ := (h.and_eventually stat).exists
  exact G.outside_at (κ q) base inv (fun hz => hq (mem_ae_iff.mpr hz))

end GaugeField
end
end E101.Model
