import Submission.E101.Linear.BundleFull

/-! # Reframing a tracked space after gauge enlargement or further thinning

Only the *span* of the gauge columns has to be transported, not each chosen
column. New frames are for exact linear images and automatically drop
redundant columns. No bound on the kernel of a recomputed smaller drawing.
-/
namespace E101.Bundle
open Module Submodule LinearMap Set Process Stationary Motion MeasureTheory Function Filter
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}

/-- Covariance of a space, as opposed to a chosen tuple of generators. -/
def Covariant (μ : Measure Ω) (V : Ω → Submodule ℝ Profile) :=
  ∀ g : Cell, ∀ᵐ z ∂μ, (V z).map (lab g).toLinearMap = V (g +ᵥ z)

theorem Covariant.sup {U G : Ω → Submodule ℝ Profile} (hU : Covariant μ U) (hG : Covariant μ G) :
    Covariant μ fun z => U z ⊔ G z := fun g => by
  filter_upwards [hU g,hG g] with z hu hg; rw [Submodule.map_sup,hu,hg]

/-- Both physical coefficients and all ports of one cell use the same bit. -/
def cut (b : Keep.Bits) : Profile →ₗ[ℝ] Profile := retain fun s => b s.1.1

theorem cut_lab (b : Keep.Bits) (g : Cell) : (lab g).toLinearMap.comp (cut b) = (cut (Keep.shift g b)).comp (lab g).toLinearMap := by
  apply LinearMap.ext; intro w; funext ⟨i,c⟩
  fin_cases c <;> cases h : b (g+i.1) <;> simp [cut, Code.moveFlag,h]

theorem Covariant.cut {V : Ω → Submodule ℝ Profile} (hv : Covariant μ V) {b : Ω → Keep.Bits}
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z)) : Covariant μ fun z => (V z).map (cut (b z)) := fun g => by
  filter_upwards [hv g,he g] with z hz hb
  rw [← Submodule.map_comp,cut_lab,Submodule.map_comp,hz,hb]

namespace Generators
variable {J : Type*} (A : Generators Ω J FlagSlot)

def mask (b : Ω → Keep.Bits) (hm : Measurable b) : Generators Ω J FlagSlot :=
  A.restrict (fun z s => b z s.1.1) (fun s => (measurable_pi_apply s.1.1).comp hm)

omit [AddAction Cell Ω] in
@[simp] theorem space_mask (b : Ω → Keep.Bits) (hm) (z : Ω) : (A.mask b hm).space z = (A.space z).map (cut (b z)) :=
  space_restrict ..

/-- Strict transported frame from finite Borel columns, with no rank or
independence hypothesis on the chosen presentation. -/
theorem exists_profileFrame [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    [Fintype J] (erg : ErgodicLaw μ) (cov : Covariant μ A.space) :
    ∃ d ≤ Fintype.card J, ∃ F : ProfileFrame Ω d, F.Frames μ A.space := by
  apply A.finiteField.exists_profileFrame erg _ _ cov
  exact .of_forall fun z => ⟨Module.Finite.span_of_finite ℝ (Set.finite_range _),finrank_range_le_card _⟩

end Generators
namespace ProfileFrame
variable {r : ℕ} (F : ProfileFrame Ω r)

theorem map_range (g : Cell) (z : Ω) :
    (LinearMap.range (F.synth z)).map (lab g).toLinearMap = LinearMap.range (F.synth (g +ᵥ z)) := by
  ext w; constructor
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩; exact ⟨F.T g z c,F.shift ..⟩
  · rintro ⟨c,rfl⟩; obtain ⟨v,rfl⟩ := (F.T g z).surjective c
    exact ⟨_,⟨v,rfl⟩,(F.shift ..).symm⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (erg : ErgodicLaw μ)
include erg

/-- Restrict the frame columns and extract a basis of their image. The new
rank may go down. The output is still a *strict* transported frame. -/
theorem exists_mask (b : Ω → Keep.Bits) (hm : Measurable b)
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z)) :
    ∃ d ≤ r, ∃ H : ProfileFrame Ω d, H.Frames μ fun z => (LinearMap.range (F.synth z)).map (cut (b z)) := by
  have cov : Covariant μ fun z => LinearMap.range (F.synth z) := fun g => .of_forall (F.map_range g)
  have eqS : (F.generators.mask b hm).space = fun z => (LinearMap.range (F.synth z)).map (cut (b z)) :=
    funext fun z => by rw [Generators.space_mask,generators_space]
  obtain ⟨d,hd,H,hH⟩ := (F.generators.mask b hm).exists_profileFrame erg (eqS.symm ▸ cov.cut he)
  exact ⟨d,by simpa using hd,H,eqS ▸ hH⟩

/-- In particular full-parent spanning status survives a second mask, with
*the original parent* on the right. -/
theorem exists_mask_parent {P X : Ω → Code} (spans : F.FramesParent μ P X) (b : Ω → Keep.Bits) (hm : Measurable b)
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z)) :
    ∃ d ≤ r, ∃ H : ProfileFrame Ω d, H.FramesParent μ P fun z => (X z).mask (b z) := by
  obtain ⟨d,hd,H,hH⟩ := F.exists_mask erg b hm he
  refine ⟨d,hd,H,?_⟩
  filter_upwards [hH,spans] with z hz hf
  exact ⟨hz.1, by rw [parentSpace_mask, hz.2, hf.2]; rfl⟩

/-- Adjoin finitely many (possibly dependent) gauge generators. Use this
with `exists_mask` for any number of subsequent restrictions. -/
theorem exists_addGauge {m : ℕ} (G : Generators Ω (Fin m) FlagSlot) (cov : Covariant μ G.space) :
    ∃ d ≤ r+m, ∃ H : ProfileFrame Ω d, H.Frames μ fun z => LinearMap.range (F.synth z) ⊔ G.space z := by
  have hF : Covariant μ fun z => LinearMap.range (F.synth z) := fun g => .of_forall (F.map_range g)
  have eqS : (F.generators.append G).space = fun z => LinearMap.range (F.synth z) ⊔ G.space z :=
    funext fun z => by rw [Generators.space_append,generators_space]
  obtain ⟨d,hd,H,hH⟩ := (F.generators.append G).exists_profileFrame erg (eqS.symm ▸ hF.sup cov)
  exact ⟨d,by simpa using hd,H,eqS ▸ hH⟩

/-- Compatible gauge columns give a physical frame of the enlarged space,
without requiring that the new columns extend to the original parent. -/
theorem exists_addGauge_physical {X : Ω → Code} {gap : ℝ} (D : IsDrawing μ gap X) (hg : 0 < gap)
    (phys : F.Physical μ X) {m : ℕ} (G : Generators Ω (Fin m) FlagSlot) (cov : Covariant μ G.space)
    (hG : ∀ᵐ z ∂μ, ∀ j, G.col z j ∈ full (flagRows (X z))) :
    ∃ d ≤ r+m, ∃ H : ProfileFrame Ω d, (H.Frames μ fun z => LinearMap.range (F.synth z) ⊔ G.space z) ∧ H.Physical μ X := by
  obtain ⟨d,hd,H,hH⟩ := F.exists_addGauge erg G cov
  refine ⟨d,hd,H,hH,H.physical_of_mem D hg ?_⟩
  filter_upwards [phys.range_le D hg,hG,hH] with z hf hg' hh c
  exact (sup_le hf (span_le.mpr (Set.forall_mem_range.mpr hg'))) (hh.2.le ((H.synth z).mem_range_self c))

end ProfileFrame

/-- After adding gauges, reframing, and further restricting, compare against
*any* gauge containing the image of the old one. This pays at most the old
deficit, not the ambient dimension of the new masked kernel. -/
theorem deficit_sum_cut_le (U G H : Submodule ℝ Profile) [FiniteDimensional ℝ U] [FiniteDimensional ℝ G]
    (b : Keep.Bits) (incl : G.map (cut b) ≤ H) : deficit ((U ⊔ G).map (cut b)) H ≤ deficit U G := by
  have he : (U ⊔ G).map G.mkQ = U.map G.mkQ := by rw [Submodule.map_sup,mkQ_map_self,sup_bot_eq]
  exact (deficit_map_le (U ⊔ G) G (cut b) H incl).trans_eq (congrArg (fun S : Submodule ℝ _ => finrank ℝ S) he)

/-- Deficit zero is the actual spanning test (finite-dimensional tracked
space); it is not the `finrank = 0` convention for infinite dimension. -/
theorem deficit_zero_iff (U G : Submodule ℝ Profile) [FiniteDimensional ℝ U] : deficit U G = 0 ↔ U ≤ G := by
  rw [deficit,Submodule.finrank_eq_zero,← le_bot_iff,Submodule.map_le_iff_le_comap,Submodule.comap_bot,ker_mkQ]

/-- One new vector outside the old gauge in the old sum pays a strict rank
drop, even with a subsequent mask and enlargement of the restricted gauge. -/
theorem deficit_lt_after_adjoin_cut (U G : Submodule ℝ Profile) [FiniteDimensional ℝ U] [FiniteDimensional ℝ G]
    {u : Profile} (hu : u ∈ U ⊔ G) (new : u ∉ G) (b : Keep.Bits) (H : Submodule ℝ Profile)
    (incl : (G ⊔ ℝ ∙ u).map (cut b) ≤ H) : deficit (U.map (cut b)) H < deficit U G :=
  (deficit_map_le _ _ _ _ incl).trans_lt <| deficit_lt_of_gauge U G _
    (left_lt_sup.mpr (mt (span_singleton_le_iff_mem ..).mp new)) (sup_le le_sup_right ((span_singleton_le_iff_mem ..).mpr hu))

omit [AddAction Cell Ω] in
theorem Generators.measurable_finrank {L I : Type*} [Fintype L] [Countable I] (B : Generators Ω L I) :
    Measurable fun z => finrank ℝ (B.space z) := by
  apply measurable_to_countable'; intro n
  change MeasurableSet {z | finrank ℝ (B.space z) = n}
  convert B.finiteField.stratum n using 1
  ext z; exact ⟨fun h => ⟨Module.Finite.span_of_finite ℝ (Set.finite_range _),h⟩,And.right⟩

omit [AddAction Cell Ω] in
/-- The integer used for quotient bookkeeping is a Borel test, even when
rank drops in either finite generator list. -/
theorem Generators.measurable_deficit {J K : Type*} [Fintype J] [Fintype K] (A : Generators Ω J FlagSlot)
    (G : Generators Ω K FlagSlot) : Measurable fun z => deficit (A.space z) (G.space z) := by
  have eq z : deficit (A.space z) (G.space z) = finrank ℝ ((A.append G).space z) - finrank ℝ (G.space z) := by
    let _ : FiniteDimensional ℝ (A.space z) := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    let _ : FiniteDimensional ℝ (G.space z) := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    rw [deficit_eq_sub,Generators.space_append]
  simp only [eq]; exact (A.append G).measurable_finrank.sub G.measurable_finrank

end
end E101.Bundle
