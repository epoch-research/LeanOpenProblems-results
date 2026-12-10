import Submission.E101.Bridge.RunCatalogue
import Submission.E101.Bridge.RunSequence

/-! # Positive quadratic physical crops from the concrete broad camera

The second K-catalogue is *not* the descent of the entire second ambient
menu. Descent of that menu could change the field (and hence the place
budget). Instead, keep the first K and rationalize the native sublists.
The same actual sample, as well as the same word, works cofinally often. -/
namespace E101.Bridge.Run
open E101.Bridge.Local Camera Process Weld Weld.Arithmetic MeasureTheory Filter Finset
open scoped Classical NumberField
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {m : ℕ}

/-- Concrete end-to-end producer. The actual word lies in a single number
field embedded in the original public field. All hypotheses refer to the
initial camera law; neither the sampler nor a deterministic weld bill is
left as an assumption. -/
theorem native_crops (L : Law Periods.k₀ μ gap X m) (hg : 0 < gap)
    (hb : Breadth.Broad (Breadth.ofChart L) (m-1)) : ∃ B > (0:ℝ), ∃ K : IntermediateField ℚ Periods.k₀,
    NumberField K ∧ ∃ menu : Finset K, 0 ∉ menu ∧ ∃ δ > (0:ℝ), ∃ z, Valid gap (X z) ∧ PatchLiftable (X z) ∧
      ∃ word : Word K, (∀ j l, word j l ∈ menu) ∧ ∃ᶠ n : ℕ in atTop,
        Nonempty (Crop (X z) δ B n (fun j l => ((K.val (word j l) : Periods.k₀):ℝ))) := by
  let _ : NeZero m := NeZero.of_pos ((by decide : 0 < 2).trans_le L.two_le)
  let loss : ℝ := 1/4; have hl : 0 < loss := by norm_num [loss]
  obtain ⟨a,ha,B,hB,again,f,first⟩ := first_and_reuse L hg hb (A := 2) le_rfl hl
  obtain ⟨s,⟨d⟩⟩ := first.exists
  let F := d.k₀Descent
  let P := Trial.placeCount F
  let γ := a/200; have hγ : 0 < γ := by dsimp [γ]; positivity
  let ε := γ/((P:ℝ)+1); have hε : 0 < ε := div_pos hγ (by positivity)
  let β := γ/4; have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨t,⟨d₂⟩,_⟩ := ((again ε hε β hβ).and (eventually_ge_atTop (s+1))).exists
  let C₂ := rationalCatalogue F.K.val.toRingHom d₂.cat
  have chance : loss + β/γ + 1/4 < 1 := by dsimp [loss,β]; field_simp; linarith
  have paid : (P:ℝ)*ε ≤ γ := calc
    _ ≤ ((P:ℝ)+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    _ = _ := by dsimp [ε]; field_simp
  have cheap : 25*(γ+(P:ℝ)*ε) < (1-loss)*a := by dsimp only [γ,loss] at *; linarith only [paid,ha]
  obtain ⟨menu,nz,δ,pos,z,valid,lift,word,mem,hit⟩ := from_bills F C₂
    (rational_broad _ _ d₂.broad) (rational_resolves F.K.val.toRingHom d₂.cat) hg ha.le hB.le hl (by norm_num [loss]) hγ hβ.le
    (by norm_num : 0 < (1/4:ℝ)) chance cheap
  exact ⟨B,hB,F.K,F.nf,menu,nz,δ,pos,z,valid,lift,word,mem,hit⟩

/-- Number-field-free spelling for a terminal obstruction. There are
actual nonzero *real coefficients*, not just projective ratio classes. -/
theorem physical_crops (L : Law Periods.k₀ μ gap X m) (hg : 0 < gap)
    (hb : Breadth.Broad (Breadth.ofChart L) (m-1)) : ∃ B > (0:ℝ), ∃ δ > (0:ℝ), ∃ word : Word ℝ,
    (∀ j l, word j l ≠ 0) ∧ ∃ z, Valid gap (X z) ∧ PatchLiftable (X z) ∧
      ∃ᶠ n : ℕ in atTop, Nonempty (Crop (X z) δ B n word) := by
  obtain ⟨B,hB,K,_,menu,nz,δ,pos,z,valid,lift,w,mem,hit⟩ := native_crops L hg hb
  refine ⟨B,hB,δ,pos,_,?_,z,valid,lift,hit⟩; intro j l
  exact (map_ne_zero (Periods.k₀.subtype.comp K.val.toRingHom)).mpr (fun eqn => nz (eqn ▸ mem j l))

end
end E101.Bridge.Run
