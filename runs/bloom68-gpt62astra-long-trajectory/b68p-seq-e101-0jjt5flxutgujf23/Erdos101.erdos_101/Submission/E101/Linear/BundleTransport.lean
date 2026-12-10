import Submission.E101.Linear.BundleErgodic
import Submission.E101.Linear.BundleLab
import Submission.E101.Stationary.SceneryCocycle

/-! # Strict Borel rebasing in the profile bundle

`T g z` takes coefficients in the old frame to coefficients in the frame at
`g +ᵥ z`. It is not in general the identity, even when both frames use the
first available pivot list. Values off one invariant conull Borel set are
totalized by the zero reading and the identity rebase.
-/
namespace E101.Bundle
open Process Motion Stationary MeasureTheory Module LinearMap Set Filter Function
noncomputable section

variable (Ω : Type*) [MeasurableSpace Ω] [AddAction Cell Ω]

/-- A strict cocycle of linear isomorphisms with its actual affine-profile
readout. `Frames` below identifies the image and asserts independence a.e. -/
structure ProfileFrame (r : ℕ) where
  synth : Ω → Vec r →ₗ[ℝ] Profile
  measurable_eval : ∀ i j, Measurable fun z => synth z (unitVec j) i
  T : Cell → Ω → Vec r ≃ₗ[ℝ] Vec r
  measurable_T : ∀ g c j, Measurable fun z => T g z c j
  zero : ∀ z c, T 0 z c = c
  add : ∀ g h z c, T (g+h) z c = T g (h +ᵥ z) (T h z c)
  shift : ∀ g z c, synth (g +ᵥ z) (T g z c) = lab g (synth z c)

variable {Ω} {r : ℕ}
namespace ProfileFrame
variable (F : ProfileFrame Ω r)

/-- At slot `(i,0)` this is the intercept row; at `(i,1)` it is the slope. -/
def eval (z : Ω) (i : FlagSlot) (j : Fin r) : ℝ := F.synth z (unitVec j) i

theorem read_eq_sum (z : Ω) (c : Vec r) (i : FlagSlot) :
    F.synth z c i = ∑ j, c j * F.eval z i j := by
  have h := congrArg (fun v : Vec r => F.synth z v i) ((Pi.basisFun ℝ (Fin r)).sum_repr c)
  simpa [eval,Pi.basisFun_apply,unitVec,Finset.sum_apply] using h.symm

theorem measurable_read (c : Vec r) (i : FlagSlot) : Measurable fun z => F.synth z c i := by
  simp only [F.read_eq_sum]; exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (F.measurable_eval i j)

/-- Both physical transport laws, also on padded slots. -/
theorem shift_k (g : Cell) (z : Ω) (c : Vec r) (i : Flag) :
    F.synth (g +ᵥ z) (F.T g z c) (i,0) = F.synth z c (Code.moveFlag g i,0) + (g.1 : ℝ) * F.synth z c (Code.moveFlag g i,1) :=
  congrFun (F.shift g z c) (i,0)

theorem shift_a (g : Cell) (z : Ω) (c : Vec r) (i : Flag) :
    F.synth (g +ᵥ z) (F.T g z c) (i,1) = F.synth z c (Code.moveFlag g i,1) := congrFun (F.shift g z c) (i,1)

/-- The actual affine-in-time scalar on the named flag. -/
def atTime (z : Ω) (c : Vec r) (i : Flag) (t : ℝ) : ℝ := F.synth z c (i,0) + t * F.synth z c (i,1)

theorem atTime_shift (g : Cell) (z : Ω) (c : Vec r) (i : Flag) (t : ℝ) :
    F.atTime (g +ᵥ z) (F.T g z c) i t = F.atTime z c (Code.moveFlag g i) ((g.1 : ℝ) + t) := by
  simp only [atTime,F.shift_k,F.shift_a]; ring

/-- Inverse transport is the return trip, with the correct shifted base. -/
theorem inverse_transfer (g : Cell) (z : Ω) (c : Vec r) : F.T (-g) (g +ᵥ z) (F.T g z c) = c := by
  rw [← F.add, neg_add_cancel, F.zero]

/-- In particular the cocycle API has the pointwise laws required for frozen
seeds. The coefficient space itself is not asserted to be compact. -/
def toCocycle : Scenery.Cocycle Ω (Vec r) where
  transport g z := ⟨F.T g z, (F.T g z).toLinearMap.continuous_of_finiteDimensional⟩
  meas g c := measurable_pi_lambda _ (F.measurable_T g c)
  zero := F.zero
  add := F.add

/-- Faithfulness and exact spanning, not only an upper bound on the range. -/
def Frames (μ : Measure Ω) (V : Ω → Submodule ℝ Profile) : Prop :=
  ∀ᵐ z ∂μ, Injective (F.synth z) ∧ LinearMap.range (F.synth z) = V z

/-- Frame columns can be appended to gauge columns or restricted via the
generic generator API, including on a base with extra randomness. -/
def generators : Generators Ω (Fin r) FlagSlot := ⟨fun z j i => F.eval z i j, fun j i => F.measurable_eval i j⟩

@[simp] theorem generators_space (z : Ω) : F.generators.space z = LinearMap.range (F.synth z) := by
  rw [Generators.space,← Fintype.range_linearCombination]; congr 1
  apply LinearMap.ext; intro c; funext i
  simpa only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,generators] using (F.read_eq_sum z c i).symm

end ProfileFrame

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}

/-- Generic construction for *any* bounded Borel field of profiles whose
space (not its supplied generators) transforms by the physical lab map. -/
theorem BorelField.exists_profileFrame [IsProbabilityMeasure μ] (V : BorelField Ω FlagSlot) (erg : ErgodicLaw μ)
    (b : ℕ) (bound : ∀ᵐ z ∂μ, FiniteDimensional ℝ (V.space z) ∧ finrank ℝ (V.space z) ≤ b)
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, (V.space z).map (lab g).toLinearMap = V.space (g +ᵥ z)) :
    ∃ r ≤ b, ∃ F : ProfileFrame Ω r, F.Frames μ V.space := by
  classical
  obtain ⟨r,hr,hd⟩ := V.exists_dim erg b bound fun g => (cov g).mono fun z hz => ⟨(lab g).ofSubmodules _ _ hz⟩
  obtain ⟨s,ms,full,inv,hs⟩ := exists_invariant_good erg (hd.and (ae_all_iff.mpr cov))
  let _ := ms.standardBorel
  obtain ⟨B⟩ := exists_readFrame_of_graph (fun z : s => V.space z.val)
    (V.comap Subtype.val measurable_subtype_coe).graph (fun z => (hs z z.property).1)
  let move (g : Cell) (z : s) : s := ⟨g +ᵥ z.val,(inv g _).2 z.property⟩
  have mm (g : Cell) : Measurable (move g) := ((measurable_const_vadd g).comp measurable_subtype_coe).subtype_mk
  let S (z : Ω) : Vec r →ₗ[ℝ] Profile := if h : z ∈ s then (V.space z).subtype ∘ₗ (B.basisMap ⟨z,h⟩).toLinearMap else 0
  let L g (z : s) := (lab g).ofSubmodules _ _ ((hs z z.property).2 g)
  let U g (z : s) := (B.basisMap z).trans ((L g z).trans (B.basisMap (move g z)).symm)
  let T g (z : Ω) := if h : z ∈ s then U g ⟨z,h⟩ else LinearEquiv.refl ℝ (Vec r)
  have trans g z c : S (g +ᵥ z) (T g z c) = lab g (S z c) := by
    by_cases h : z ∈ s
    · simp only [S,T,dif_pos h,dif_pos ((inv g z).2 h),U,LinearEquiv.trans_apply,LinearMap.comp_apply,
        LinearEquiv.coe_coe, Submodule.subtype_apply]
      exact congrArg Subtype.val ((B.basisMap (move g ⟨z,h⟩)).apply_symm_apply _)
    · simp [S,T,h,mt (inv g z).1 h]
  have inj z (h : z ∈ s) : Injective (S z) := by
    simp only [S,dif_pos h]; exact Subtype.val_injective.comp (B.basisMap _).injective
  have mU g c j : Measurable fun z => U g z c j := by
    simp only [U,LinearEquiv.trans_apply,B.coords, L,LinearEquiv.ofSubmodules_apply]
    apply measurable_pick _ (fun i => (B.measurable_pivot j i).preimage (mm g))
    apply measurable_lab
    intro i; simp only [B.reconstruct]; exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (B.measurable_column i j)
  let F : ProfileFrame Ω r := {
    synth := S
    measurable_eval := fun i j => by
      simp only [S,apply_dite (fun f : Vec r →ₗ[ℝ] Profile => f (unitVec j) i)]
      exact (B.measurable_column i j).dite measurable_const ms
    T := T
    measurable_T := fun g c j => by
      simp only [T,apply_dite (fun e : Vec r ≃ₗ[ℝ] Vec r => e c j)]
      exact (mU g c j).dite measurable_const ms
    shift := trans
    zero := fun z c => by
      by_cases h : z ∈ s
      · apply inj z h; simpa only [zero_vadd,lab_apply,labMap_zero] using trans 0 z c
      · simp [T,h]
    add := fun g h z c => by
      by_cases hz : z ∈ s
      · apply inj _ ((inv (g+h) z).2 hz)
        calc S ((g+h) +ᵥ z) (T (g+h) z c) = labMap (g+h) (S z c) := trans ..
          _ = lab g (lab h (S z c)) := labMap_add ..
          _ = _ := by rw [← trans h z c, ← trans g, add_vadd]
      · simp [T,hz,mt (inv h z).1 hz] }
  refine ⟨r,hr,F,full.mono fun z hz => ⟨inj z hz, ?_⟩⟩
  change LinearMap.range (S z) = V.space z
  simp only [S,dif_pos hz,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]

end
end E101.Bundle
