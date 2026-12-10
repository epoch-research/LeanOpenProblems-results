import Submission.OrdinaryGate25
import Submission.WindowSignal1

/-! # Finite normalized tangent tests on utility-gated ordinary windows

The obstruction is static, finite, and named in the original sample. Once it is
retained, the Euclidean residual is feasible for the literal compact selector
on *that* window; only selected, not hypothetical, marks reach the screen. -/

noncomputable section
namespace Erdos101.FiniteWindow25
open MeasureTheory Filter Set
open Ordinary29 (OrdinaryModel Plane)
open OrdinaryRows25 WindowClip25 ModelResidual OrdinaryGate25
open E101WindowSignal1 (Windows FiniteSource)
open E101RosterSelect1 (read energy Mark)
open E101MacroReroot1 (Source)
open E101OrdinaryMacro1 (SourceRows)

variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : ProbabilityMeasure Ω} (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))
  (q : Ω → ℕ → J → ℝ) {R : ℕ → ℝ} (V : Windows O.layout R)

/-- The witness records finitely many active names. Linear deviation is tested
on one *common* model for the entire roster, not separately on its elements. -/
def Cert (_n : ℕ) (x : Ω) (T : Finset ℕ) :=
  AffineLift (geometry O x) (q x ∘ Subtype.val) ∧
    ∃ (F : Finset (O.layout.line x)) (w : O.layout.line x → ℝ × ℝ),
      names O F = T ∧ Flex (geometry O x) w ∧ NoFit (model (geometry O x) (q x ∘ Subtype.val)) w F

/-- No samplewise global velocity needs to be chosen measurably. -/
theorem witness [Fintype J] {x : Ω} (hQ : AffineLift (geometry O x) (q x ∘ Subtype.val))
    (hf : ¬Complete O q x) :
    ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ O.layout.line x ∧ ∀ᶠ n : ℕ in atTop, Cert O q n x T := by
  classical
  unfold Complete at hf; push Not at hf
  obtain ⟨w,hw,hn⟩ := hf
  obtain ⟨F,_,hF⟩ := exists_noFit hn
  exact ⟨names O F,fun _ => mem_names O,Eventually.of_forall fun _ => ⟨hQ,F,w,rfl,hw,hF⟩⟩

/-- The pointwise coordinate cap depends on the total-count cutoff, not n. -/
abbrev D (a ρ : ℝ) (C : ℕ) : ℝ := coordBound a O.Δ (2*|O.M|) (C:ℝ) ρ

theorem D_nonneg {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (C : ℕ) : 0 ≤ D O a ρ C := by
  have hd := O.gap_pos; unfold D coordBound hitBound; positivity

/-- A good geometric window in the actual clock/slab producer. All pre-deletion
cardinality requirements are inside `Strip`; the fourth sibling may be lost. -/
def GateStrip (a ρ : ℝ) := ∀ (C n : ℕ) (d : ℝ) (y : V.gate C n d),
  ∃ S : Strip (geometry O y.val) (R n) a (C:ℝ) ρ, V.keep n y.val = names O S.keep

theorem admits_of_retained {C n : ℕ} {d a ρ : ℝ} (x : V.gate C n d)
    (hR : 0 < R n) (ha : 0 < a) (hρ : 0 < ρ) (hsmall : 4*a*(2*|O.M|) ≤ 1)
    (hstrip : GateStrip O V a ρ) {T : Finset ℕ} (hcert : Cert O q n x.val T) (hkeep : T ⊆ V.keep n x.val) :
    Admits O.layout (V.keep n) q (fun _ => R n) (D O a ρ C) x.val := by
  classical
  obtain ⟨hQ,F,w,rfl,hw,hno⟩ := hcert
  obtain ⟨S,hW⟩ := hstrip C n d x
  have hFS : F ⊆ S.keep := fun i hi =>
    (coe_mem_names O i).1 (hW ▸ hkeep ((coe_mem_names O i).2 hi))
  have H := arraySpec_of_noFit hno hFS hR
  let zi := normalizedArray (model (geometry O x.val) (q x.val ∘ Subtype.val)) w S.keep (R n)
  let z := activate O (extendArray S.keep zi)
  have hfz : ScaledFlex (geometry O x.val) S.keep (R n) (extendArray S.keep zi) :=
    scaledFlex_of_correction _ H hw (model_flex _ hQ)
  have hfit : Fits O.layout (V.keep n) q (fun _ => R n) x.val z := by
    apply (fits_iff_active O hW z).2; simp only [z,activate_comp]
    exact ⟨hfz,ModelRows25.rowsZero_of_arraySpec (geometry O x.val) _ S.keep _ H hR.ne' LinearMap.id⟩
  have hzero (i : ℕ) (hi : i ∉ V.keep n x.val) : z i = 0 := by
    rw [hW] at hi
    by_cases hei : i ∈ O.layout.line x.val
    · have hn : (⟨i,hei⟩ : O.layout.line x.val) ∉ S.keep := fun he => hi ((coe_mem_names O _).2 he)
      simp [z,activate,hei,extend_notMem _ _ hn]
    · simp [z,activate,hei]
  have hen : (∑ i ∈ V.keep n x.val, ((z i).1^2+(z i).2^2)) = R n := by
    rw [hW,energy_names]; simpa [z] using extend_energy H
  refine ⟨z,hfit,hzero,hen,?_⟩
  intro i; by_cases hi : i ∈ V.keep n x.val
  · exact bound_fit O S hW hfit hen.le hR ha (by positivity) hρ hsmall i hi
  · simpa only [weight,hzero _ hi,Prod.fst_zero,Prod.snd_zero,abs_zero,zero_add] using D_nonneg O ha hρ C

/-- All four retained names satisfy one true affine row, even with unrestricted
clock and arbitrary exception budget d. No row is read on a dummy label. -/
theorem sourceRows {C n : ℕ} {a ρ A : ℝ} {x : Ω} {z : Mark ℕ (D O a ρ C)}
    (hf : Fits O.layout (V.keep n) q (fun _ => R n) x (read z)) :
    SourceRows O.layout x (R n) A (V.bad n x) z := by
  intro e he _hclock hB
  obtain ⟨u,v,h⟩ := ((fits_iff O x (read z)).mp hf).1 e he
  refine ⟨u,v,fun j => h j ?_⟩
  rw [V.keep_eq]; exact Finset.mem_sdiff.mpr ⟨O.layout.mem_slab.mpr ⟨O.layout.live x e he j,(hB j).1⟩,(hB j).2⟩

variable {a ρ : ℝ} [Countable J]

/-- Ungated on purpose: the *source* is restricted to the utility gate, not
the feasible Borel flag. This avoids imposing measurability on a tangent. -/
def selected (ha : 0 < a) (hρ : 0 < ρ) (hq : ∀ i j, Measurable (fun x => q x i j)) (C n : ℕ) :
    Selection O.layout (V.keep n) q (fun _ => R n) (D O a ρ C) univ :=
  selection O.layout (D_nonneg O ha hρ C) (V.measurable_keep n) hq measurable_const MeasurableSet.univ

/-- Attach any actual empirical screen reading this flag and array. Only the
readout equalities are passed in: all tangent rows, support, energy and finite
witness detection are proved for the resulting `FiniteSource`. -/
def source {H : ℕ → Type*} [∀ C, MeasurableSpace (H C)] [∀ C, TopologicalSpace (H C)]
    (A : ℝ) (hR : ∀ n, 0 < R n) (ha : 0 < a) (hρ : 0 < ρ) (hsmall : 4*a*(2*|O.M|) ≤ 1)
    (hstrip : GateStrip O V a ρ) (hq : ∀ i j, Measurable (fun x => q x i j))
    (ok : ∀ C, Set (H C)) (hc : ∀ C, IsClopen (ok C)) (b : ∀ C, H C) (hblank : ∀ C, b C ∉ ok C)
    (s : ∀ C n d, Source (V.gate C n d) (H C) (Mark ℕ (D O a ρ C)))
    (hw : ∀ C n d (y : V.gate C n d), (s C n d).w y = (selected O q V ha hρ hq C n).z y.val)
    (hs : ∀ C n d (y : V.gate C n d), (s C n d).h y ∈ ok C ↔ y.val ∈ (selected O q V ha hρ hq C n).flag) :
    FiniteSource V A (D O a ρ) H (Cert O q) where
  nonneg := D_nonneg O ha hρ
  success := ok
  clopen := hc
  blank := b
  blank_fails := hblank
  onGate := s
  rows C n d y := by rw [hw]; exact sourceRows O q V ((selected O q V ha hρ hq C n).fits _)
  supported C n d y _ := by rw [hw]; exact (selected O q V ha hρ hq C n).support _
  normalized C n d y h := by
    rw [hw]; simpa only [energy,E101RosterSelect1.dprod,sq] using
      (selected O q V ha hρ hq C n).energy _ ((hs C n d y).mp h)
  detect C n d y T hcert hT := (hs C n d y).mpr <| (selected O q V ha hρ hq C n).mem_of_admits (mem_univ _) <|
    admits_of_retained O q V y (hR n) ha hρ hsmall hstrip hcert hT

end Erdos101.FiniteWindow25
