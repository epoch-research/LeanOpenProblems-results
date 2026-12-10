import Submission.OrbitPins104
import Submission.PairedDrawing32

/-!
# Paired-static entry point for the same physical pin diagram

Only this optional module needs the paired shell. Its occurrence bound is the
one already proved for `P.drawing`; no second or globally injective companion
map is requested from `P`. In a clean-marks client one may pass
`PairedTransfer.realPaired_of_clean clean` as the last argument.
-/
noncomputable section
namespace Erdos104.OrbitDrawing.Physical
open ParallelDrift OrbitWindow OrbitShell RadiusGeom RealLens ShellSeed Filter MeasureTheory
open scoped Asymptotics

variable {active : Cell → Prop} {e : Equiv.Perm (V active)} {M : Set Cell} {a w0 η : ℝ}
  {Ω ι : Type*} [MeasurableSpace Ω] {τ : Cell → Ω → Ω} {A : Set Ω}
  {π : Measure (Ω × Fin 3)} {T : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)}
  {φ : ι → Ω × Fin 3 → ℝ} {w : Ω × Fin 3 → ℝ} {ω : Ω}

/-- The same fixed seed and persistent rows, using the finite real estimate
only on paired witnesses. A general unpaired `RealStatic` is not required. -/
theorem exists_fixed_pin_diagram_of_areaControl_paired (P : Physical e)
    (ctl : AreaControl τ A π T φ w ω) (hw : ∀ u, 0 ≤ w u)
    (hA : ∀ x, active x → τ x ω ∈ A) (hjump : ∀ t : V active, 1 + (jump e t : ℝ) ≤ w (rooted τ ω t))
    (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s)
    (hreg : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ L : ℝ,
      ∀ c k, rooted τ ω (clock e c.val k) ∈ MarkClock.regularSet π T φ ε B →
        (geometry e hf H s hs).Regular c k w0 η δ L)
    (b : Budget a) (hw0 : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1) (hsite : ∃ x ∈ M, active x)
    (hch : P.SiteChords M) (hrec : (geometry e hf H s hs).Recurrent w0 η) (paired : PairedTransfer.RealPaired) :
    let D := P.drawing hf H s hs
    let S (n : ℕ) := D.trueBall (finiteBalls hf H s hs) (Clocks.ratio b ^ n)
    ∃ n₀ : ℕ, let F := seedField D.p (S n₀)
      ((fun n => ((off F D.p (S n)).card : ℝ)) =o[atTop] (fun n : ℕ => Clocks.ratio b ^ n)) ∧
        Nonempty (CofullPins.Diagram F (Pt Hyperreal) ℕ atTop) := by
  obtain ⟨⟨W,_,growth⟩,herr⟩ := estimates_of_areaControl ctl hw hA hjump hf H s hs hreg b
  exact P.exists_fixed_pin_diagram_of_cofull hf H s hs b hw0 hη hη' hsite hch hrec growth
    ((P.drawing hf H s hs).cofull_of_real_paired (finiteBalls hf H s hs) b hw0 hη hη' herr growth paired)

end Erdos104.OrbitDrawing.Physical
