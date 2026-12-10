import Submission.E101.Model.DescentState
import Submission.E101.Model.NormalizeOutside
import Submission.E101.Model.Refit

/-! # One strict decrease on an ergodic extension

After the directions and then the scalar amplitude have been sampled,
only the new scalar readings (not the finite jets of a reference origin)
are attached to the static marks.
-/
namespace E101.Model.Descent
open Process Stationary MeasureTheory E101.Bundle Radial Normalize Function
noncomputable section
variable {gap : ℝ} (s : State gap) {n : ℕ}

/-- Strictly lower the integer bound or represent all measured restrictions
of full-parent motions by symbol polynomials. -/
theorem step (hg : 0 < gap) (hn : s.Bounded n) :
    (∀ᵐ z ∂s.law, s.space z ≤ s.S.gens.space z) ∨
      ∃ k < n, ∃ t : State gap, t.Bounded k := by
  classical
  obtain ⟨d,_,F,fr,phys,⟨chart⟩⟩ := s.S.prepare hg s.U (s.physical hg)
  rcases chart.outside_or_gauge phys s.carriers with ⟨η,out⟩ | equal
  swap
  · left; filter_upwards [fr,equal] with z hz he; rw [hz.2] at he; exact le_sup_left.trans_eq he
  right
  let _ := directionAction F
  let _ := directionAction_measurable F
  let c (z : s.Base × Directions d) := z.2.val
  obtain ⟨L,ν,N,hπ,outside⟩ := out.exists_normalized hg phys (fr.mono fun _ h => h.1)
  let _ := L.action
  let _ := L.measurable_action
  let Λ := (s.Base × Directions d) × Fiber ℝ
  let π (z : Λ) := z.1.1
  let m := (ν : Measure Λ)
  have comm (g : Cell) (z : Λ) : π (g +ᵥ z) = g +ᵥ π z := rfl
  let marks := N.appendMarks (pullMarks s.M out.base (fun _ _ => rfl))
  let w := profile (directionFrame F) c
  have inside : ∀ᵐ z ∂m, w z ∈ s.space (π z) ⊔ s.S.gens.space (π z) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae fr] with z hz
    exact hz.2.le ((F.synth (π z)).mem_range_self _)
  have draw : IsDrawing m gap (s.X ∘ π) := N.drawing
  obtain ⟨aff,H,⟨pure⟩,_,inc⟩ := exists_augmented_carriers s.S (π := π) hπ.quasiMeasurePreserving draw marks w
    (.of_forall fun _ _ _ _ => rfl) (N.compatible.mono fun _ h => h 0)
    (N.parallel.mono fun _ h p i _ => ⟨rfl,h (p,i)⟩)
  let T := H.setup marks (appendFeature s.φ) (measurable_appendFeature s.φ s.S.meas) aff
  let U := pullFrame s.U π hπ.measurable comm
  have frame : U.FramesParent m (s.P ∘ π) (s.X ∘ π) := hπ.quasiMeasurePreserving.ae s.frame
  obtain ⟨r,_,U',frame'⟩ := U.exists_mask_parent draw.erg frame H.bits H.meas H.equivariant
  let t : State gap := {
    Base := Λ, prob := ν, P := s.P ∘ π, X := H.Y, valid := hπ.quasiMeasurePreserving.ae s.valid,
    D := H.drawing, bits := fun z p => H.bits z p && s.bits (π z) p,
    mask := (hπ.quasiMeasurePreserving.ae s.mask).mono fun z eqn =>
      (congrArg (·.mask (H.bits z)) eqn).trans (mask_mask ..),
    r := r, U := U', frame := frame', A := fun i => s.A i × ℝ, M := H.marks marks, b := _, φ := _, S := T, carriers := pure }
  have lt : ∀ᵐ z ∂m, t.loss z < n := by
    filter_upwards [inc,frame',inside,outside,hπ.quasiMeasurePreserving.ae s.frame,hπ.quasiMeasurePreserving.ae hn]
      with z hi hz hmem hnew he bound
    have : FiniteDimensional ℝ (s.S.gens.space (π z)) := by rw [s.S.gens_space]; infer_instance
    have sub := deficit_lt_after_adjoin_cut (s.space (π z)) (s.S.gens.space (π z)) hmem hnew (H.bits z) (T.gens.space z) hi
    have eqn : t.space z = (s.space (π z)).map (cut (H.bits z)) :=
      hz.2.trans ((parentSpace_mask ..).trans (congrArg (·.map (cut (H.bits z))) he.2.symm))
    change deficit (t.space z) (T.gens.space z) < n
    rw [eqn]; exact sub.trans_le bound
  obtain ⟨z,hz⟩ := lt.exists
  exact ⟨n-1,by omega,t,lt.mono fun _ h => by omega⟩

end
end E101.Model.Descent
