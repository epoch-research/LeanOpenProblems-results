import Submission.E101.Field.GaugeDrawing
import Submission.E101.Field.GaugeRow

/-! # The actual wire potential and algebraicity on retained closed walks -/

namespace E101.Gauge.Drawing
open Matrix Critical QPoly
noncomputable section
variable {W S : Type*} {b n : ℕ} (D : Drawing W S) {z : W → Vec b} {P : QPoly b}

/-- Projective coefficient relations at a row of the drawing. -/
theorem rowCoeffs (hs : D.Symbols z P) (p : S) {A B : Vec b}
    (aff : ∀ i, z (D.wire p i) = B - D.v (D.wire p i) • A) : P.RowCoeffs A B :=
  rowCoeffs_of_four (D.transverse p) aff (hs p)

theorem factor_at_mark (hs : D.Symbols z P) (p : S) {A B : Vec b}
    (aff : ∀ i, z (D.wire p i) = B - D.v (D.wire p i) • A) (i : Fin 4) (q : Plane) :
    z (D.wire p i) ⬝ᵥ P.quad q = (q.2-D.v (D.wire p i)*q.1)*((P.siteL A B).1*q.1+(P.siteL A B).2*q.2) := by
  rw [aff i]; exact (D.rowCoeffs hs p aff).factor _ q

/-- Any marked chord, even when its endpoints were assigned independent
witnesses for row affinity. The equality is of *both* coordinates of `L`. -/
theorem siteL_eq_of_same_wire (hs : D.Symbols z P) {p p' : S} {A B A' B' : Vec b}
    (aff : ∀ i, z (D.wire p i) = B - D.v (D.wire p i) • A)
    (aff' : ∀ i, z (D.wire p' i) = B' - D.v (D.wire p' i) • A')
    {i j : Fin 4} (same : D.wire p i = D.wire p' j) : P.siteL A B = P.siteL A' B' := by
  rw [← (D.rowCoeffs hs p aff).wireL_eq (aff i),same,(D.rowCoeffs hs p' aff').wireL_eq (aff' j)]

/-- The *same* potential works for all marked comparisons, including two
different choices of third witness for the same ordered pair. -/
theorem edgeLog_eq (hs : D.Symbols z P) (aff : D.AffineRows z) {w : W × Fin 2 → ℝ}
    (rep : D.Represents z P w) {c : ComparisonCycle W n} (hc : D.CycleOn c) (e : Fin n) :
    c.edgeLog D.v (fun l => w (l,1)) e = P.wireS (D.h (c.target e)) (D.v (c.target e)) (z (c.target e)) -
      P.wireS (D.h (c.wire e)) (D.v (c.wire e)) (z (c.wire e)) := by
  obtain ⟨p,i,j,k,_,hi,hj,ei,ej,ek⟩ := hc e
  obtain ⟨A,B,hab⟩ := aff p
  have H := (D.rowCoeffs hs p hab).comparison hab (D.inc p) i j k ((D.transverse p).ne hi) ((D.transverse p).ne hj)
  have eqn := (D.represents_iff hs w).mp rep p
  simpa only [ComparisonCycle.edgeLog, ← ei, ← ej, ← ek, eqn, profileMap_a] using! H.1.trans H.2.symm

theorem hasWirePotential (hs : D.Symbols z P) (aff : D.AffineRows z) {w : W × Fin 2 → ℝ}
    (rep : D.Represents z P w) {c : ComparisonCycle W n} (hc : D.CycleOn c) :
    c.HasWirePotential D.v (fun l => w (l,1)) :=
  ⟨fun l => P.wireS (D.h l) (D.v l) (z l), D.edgeLog_eq hs aff rep hc⟩

/-- **Algebraic handoff.** For each motion extending on the entire parent
`D`, one polynomial represents its full profiles *on the output*. It need
not represent the motion elsewhere. Only walks surviving the cut are tested.
No polynomial selection across motions or measurable motion basis is used. -/
theorem isAlgebraic_retained_period (keep : Set S) (aff : (D.restrict keep).AffineRows z)
    (extendsOnOutput : ∀ w, D.Compatible w → ∃ P : QPoly b,
      (D.restrict keep).Symbols z P ∧ (D.restrict keep).Represents z P w)
    {c : ComparisonCycle W n} (hc : (D.restrict keep).CycleOn c) : IsAlgebraic ℚ (c.period D.v) := by
  apply Critical.isAlgebraic_period_of_profile_potential D.wire D.h D.v (fun p => (D.pos p).1)
    (fun p => (D.pos p).2) D.inc c ((D.restrict keep).regular_of_cycleOn hc)
  intro w hw
  obtain ⟨P,hs,rep⟩ := extendsOnOutput w hw
  exact (D.restrict keep).hasWirePotential hs aff rep hc

end
end E101.Gauge.Drawing
