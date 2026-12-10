import Submission.E101.Field.GaugeSpace
import Submission.E101.Field.CriticalSites

/-! # Used wires of a true labelled drawing and restrictions of full profiles -/

namespace E101.Gauge
open Matrix Critical
noncomputable section

/-- A pathwise drawing; no finiteness, measure, global concurrency cap or
independence assumption. Only the four designated incidences at a row matter. -/
structure Drawing (W S : Type*) where
  wire : S → Fin 4 ↪ W
  h : W → ℝ
  v : W → ℝ
  pos : S → Plane
  inc : ∀ p i, (pos p).2 = h (wire p i) + v (wire p i)*(pos p).1
  transverse : ∀ p, Function.Injective fun i => v (wire p i)

namespace Drawing
variable {W S : Type*} {b : ℕ} (D : Drawing W S)

/-- Restrict the rows, not the meaning of the wire labels. -/
def restrict (keep : Set S) : Drawing W keep where
  wire p := D.wire p
  h := D.h
  v := D.v
  pos p := D.pos p
  inc p := D.inc p
  transverse p := D.transverse p

/-- Features are named by wire but need only interpolate on marked rows. -/
def AffineRows (z : W → Vec b) : Prop := ∀ p, ∃ A B, ∀ i, z (D.wire p i) = B - D.v (D.wire p i) • A

def Symbols (z : W → Vec b) (P : QPoly b) : Prop :=
  ∀ p i, P.symbol (D.v (D.wire p i)) (z (D.wire p i)) = 0

/-- Unused labels impose no coefficient tests. -/
def usedCodes (z : W → Vec b) : Set (ℝ × Vec b) :=
  {c | ∃ p i, c = (D.v (D.wire p i),z (D.wire p i))}

theorem symbols_iff (z : W → Vec b) (P : QPoly b) :
    D.Symbols z P ↔ P ∈ QPoly.symbolSpace (D.usedCodes z) := by
  constructor
  · rintro hs _ ⟨p,i,rfl⟩; exact hs p i
  · exact fun h p i => h _ ⟨p,i,rfl⟩

theorem symbols_of_mem {C : Set (ℝ × Vec b)} {z : W → Vec b} {P : QPoly b}
    (incl : D.usedCodes z ⊆ C) (hP : P ∈ QPoly.symbolSpace C) : D.Symbols z P :=
  fun p i => hP _ (incl ⟨p,i,rfl⟩)

/-- All times on each used wire, not only the value at the row. -/
def Represents (z : W → Vec b) (P : QPoly b) (w : W × Fin 2 → ℝ) : Prop :=
  ∀ p i t, w (D.wire p i,0) + t*w (D.wire p i,1) =
    z (D.wire p i) ⬝ᵥ P.eval (t,D.h (D.wire p i) + D.v (D.wire p i)*t)

abbrev Compatible := ProfileCompatible D.wire D.v (fun p => (D.pos p).1)

theorem represents_iff {z : W → Vec b} {P : QPoly b} (hs : D.Symbols z P) (w : W × Fin 2 → ℝ) :
    D.Represents z P w ↔ ∀ p i c, w (D.wire p i,c) = profileMap D.h D.v z P (D.wire p i,c) := by
  constructor
  · intro H p i
    have e (t : ℝ) := (H p i t).trans (P.affine_on_wire _ _ _ (hs p i) t)
    have k : w (D.wire p i,0) = P.offset (D.h (D.wire p i)) (z (D.wire p i)) := by simpa using e 0
    have a := e 1
    intro c; fin_cases c
    · exact k
    · change w (D.wire p i,1) = P.slope _ _ _
      linarith only [k,a]
  · intro H p i t
    rw [P.affine_on_wire _ _ _ (hs p i),H p i 0,H p i 1,profileMap_k,profileMap_a]

/-- Compatibility at a mark uses the actual incidence: the four readings
are of the *same* `P(pos p)`. -/
theorem compatible_of_represents {z : W → Vec b} {P : QPoly b} {w : W × Fin 2 → ℝ}
    (aff : D.AffineRows z) (H : D.Represents z P w) : D.Compatible w := by
  intro p; obtain ⟨A,B,h⟩ := aff p
  refine ⟨B ⬝ᵥ P.eval (D.pos p), -(A ⬝ᵥ P.eval (D.pos p)), fun i => ?_⟩
  rw [H p i, ← D.inc p i, h i]
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul]; ring

theorem profileCompatible {z : W → Vec b} {P : QPoly b} (aff : D.AffineRows z) (hs : D.Symbols z P) :
    D.Compatible (profileMap D.h D.v z P) :=
  D.compatible_of_represents aff ((D.represents_iff hs _).2 fun _ _ _ => rfl)

/-- Each oriented edge, including the closing edge, has a genuine marked
third witness. Reversing an edge uses the same test with `i,j` exchanged. -/
def CycleOn {n : ℕ} (c : ComparisonCycle W n) : Prop := ∀ e, ∃ (p : S) (i j k : Fin 4),
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ D.wire p i = c.wire e ∧ D.wire p j = c.target e ∧ D.wire p k = c.third e

theorem regular_of_cycleOn {n : ℕ} {c : ComparisonCycle W n} (hc : D.CycleOn c) : c.Regular D.v := by
  intro e; obtain ⟨p,i,j,k,_,hi,hj,ei,ej,ek⟩ := hc e
  rw [← ei,← ej,← ek]
  exact ⟨(D.transverse p).ne hi,(D.transverse p).ne hj⟩

end Drawing
end
end E101.Gauge
