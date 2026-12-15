import Submission.G.Save

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

abbrev partner (Y : Pulse a τ) (f g : Pay) : Pay := fun i p => Y.z i p.swap * (f i p.swap * g i p.swap)

abbrev Mat (ι : Type) := ι → Vec ι
abbrev Chart (ι : Type) := ι → ι → Pay

def Known (h : Lab Y ι) (C : Pay) (g : Chart ι) :=
  ∀ j k, Predict Y.s C (partner Y (h.h j) (h.h k)) (g j k)

abbrev route (z : Lens Y C F) (g : Chart ι) : Chart ι := fun j k => inner z (g j k)

abbrev predMat (g : Chart ι) (i : ℕ) (p : Pair) : Mat ι := fun j k => g j k i p
abbrev predVec (d : ι → Pay) (i : ℕ) (p : Pair) : Vec ι := fun j => d j i p

abbrev gm (g : Chart ι) (l : Line z) : Mat ι := fun j k => mean l (g j k)

abbrev prod (A : Mat ι) (x : Vec ι) : Vec ι := fun j => A j ⬝ᵥ x

/-- The values, fits and predictions at a root. -/
abbrev Item (ι : Type) := Vec ι × ℝ × Mat ι × Vec ι
abbrev item (h : Lab Y ι) (f : Pay) (g : Chart ι) (d : ι → Pay) (i : ℕ) (p : Pair) : Item ι :=
  (h.vec i p, f i p, predMat g i p, predVec d i p)

def solves (R : ℝ) (w : Item ι) : Prop := ∃ t : Vec ι, ‖t‖ ≤ R ∧ w.2.1 = t ⬝ᵥ w.1 ∧ w.2.2.2 = prod w.2.2.1 t

def loss (B : ℝ) (w : Item ι) : ℝ := Metric.infDist w {v | solves B v}

structure Ahead (h : Lab Y ι) (f C : Pay) (g : Chart ι) (d : ι → Pay) : Prop where
  eq : EquippedLab h C
  eq' : ∃ h' : Lab Y (Option ι), h'.h none = f ∧ (∀ j, h'.h (some j) = h.h j) ∧ EquippedLab h' C
  gr : Known h C g
  pr : ∀ j, Predict Y.s C (partner Y (h.h j) f) (d j)

def maximal (a : Frame) (τ : ℝ) (ι : Type) [Fintype ι] : Prop := ¬Achieve a τ (Fintype.card ι+1)

def Norming (h : Lab Y ι) (z : Lens Y C F) (B D : ℝ) :=
  ∀ t : Vec ι, (∀ j x, h.Supp z j x → |t ⬝ᵥ x| ≤ B) → ‖t‖ ≤ D

abbrev gItem (h : Lab Y ι) (f : Pay) (g : Chart ι) (d : ι → Pay) (l : Line z) : Item ι :=
  (h.val l, mean l f, gm g l, fun j => mean l (d j))

abbrev liftVec (u : Vec (Option ι)) : Vec ι := fun j => u (some j)

def Bounds (s : Stream) (f : Pay) (B : ℝ) := ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |f i p| ≤ B

end Erdos104.G
