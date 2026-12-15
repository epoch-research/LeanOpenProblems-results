import Submission.B.Bound

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

abbrev Null (s : Stream) (f : Pay) := Tendsto (fun i => (s i).avg fun p => |f i p|) s.U (𝓝 0)

/-- A slow observable, with a recorded upper bound and variation. -/
structure Watch (s : Stream) (f : Pay) : Prop where
  bound : Bounded s f
  slow : Slow s f

structure See (s : Stream) (C f : Pay) : Prop where
  bound : Bounded s f
  calm : Calm s C f

/-- A constraint on a positive population of crossings. -/
def Heavy (Y : Pulse a τ) (S : ℕ → Finset Pair) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in Y.U, S i ⊆ Y.A i ∧ δ * Y.size i^2 ≤ (S i).card

def Holds (Y : Pulse a τ) (C : Pay) (f : Pay) : Prop :=
  ∀ {F : ℕ → System} (z : Lens Y C F) (l : Line z), l.Active → 0 ≤ mean l f

def ask0 (h : Lab Y ι) (φ : Vec ι → ℝ) : Pay := fun i p =>
  Y.z i p.swap * φ (h.vec i p.swap)

def vals (h : Lab Y ι) (x : Vec ι) (l : Line z) : ℝ :=
  open Classical in if l.Active then x ⬝ᵥ h.val l else 0

def Saved (h : Lab Y ι) (hh : EquippedLab h C) (w : Crop z) (D : Pay) :=
  ∀ {F' : ℕ → System} (z' : Lens w.pulse D F') (r : R) (x : Vec ι),
    h.Supp z r x → (h.pass hh w).Supp z' r x

abbrev minus (Y : Pulse a τ) (f : Pay) : Pay := fun i p => min 0 (Y.z i p * f i p)

theorem self_target (Y : Pulse a τ) : Target Y Y.E := by
  obtain ⟨δ,hd,h⟩ := Y.live.freq
  exact ⟨δ,hd,h.mono fun _ hi => ⟨Finset.Subset.refl _,hi⟩⟩

end Erdos104.G
