import Submission.P.Live

/-! Stationary coordinates. On marked triples they are affine functions of
slope (separately for each triple). -/
noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology

abbrev Vec (ι : Type) := ι → ℝ
abbrev slot (e : Edge) (j : R) : Pair := (v e j, v e (j+1))
lemma diff (j : R) : j ≠ j+1 := by fin_cases j <;> decide
lemma in_dots (e : Edge) (j : R) : slot e j ∈ dots e := dots_iff.mpr ⟨_,_,diff j,rfl⟩

def rel (m h : R → ℝ) : ℝ :=
  (m 1-m 2)*h 0 + (m 2-m 0)*h 1 + (m 0-m 1)*h 2

variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

def slope (Y : Pulse a τ) : Pay := fun i p => (Y.p i).b.m p.1
abbrev read (f : Pay) (i : ℕ) (e : Edge) (j : R) := f i (slot e j)

def err (Y : Pulse a τ) (f : Pay) (i : ℕ) (e : Edge) :=
  rel (read (slope Y) i e) (read f i e)

abbrev Fee := ℕ → Edge → ℝ

def Low (Y : Pulse a τ) (g : Fee) : Prop :=
  Tendsto (fun i => (∑ e ∈ Y.E i, |g i e|) / Y.size i ^ 2) Y.U (𝓝 0)

def Fine (Y : Pulse a τ) (C : Pay) (g : Fee) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Y.U, ∀ e ∈ Y.E i, |g i e| ≤ ε * C i (slot e 0)

structure Scalar (Y : Pulse a τ) (f : Pay) : Prop where
  bound : Bounded Y.s f
  slow : Slow Y.s f
  fits : Low Y (err Y f)

structure Paid (Y : Pulse a τ) (C f : Pay) : Prop where
  calm : Calm Y.s C f
  fine : Fine Y C (err Y f)

structure Lab (Y : Pulse a τ) (ι : Type) where
  h : ι → Pay
  ok : ∀ j, Scalar Y (h j)
  o : ι
  m : ι
  normed : ∀ᶠ i in Y.U, ∀ p ∈ Y.A i, h o i p = 1 ∧ h m i p = slope Y i p

variable {ι : Type} [Fintype ι]

namespace Lab
variable (h : Lab Y ι)
abbrev vec (i : ℕ) (p : Pair) : Vec ι := fun j => h.h j i p
abbrev tag (i : ℕ) (e : Edge) (j : R) := h.vec i (slot e j)
abbrev val {F : ℕ → System} {C : Pay} {z : Lens Y C F} (l : Line z) : Vec ι := fun j => mean l (h.h j)

/-- Read a continuous test on the active partner at a row entry. -/
def ask (r : R) (φ : Vec ι → ℝ) : Pay := fun i p =>
  if p.2.1 = r then Y.z i p.swap * φ (h.vec i p.swap) else 0

def test (r : R) (φ : Vec ι → ℝ) (l : Line z) : ℝ :=
  open Classical in if l.Active ∧ l.role = r then φ (h.val l) else 0

/-- Mark support on bounded portions of the picture. -/
def Supp (z : Lens Y C F) (r : R) (x : Vec ι) : Prop :=
  ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → Thick (fun l : Line z =>
    l.Active ∧ l.role = r ∧ |l.b| ≤ B ∧ dist (h.val l) x < ε)
end Lab

/-- A countable supply of test neighborhoods. -/
abbrev Bin (ι : Type) := (ι → ℚ) × ℚ

def bump (b : Bin ι) (x : Vec ι) := max 0 ((b.2:ℝ) - dist x (fun j => (b.1 j:ℝ)))

structure EquippedLab (h : Lab Y ι) (C : Pay) : Prop where
  bank : Bank Y C
  equip : Equipped Y C
  paid : ∀ j, Paid Y C (h.h j)
  bins : ∀ r b, ∃ g, Predict Y.s C (h.ask r (bump b)) g

/-- Independent coordinates on an active magnified sample. -/
def Full (h : Lab Y ι) (z : Lens Y C F) :=
  ∀ u : Vec ι, (∀ r x, h.Supp z r x → u ⬝ᵥ x = 0) → u = 0

def Achieve (a : Frame) (τ : ℝ) (n : ℕ) :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : Pulse a τ) (h : Lab Y ι) (C : Pay) (F : ℕ → System)
    (z : Lens Y C F), Fintype.card ι = n ∧ EquippedLab h C ∧ Full h z
end Erdos104.L
