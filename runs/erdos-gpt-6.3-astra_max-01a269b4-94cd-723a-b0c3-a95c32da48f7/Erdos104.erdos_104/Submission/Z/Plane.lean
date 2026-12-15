import Submission.Z.Base
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology

variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System}

namespace Lens
variable (z : Lens Y C F)
abbrev time (_z : Lens Y C F) := Y.t.zoom
abbrev U (_z : Lens Y C F) := Y.t.zoom.U

def expense (H : ℝ) (i : ℕ) (l : V) : ℝ :=
  (∑ p ∈ row ((z.atI i).patch H) l, C (parent i) p)/(k i:ℝ)
end Lens

abbrev Cost := ℕ → V → ℝ

/-- A line of finite offset, with the usual row cost on each bounded interval. -/
structure Line (z : Lens Y C F) where
  seq : ℕ → V
  mem : ∀ᶠ i in z.U, seq i ∈ (z.atI i).L
  loc : Bd z.time (fun i => (z.atI i).b (seq i))
  paid : ∀ H : ℝ, Bd z.time (fun i => z.expense H i (seq i))

/-- Width and uniform bound of a compactly supported expression on line space. -/
def Localized (z : Lens Y C F) (f : Cost) : Prop := ∃ H : ℝ, 0 < H ∧ ∀ᶠ i in z.U,
    ∀ l ∈ (z.atI i).L, |f i l| ≤ H ∧ (f i l ≠ 0 → |(z.atI i).b l| ≤ H)

abbrev tot (z : Lens Y C F) (f : Cost) (i : ℕ) :=
  (∑ l ∈ (z.atI i).L, f i l) / (k i:ℝ)

def massL (z : Lens Y C F) (f : Cost) := limU z.time (tot z f)

namespace Line
variable {z : Lens Y C F}
noncomputable def role (l : Line z) : R := (z.time.fixed fun i => (l.seq i).1).choose

theorem fixed (l : Line z) : ∀ᶠ i in z.U, (l.seq i).1 = l.role :=
  (z.time.fixed fun i => (l.seq i).1).choose_spec

abbrev onL (l : Line z) (f : Cost) := fun i => f i (l.seq i)
abbrev val (l : Line z) (f : Cost) := limU z.time (l.onL f)
abbrev m (l : Line z) := l.val (fun i => (z.atI i).m)
abbrev b (l : Line z) := l.val (fun i => (z.atI i).b)
abbrev point (l : Line z) (x : ℝ) : Pt := (x, l.m*x + l.b)
abbrev home (l : Line z) (i : ℕ) := (z.atI i).home (l.seq i)
abbrev Active (l : Line z) : Prop := ∀ᶠ i in z.U, l.home i ∈ Y.A (parent i)
abbrev pair (l t : Line z) (i : ℕ) : Pair := (l.seq i, t.seq i)
abbrev inter (l t : Line z) := (t.b - l.b)/(l.m - t.m)
end Line

variable {z : Lens Y C F}

/-- Incidences followed in a bounded part of one of the rows. -/
structure Probe (l : Line z) (p : ℕ → Pair) : Prop where
  mem : ∀ᶠ i in z.U, p i ∈ row (z.atI i).P (l.seq i)
  loc : Bd z.time (fun i => (z.atI i).x (p i))

/-- For a rank average, a tent function localizes its abscissa. -/
def tent (x r t : ℝ) := max 0 (r-|t-x|)

def ray (l : Line z) (x r : ℝ) (f : Pay) : Cost := fun i t =>
    if t.1 = (l.seq i).1 then 0 else
      tent x r ((z.atI i).X (l.seq i,t)) * f (parent i) (l.seq i,t)

abbrev one : Pay := fun _ _ => 1
abbrev Line.θ (l : Line z) (x r : ℝ) := massL z (ray l x r one)

end Erdos104.Z
