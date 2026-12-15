import Submission.Z.Pay

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

/-- Macroscopic crossings on a line. -/
def cone (l : Line z) (x r : ℝ) (g : Line z → ℝ) (t : Line z) :=
  if l.role = t.role then 0 else tent x r (l.inter t) * g t

def Rate (l : Line z) (g : Line z → ℝ) (p : ℝ) :=
  ∀ x r : ℝ, 0 < r → Sum (cone l x r g) (l.θ x r * p)

lemma bounded_one (s : Stream) : Bounded s one := ⟨1,one_pos,by simp [one]⟩

lemma Line.fund (l : Line z) : Rate l (fun _ => 1) 1 := by
  intro x r _
  rw [mul_one]
  refine ⟨ray l x r one,ray_loc l _ _ (bounded_one _),fun t => ?_,rfl⟩
  rw [ray_val l t x r (bounded_one _),cone, show limU z.time (fun i => one (parent i) (l.pair t i)) = 1
    from (tendsto_const_nhds (x := (1:ℝ)) (f := z.U)).limUnder_eq]

lemma Line.nonneg (l : Line z) (x : ℝ) {r : ℝ} (h : 0 < r) : 0 ≤ l.θ x r := by
  simpa using (l.fund x r h).pos (fun t => by unfold cone tent; split <;> simp)

def closedTo (l : Line z) (p : Pt) (δ : ℝ) := |l.m * p.1 + l.b - p.2| < δ

/-- Two separated clusters of active lines of each of the three families. -/
def Diverse (z : Lens Y C F) := ∃ p : Pt, ‖p‖ = 1 ∧
  ∀ i : R, ∀ δ : ℝ, 0 < δ →
    (Thick fun l : Line z => l.Active ∧ l.role = i ∧ closedTo l 0 δ) ∧
    (Thick fun l : Line z => l.Active ∧ l.role = i ∧ closedTo l p δ)

def Seen (z : Lens Y C F) (i : R) (m : ℝ) := ∃ H : ℝ, ∀ δ : ℝ, 0 < δ →
  Thick fun l : Line z => l.Active ∧ l.role = i ∧ |l.b| ≤ H ∧ |l.m - m| < δ

def Varied (z : Lens Y C F) := ∃ i m m', m ≠ m' ∧ Seen z i m ∧ Seen z i m'

def Gates (z : Lens Y C F) := ∀ i m, Seen z i m → ∀ δ : ℝ, 0 < δ →
  ∃ g : Line z → ℝ,
    (∀ t, 0 ≤ g t ∧ (g t ≠ 0 → t.Active ∧ t.role = i ∧ |t.m - m| < δ)) ∧
    ∀ l : Line z, l.Active → l.role ≠ i → ∃ p : ℝ, 0 < p ∧ Rate l g p

def Flat (z : Lens Y C F) := ∀ l : Line z, l.Active →
  0 < l.θ 0 1 ∧ ∀ x r : ℝ, 0 < r → l.θ x r = l.θ 0 1 * r^2

def mean (l : Line z) (g : Pay) := limU z.time (fun i => g (parent i) (l.home i))

/-- Abbreviation for a price and prediction for a single bounded observation. -/
structure Predict (s : Stream) (C f g : Pay) : Prop where
  b : Bounded s f
  pred : Bounded s g
  steady : Calm s C g
  err : Quiet s C (f-g)

def mode (i : R) (x r : ℝ) (l : Line z) :=
  open Classical in if l.Active ∧ l.role = i then tent x r l.m else 0

def ask (Y : Pulse a τ) (j : R) (x r : ℝ) : Pay := fun i p =>
  if p.2.1 = j then Y.z i p.swap * tent x r ((Y.p i).b.m p.2) else 0

def Equipped (Y : Pulse a τ) (C : Pay) : Prop :=
  ∀ i : R, ∀ x r : ℚ, 0 < r → ∃ g, Predict Y.s C (ask Y i x r) g

end Erdos104.Z
