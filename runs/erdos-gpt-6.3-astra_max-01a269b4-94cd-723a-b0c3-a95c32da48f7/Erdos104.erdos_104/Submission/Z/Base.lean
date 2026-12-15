import Submission.Z.Time

/-! A growing sample of active rows of circles, and a magnifying glass
whose population scale is independent of the original limit. -/
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology

variable {a : Frame}
structure Page (a : Frame) where
  b : Scene a
  small : 4*b.ε*a.K ≤ 1
  n : Net (ChartD a.K)
  E : System
  rows : Rows n.P (fun p => (n.x p).1)
  sub : E ⊆ b.E
  marks : Marks n E
  hit : ∀ e ∈ E, n.p e = b.p e
  line : n.L ⊆ verts b.E
  slope : ∀ l c d, (l,c) ∈ n.P → (l,d) ∈ n.P →
      |(n.x (l,c)).2 - (n.x (l,d)).2 - b.m l * ((n.x (l,c)).1 - (n.x (l,d)).1)| ≤
        b.ε * |(n.x (l,c)).1 - (n.x (l,d)).1|

structure Book (a : Frame) where
  t : T.Time
  p : ℕ → Page a
  size : ℕ → ℝ
  pos : ∀ i, 0 < size i
  big : Tendsto size t.U atTop
  tiny : Tendsto (fun i => (p i).b.ε) t.U (𝓝 0)
  count : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in t.U, ((p i).n.L.card:ℝ) ≤ B*size i

abbrev Book.U (b : Book a) := b.t.U
abbrev Book.s (b : Book a) : Stream :=
  ⟨b.t, fun i => (b.p i).rows.clock (b.size i ^ 2) (sq_pos_of_pos (b.pos i))⟩
abbrev Book.E (b : Book a) (i : ℕ) := (b.p i).E

structure Pulse (a : Frame) (τ : ℝ) extends Book a where
  A : ℕ → Finset Pair
  live : Live toBook.s toBook.E A τ

variable {τ : ℝ}

abbrev Pulse.z (X : Pulse a τ) (i : ℕ) := flag (X.A i)
abbrev Pulse.w (X : Pulse a τ) (i : ℕ) := flag (marked (X.E i))

def Target (X : Pulse a τ) (F : ℕ → System) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in X.U, F i ⊆ X.E i ∧ δ * X.size i ^ 2 ≤ (F i).card

/-- The error at a single step may be multiplied by a fixed spatial budget. -/
def Tiny (s : Stream) (C f : Pay) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, ∀ p ∈ (s i).P, |f i p| ≤ ε*C i p

def Calm (s : Stream) (C f : Pay) : Prop :=
  Tiny s C (fun i p => f i ((s i).step p) - f i p)

structure Bank (X : Pulse a τ) (C : Pay) : Prop where
  pos : Budget X.s C
  onLine : Calm X.s C X.z
  freq : Capped X.s C (fun i p => τ * X.z i p - X.w i p)

/-- Focus on a dense test population F; we keep all marks E as well as all
crossings P in the data. -/
structure Lens (X : Pulse a τ) (C : Pay) (F : ℕ → System) where
  e : ℕ → Edge
  f : ℕ → Edge
  r : ℕ → ℝ
  pos : ∀ i, 0 < r i
  bound : ℕ → ℝ
  factor : ∀ j, 1 ≤ bound j
  bank : Bank X C
  check : ∀ᶠ i in X.t.zoom.U,
    F (parent i) ⊆ X.E (parent i) ∧
    e i ∈ F (parent i) ∧ f i ∈ F (parent i) ∧
    let n := (X.p (parent i)).n
    dist (n.p (e i)) (n.p (f i)) = r i ∧
    (∀ j : ℕ, 1 ≤ j → (k i:ℝ)^2 ≤ bound j * hits n (F (parent i)) (e i) (r i/j) ∧
      (k i:ℝ)^2 ≤ bound j * hits n (F (parent i)) (f i) (r i/j)) ∧
    (∀ j : ℕ, 1 ≤ j → price n.P n.x (C (parent i))
      (Metric.closedBall (n.p (e i)) (j*r i)) ≤ bound j * (k i)^2)

/-- Basic scaled configurations referred to a window. -/
structure View (a : Frame) where
  page : Page a
  e : Edge
  r : ℝ
  pos : 0 < r

abbrev giant (a : Frame) := 10000*a.K^6

namespace View
variable (v : View a)
abbrev L := v.page.n.L
abbrev P := v.page.n.P
abbrev m := v.page.b.m
abbrev E := v.page.E
abbrev ε := v.page.b.ε
abbrev x (p : Pair) := (v.r)⁻¹ • (v.page.n.x p - v.page.n.p v.e)
abbrev X (p : Pair) := (v.x p).1
abbrev Y (p : Pair) := (v.x p).2
abbrev pt (e : Edge) := v.x (M.v e 0,M.v e 1)
def root (l : V) := M.v v.e (if l.1 = 0 then 1 else 0)
abbrev home (l : V) : Pair := (l,v.root l)
def b (l : V) := v.Y (v.home l) - v.m l * v.X (v.home l)
def zone (H : ℝ) := v.L.filter fun l => |v.b l| ≤ H
def patch (H : ℝ) := cut v.P v.x (Metric.closedBall 0 H)
end View

namespace Lens
variable {Y : Pulse a τ} {C : Pay} {F : ℕ → System} (z : Lens Y C F)
-- Short names for the zoomed data (with explicit dot notation).
abbrev atI (i : ℕ) : View a := ⟨Y.p (parent i),z.e i,z.r i,z.pos i⟩
end Lens
end Erdos104.Z
