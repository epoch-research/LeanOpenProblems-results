import Mathlib

namespace PP
open Finset SimpleGraph

inductive Link where
  | spine (i : ℕ)
  | arm (i j : ℕ)
  deriving DecidableEq, Repr

inductive Pos where
  | hub (i : ℕ)
  | direct (i : ℕ)
  | tip (i j : ℕ)
  | mid (l : Link) (s : ℕ)
  deriving DecidableEq, Repr

@[simp] def Pos.Root : Pos → Prop
  | .direct _ | .tip _ _ => True
  | _ => False
instance (x : Pos) : Decidable x.Root := by cases x <;> simp only [Pos.Root] <;> infer_instance

structure Page where
  k : ℕ
  lo : ℕ
  hi : ℕ  -- half-open [lo,hi)
  m : ℕ → ℕ

def Page.hubs (T : Page) : Finset ℕ := Ico T.lo T.hi
def Page.links (T : Page) : Finset Link :=
  ((Ico T.lo (T.hi-1)).image Link.spine) ∪ (T.hubs.biUnion fun i => (range (T.m i)).image (Link.arm i))
@[simp] def Link.start : Link → Pos
  | .spine i | .arm i _ => .hub i
@[simp] def Link.stop : Link → Pos
  | .spine i => .hub (i+1)
  | .arm i j => .tip i j

def Link.atPos (l : Link) (k s : ℕ) : Pos :=
  if s = 0 then l.start else if s = k then l.stop else .mid l s

def Page.roots (T : Page) : Finset Pos :=
  (T.hubs.image Pos.direct) ∪ (T.hubs.biUnion fun i => (range (T.m i)).image (Pos.tip i))
def Page.interiors (T : Page) : Finset Pos :=
  (T.hubs.image Pos.hub) ∪ (T.links.biUnion fun l => (Ico 1 T.k).image (Pos.mid l))
def Page.vertices (T : Page) : Finset Pos := T.roots ∪ T.interiors
def Page.edges (T : Page) : Finset (Pos × Pos) :=
  (T.hubs.image fun i => (Pos.hub i, Pos.direct i)) ∪
    (T.links.biUnion fun l => (range T.k).image fun s => (l.atPos T.k s, l.atPos T.k (s+1)))

def Page.p (T : Page) : ℕ := T.hi - T.lo - 1 + ∑ i ∈ T.hubs, T.m i
def Page.e (T : Page) : ℕ := T.hi - T.lo + T.k * T.p
def Page.a (T : Page) : ℕ := T.hi - T.lo + (T.k - 1) * T.p
def Page.sub (T : Page) (i j : ℕ) : Page := { T with lo := i, hi := j }

def Page.Budget (T : Page) (β : ℝ) : Prop := ∀ i j : ℕ, T.lo ≤ i → i < j → j ≤ T.hi →
  ((T.sub i j).p : ℝ) ≤ β * (T.sub i j).e

/-- Disjoint pages off equally-labelled roots. Values off the finite support are immaterial. -/
def Fits {V : Type} (T : Page) (t : ℕ) (G : SimpleGraph V) (f : Fin t → Pos → V) : Prop :=
  (∀ i, ∀ e ∈ T.edges, G.Adj (f i e.1) (f i e.2)) ∧
  ∀ i j, ∀ x ∈ T.vertices, ∀ y ∈ T.vertices,
    f i x = f j y ↔ x = y ∧ (i = j ∨ x.Root)
def Packed {V : Type} (T : Page) (t : ℕ) (G : SimpleGraph V) : Prop := ∃ f, Fits T t G f

def Oriented {V : Type} (T : Page) (t : ℕ) (G : SimpleGraph V) (col : V → Bool) (b : Bool) : Prop :=
  ∃ f, Fits T t G f ∧ ∀ i, col (f i (.hub T.lo)) = b

def Proper {V : Type} (G : SimpleGraph V) (col : V → Bool) : Prop := ∀ ⦃v w⦄, G.Adj v w → col v ≠ col w

noncomputable section
open Classical

def codeg {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) : ℕ :=
  (univ.filter fun v => G.Adj x v ∧ G.Adj y v).card

def badTwo {V : Type} [Fintype V] (G : SimpleGraph V) (B : ℕ) : Finset (V × V × V) :=
  univ.filter fun q => q.1 ≠ q.2.2 ∧ G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧ B < codeg G q.1 q.2.2

/-- Hereditary oriented light-host estimate. Degree scale may be any natural number. -/
def LightBound (T : Page) (β : ℝ) : Prop := ∀ t : ℕ, 0 < t → ∀ K : ℕ, 1 ≤ K → ∀ c : ℝ, 0 < c →
  ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : ℕ,
    C * (n : ℝ)^β ≤ d → ∀ (G : SimpleGraph (Fin n)) (col : Fin n → Bool), Proper G col →
    (∀ v, G.degree v ≤ K*d) → c * n * d ≤ G.edgeFinset.card →
    ((badTwo G B).card : ℝ) ≤ ε * n * (d : ℝ)^2 → ∀ b, Oriented T t G col b

def HeavyBound (T : Page) : Prop := ∀ t : ℕ, 0 < t → ∀ K : ℕ, 1 ≤ K → ∀ ε : ℝ, 0 < ε →
  ∃ B d₀ : ℕ, ∀ n d : ℕ, d₀ ≤ d → ∀ (G : SimpleGraph (Fin n)) (col : Fin n → Bool), Proper G col →
    (∀ v, G.degree v ≤ K*d) → ε * n * (d : ℝ)^2 < (badTwo G B).card → Packed T t G

end
end PP
