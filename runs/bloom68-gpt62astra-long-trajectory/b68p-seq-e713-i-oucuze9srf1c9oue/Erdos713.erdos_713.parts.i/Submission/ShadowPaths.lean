import Submission.ShadowPattern

/-! Finite path and support counts. Every variable is a vertex of the same
ordinary simple graph; only the indicated incidences are required. -/

namespace Shadow713
open Finset SimpleGraph

variable {V : Type*}

def Path3 (G : SimpleGraph V) (a i j b : V) : Prop :=
  G.Adj a i ∧ G.Adj i j ∧ G.Adj j b ∧ a ≠ b ∧ a ≠ j ∧ i ≠ b

def Path4 (G : SimpleGraph V) (a h z m b : V) : Prop :=
  G.Adj a h ∧ G.Adj h z ∧ G.Adj z m ∧ G.Adj m b ∧
    a ≠ b ∧ a ≠ z ∧ a ≠ m ∧ h ≠ m ∧ h ≠ b ∧ z ≠ b

def HexPair (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ h z m i, Path4 G x h z m y ∧ G.Adj x i ∧ G.Adj y i ∧ i ≠ h ∧ i ≠ z ∧ i ≠ m

def SquareFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, a ≠ b → ∀ ⦃x y⦄, G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y

def Safe (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ (∃ x, G.Adj a x ∧ G.Adj b x) ∧ ¬ HexPair G a b

def Far (G : SimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ ¬ ∃ x, G.Adj a x ∧ G.Adj b x

def Channel (G : SimpleGraph V) (a h z m b : V) : Prop :=
  Path4 G a h z m b ∧ Safe G a z ∧ Safe G b z

noncomputable section
open scoped Classical
variable [Fintype V]

def paths3 (G : SimpleGraph V) (a b : V) : Finset (V × V) :=
  univ.filter fun (i,j) ↦ Path3 G a i j b

def P3 (G : SimpleGraph V) (a b : V) : ℕ := (paths3 G a b).card

def tail3 (G : SimpleGraph V) (s : ℕ) : ℕ :=
  ∑ a, ∑ b, if s < P3 G a b then P3 G a b else 0

def excess3 (G : SimpleGraph V) : ℕ := ∑ a, ∑ b, (P3 G a b - 1)

def hexPairs (G : SimpleGraph V) : Finset (V × V) := univ.filter fun (a,b) ↦ HexPair G a b

def deg (G : SimpleGraph V) (a : V) : ℕ := (univ.filter (G.Adj a)).card

def orderScale (V : Type*) [Fintype V] : ℝ := (Fintype.card V : ℝ) ^ (1/3 : ℝ)

end
end Shadow713
