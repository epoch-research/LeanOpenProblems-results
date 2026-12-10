import Submission.Base

/-! Interface between the local routing of graph edges and the extraction of paths. -/
namespace EG184.PathProof
open Finset

abbrev Dart := ℕ × ℕ

def unordered (a : Dart) : Edge := s(a.1, a.2)

def side (v w : ℕ) : Bool := decide (w < v)

def gap (v w : ℕ) : ℕ := if w < v then v - w else w - v

/-- A turn from `a` through `v` to `c` goes strictly back inside the previous interval. -/
def Inside (a v c : ℕ) : Prop := a < c ∧ c < v ∨ v < c ∧ c < a

lemma inside_of_gap {a v c : ℕ} (hc : v ≠ c) (hs : side v a = side v c)
    (hg : gap v c < gap v a) : Inside a v c := by
  by_cases ha : a < v <;> by_cases h : c < v <;>
    simp [side, gap, Inside, ha, h] at hs hg ⊢ <;> omega

lemma Inside.decrease {a v c : ℕ} (h : Inside a v c) : gap v c < gap a v := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> unfold gap <;> split <;> split <;> omega

/-- A partial injective successor relation on oriented edges. The possible terminal
neighbors of `v` (in either direction) are recorded together in `pins v`. -/
structure Routing (E : Edges) where
  D : Finset Dart
  cover : D.image unordered = E
  inj : (D : Set Dart).InjOn unordered
  step : Dart → Dart → Prop
  step_mem : ∀ {a b}, step a b → a ∈ D ∧ b ∈ D
  next_unique : ∀ {a b c}, step a b → step a c → b = c
  prev_unique : ∀ {a b c}, step b a → step c a → b = c
  follow : ∀ {a b}, step a b → b.1 = a.2
  inside : ∀ {a b}, step a b → Inside a.1 a.2 b.2
  pins : ℕ → Finset ℕ
  pin_count : ∀ v, (pins v).card ≤ 6
  start_pin : ∀ a ∈ D, (¬ ∃ b, step b a) → a.2 ∈ pins a.1
  stop_pin : ∀ a ∈ D, (¬ ∃ b, step a b) → a.1 ∈ pins a.2

end EG184.PathProof
