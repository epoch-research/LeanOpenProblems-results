import Submission.Qdefs

/-!
# Angular data in the four-interface case

The two possible choices of a diagonal live on two disjoint open intervals
on the circle of circumference 3 (unoriented directions). `E` records the
presence of the fifth color. `Bad` is the exceptional failure of one of the
four interfaces to give a strict crossing sign.
-/
open Set Filter Topology
noncomputable section
namespace HN.Four

def Band (F : ℝ → Prop) : Prop :=
  ∃ a p : ℝ, 0 ≤ p ∧ p ≤ 3 ∧
    ∀ t, F t ↔ ∃ n : ℤ, t ∈ Ioo (a + n * 3) (a + p + n * 3)

/-- Signs must be opposite on opposite edges, and their relative signs on
consecutive edges specify which diagonal (`b`) the angle belongs to. -/
def Cand (a c d f : ℝ) (b : Bool) (t : ℝ) : Prop :=
  wave a t ≠ 0 ∧ wave c t ≠ 0 ∧ wave d t ≠ 0 ∧ wave f t ≠ 0 ∧
  facing a t ≠ facing d t ∧ facing c t ≠ facing f t ∧
  decide (facing a t = facing c t) = b

def Jump (E F : ℝ → Prop) (t : ℝ) : Prop :=
  ((∀ᶠ u in 𝓝[<] t, E u) ∧ (∀ᶠ u in 𝓝[>] t, F u ∧ ¬ E u)) ∨
  ((∀ᶠ u in 𝓝[>] t, E u) ∧ (∀ᶠ u in 𝓝[<] t, F u ∧ ¬ E u))

structure System where
  E : ℝ → Prop
  X : Bool → ℝ → Prop
  Bad : ℝ → Prop
  period : Function.Periodic E 6
  axis : ∀ b, Function.Periodic (X b) 3
  band : ∀ b, Band (X b)
  disjoint : ∀ t, X false t → X true t → False
  defaultE : ∀ t, (∀ᶠ u in 𝓝 t, ¬ X false u ∧ ¬ X true u) → E t
  edge : ∀ t s, (s = t+1 ∨ t = s+1) → (∀ᶠ u in 𝓝 t, E u) → ¬ E s
  lock : ∀ b t s, (s = t+1 ∨ t = s+1) → X b t → X b s →
    (E t ↔ ¬ E s) ∧ (∀ᶠ u in 𝓝 t, E u ↔ E t)
  conflict : ∀ b t, (∃ᶠ u in 𝓝 t, X b u ∧ ¬ E u) →
    (∃ᶠ u in 𝓝 (t+3), X (!b) u ∧ ¬ E u) → False
  swap : ∀ b t s, (s = t+1 ∨ t = s+1) → Jump E (X b) t →
    ¬ X b s ∧ (Jump E (X b) s → Bad s)
  few : ∀ t, ∃ D : Set ℝ, D.Finite ∧ D.ncard ≤ 4 ∧ ∀ u ∈ Ico t (t+6), Bad u → u ∈ D

end HN.Four
