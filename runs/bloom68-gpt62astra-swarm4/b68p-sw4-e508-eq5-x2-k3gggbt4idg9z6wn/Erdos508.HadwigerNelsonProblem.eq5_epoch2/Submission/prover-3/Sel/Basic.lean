import FormalConjecturesUtil

/-! Phase sums for opposite measurable signs on the unit circle and their pure-arc models. -/
namespace HNSel
open Set MeasureTheory

noncomputable def sixth : ℝ := Real.pi / 3
noncomputable def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

def atomMask (A B : Set ℝ) : Set ℂ := {z | ∃ a ∈ A, ∃ b ∈ B, phase a + phase b = z}
def flip (A : Set ℝ) : Prop := ∀ᵐ t : ℝ, t + sixth ∈ A ↔ t ∉ A
def esupp (A : Set ℝ) : Set ℝ := {x | ∀ r > 0, 0 < volume (Metric.ball x r ∩ A)}
def ProperThree (S : Set ℂ) (c : ℂ → Fin 3) : Prop :=
  ∀ ⦃x : ℂ⦄, x ∈ S → ∀ ⦃y : ℂ⦄, y ∈ S → ‖x-y‖ = 1 → c x ≠ c y

structure Pure where
  pos : Set ℝ
  neg : Set ℝ
  pos_open : IsOpen pos
  neg_open : IsOpen neg
  disjoint_sets : Disjoint pos neg
  flip_pos : ∀ x, x+sixth ∈ pos ↔ x ∈ neg
  flip_neg : ∀ x, x+sixth ∈ neg ↔ x ∈ pos
  pos_eq : pos = (closure neg)ᶜ
  neg_eq : neg = (closure pos)ᶜ

def Pure.border (s : Pure) : Set ℝ := (s.pos ∪ s.neg)ᶜ
def Pure.mask (s : Pure) : Set ℂ := atomMask s.pos s.neg

end HNSel
