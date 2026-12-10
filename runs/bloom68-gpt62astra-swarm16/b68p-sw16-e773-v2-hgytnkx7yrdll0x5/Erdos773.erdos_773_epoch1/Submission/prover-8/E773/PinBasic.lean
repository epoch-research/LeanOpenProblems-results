import FormalConjecturesUtil

/-! Integer phase conventions and finite hypotheses for rich-column slope pinning. -/
noncomputable section
namespace E773.Pin
open Finset

/-- Phase `x` lies within the stated real error `r` of an integer. -/
def Near (x r : ℝ) : Prop := ∃ k : ℤ, |x - k| ≤ r

theorem Near.mono {x a b : ℝ} (h : Near x a) (hab : a ≤ b) : Near x b := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.trans hab⟩

theorem Near.sub {x y a b : ℝ} (h : Near x a) (h' : Near y b) : Near (x-y) (a+b) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k-l, ?_⟩
  push_cast
  rw [show x - y - ((k:ℝ)-(l:ℝ)) = (x-k)-(y-l) by ring]
  exact (abs_sub ..).trans (add_le_add hk hl)

theorem Near.neg {x r : ℝ} (h : Near x r) : Near (-x) r := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k, ?_⟩
  rwa [Int.cast_neg, neg_sub_neg, abs_sub_comm]

def RowNear (θ : ℤ → ℝ) (q : ℕ) (a er : ℝ) (S : Finset ℤ) : Prop :=
  ∀ x ∈ S, Near ((q:ℝ) * θ x - x * a) er

/-- Loss `B` for extracting a shared column gap, with all integer box sizes explicit. -/
def GapSupply (E : Finset ℤ) (θ : ℤ → ℝ) (N B : ℕ) (u : ℝ) : Prop :=
  ∀ (S : Finset ℤ), S ⊆ E → S.Nonempty → ∀ L : ℕ, B ≤ L → L ≤ N →
    ∃ (p : ℕ) (α : ℝ) (S' : Finset ℤ), 0 < p ∧ p ≤ L ∧ L ≤ B*p ∧
      S' ⊆ S ∧ S.card ≤ B*S'.card ∧ RowNear θ p α (2*u) S'

/-- Rational approximation from many near-returns. The bound `D` here is already enlarged
from the inverse density and can be budgeted polynomially. The coefficient `a` includes
any integer part of the original slope. -/
def ReturnAt (S : Finset ℤ) (X D : ℕ) : Prop := ∀ (b z : ℝ),
  0 ≤ z → z * D ≤ 1 / (16:ℝ) → (∀ x ∈ S, Near ((x:ℝ)*b) z) →
  ∃ k : ℕ, ∃ a : ℤ, 0 < k ∧ k ≤ D ∧ |b - (a:ℝ) / k| * X ≤ D * z

end E773.Pin
