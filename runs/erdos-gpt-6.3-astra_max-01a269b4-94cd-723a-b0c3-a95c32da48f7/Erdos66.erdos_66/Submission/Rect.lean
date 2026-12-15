import Submission.BlockBase

/-! Analytic mass on a pair of intervals, with periodically filtered points. -/
namespace Erdos66
open Finset Real
noncomputable section

/-- Enlarging (or shrinking) each end by `r * exp a`. -/
def halo (a : ℕ) (r : ℝ) : Finset ℤ :=
  Ico ⌈exp a - r * exp a⌉ ⌈exp ((a:ℝ)+1) + r * exp a⌉

lemma mem_halo {a : ℕ} {r : ℝ} {x : ℤ} : x ∈ halo a r ↔
    exp a - r * exp a ≤ (x:ℝ) ∧ (x:ℝ) < exp ((a:ℝ)+1) + r * exp a := by
  simp [halo, Int.ceil_le, Int.lt_ceil]

@[simp] lemma halo_zero (a : ℕ) : halo a 0 = block a := by simp [halo, block]

def rate (a : ℕ) (d : ℝ) (z : ℤ) : ℝ := √(a:ℝ) * refZ z / d

/-- `z` rounds an integer to a point depending on its high key. -/
structure Zone (a : ℕ) (δ : ℝ) (z : ℤ → ℤ) (S : Finset ℤ) : Prop where
  close : ∀ x : ℤ, |(z x:ℝ) - (x:ℝ)| ≤ δ * exp a
  inner : halo a (-2 * δ) ⊆ S
  outer : S ⊆ halo a (2 * δ)

open scoped Classical in
/-- Cardinality in a translated period of length P. -/
def pcount (P : ℕ) (E : ℤ → Prop) (x : ℤ) : ℕ :=
  #((range P).filter fun i ↦ E (x + i))

open scoped Classical in
def rect (a b : ℕ) (n : ℤ) (S T : Finset ℤ) (E : ℤ → Prop)
    (z w : ℤ → ℤ) (d f : ℝ) : ℝ := (ords a b : ℝ) *
  ∑ x ∈ (cells n S T).filter E, rate a d (z x) * rate b f (w (n-x))

def RectUpper : Prop := ∀ {a b P : ℕ} {n : ℤ} {S T : Finset ℤ} {E : ℤ → Prop}
    {z w : ℤ → ℤ} {d f δ A : ℝ}, a ≤ b → 0 < P → 0 ≤ δ → δ ≤ 1/1000 →
    0 < d → 0 < f → 0 ≤ A → Zone a δ z S → Zone b δ w T →
    (∀ x : ℤ, (pcount P E x : ℝ) ≤ A * P * d * f) →
    rect a b n S T E z w d f ≤ 1000 * A * b * (exp a + P) * exp (-((a:ℝ)+b)/2)

end
end Erdos66
