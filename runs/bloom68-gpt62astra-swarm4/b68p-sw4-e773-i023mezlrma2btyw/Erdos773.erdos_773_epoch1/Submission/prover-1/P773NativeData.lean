import Submission.MidpointCombGram773
namespace P773Native
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
open MidpointCombGram773
def slot (N : ℕ) (f : ℤ → ℂ) : Prop := (∀ x, ‖f x‖ ≤ 1) ∧ (∀ x, x ∉ MidpointCombGram773.box N → f x = 0)
def av (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) : ℝ := ‖amb N f h t‖ / N
def mass (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (θ : ℝ) : ℝ := ∑ j ∈ range d, av N f h ((θ+j)/d) ^ 2
def low (N d : ℕ) (f : ℤ → ℂ) (h : ℤ) (θ b : ℝ) : ℝ := ∑ j ∈ range d, if av N f h ((θ+j)/d) ≤ b then av N f h ((θ+j)/d)^2 else 0
structure Dirs where
  q : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq
def Dirs.Proper (c : Dirs) : Prop := 0 < c.q ∧ 0 < c.u ∧ 0 < c.v ∧ c.q.Coprime c.u ∧ c.q.Coprime c.v ∧ c.u.Coprime c.v ∧ c.u^2+c.v^2=c.q^2
def Dirs.prod (c : Dirs) : ℕ := c.q*c.u*c.v
def times (N q : ℕ) : Finset ℤ := MidpointCombGram773.box (2*N/q) \ {0}
def sampleL (N : ℕ) := 16*N+1
def ordinate (L j : ℕ) : ℝ := j/(L:ℝ)
def trilinear (N : ℕ) (c : Dirs) (f g w : ℤ → ℂ) (t : ℤ) : ℝ := let L := sampleL N * c.prod; ((c.q : ℝ)^2/L) * ∑ j ∈ range L, av N f (c.q*t) ((c.q:ℝ)*ordinate L j) * av N g (c.u*t) ((c.u:ℝ)*ordinate L j) * av N w (c.v*t) ((c.v:ℝ)*ordinate L j)
def solutions (N : ℕ) (c : Dirs) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (((MidpointCombGram773.box N ×ˢ MidpointCombGram773.box N) ×ˢ (MidpointCombGram773.box N ×ˢ MidpointCombGram773.box N))).filter fun p => (c.q:ℤ)*p.2.1=c.u*p.1.1+c.v*p.1.2 ∧ (c.q:ℤ)*p.2.2= -(c.v:ℤ)*p.1.1+c.u*p.1.2
def chart (N : ℕ) (c : Dirs) (f a g w : ℤ → ℂ) : ℂ := ((c.q:ℂ)/N^2) * ∑ p ∈ solutions N c, f p.1.1 * a p.1.2 * conj (g p.2.1 * w p.2.2)
end
end P773Native
