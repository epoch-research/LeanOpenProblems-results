import FormalConjecturesUtil

namespace SumDistinctCycle
open Finset

noncomputable def rate (M : ℕ) : ℝ := 1 - (M : ℝ) / (2 : ℝ)^M

def digit (M i : ℕ) : ℤ := (2 : ℤ)^i - 1 - (M : ℤ) * (if M ≤ i then 2^(i-M) else 0)

def bin (l : ℕ) (z : ℕ → ℤ) : ℤ := ∑ i ∈ range l, z i * (2 : ℤ)^i

def trans (M l : ℕ) (z : ℕ → ℤ) : ℤ := ∑ i ∈ range l, z i * digit M i

def scale (R : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ range j, R i

@[simp] theorem scale_zero (R : ℕ → ℕ) : scale R 0 = 1 := by simp [scale]
@[simp] theorem scale_succ (R : ℕ → ℕ) (j : ℕ) : scale R (j+1) = scale R j * R j := prod_range_succ _ _

/- `m` is the last (zero-based) index, and `L j` is the length of block j. -/
structure Params (M : ℕ) where
  m : ℕ
  hm : 1 ≤ m
  L : ℕ → ℕ
  R : ℕ → ℕ
  E : ℕ
  hE : ∀ j ≤ m, (M+1) * L j ≤ E
  hend : 2^(L m) ≤ (2^(L 0) : ℕ)^2
  hfirst : 3 * 2^(L 0) + M ≤ R 0
  hother : ∀ j, 0 < j → j < m → 2^(L j) + 2^(L (j-1)) + (M+2)*2^(L 0) + 1 ≤ R j
  herr : M*(m+1)*E < 2^(L 0)
  hrate : (M : ℝ) * rate M ^ m ≤ 1
  hmod : ∀ j < m, (M : ℤ) ∣ (R j : ℤ) - 1
  hspan : (∑ j ∈ range (m+1), scale R j * 2^(L j)) +
      (∑ j ∈ range m, scale R (j+1) * 2^(L j)) + M*2^(L m) ≤
      32 * 2^(∑ j ∈ range (m+1), L j)

end SumDistinctCycle
