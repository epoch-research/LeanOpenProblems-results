import Mathlib

/-! Integer word lattices with a port reading the signed height of a short word. -/
namespace DSS

abbrev Word (I : Type*) := I → ℤ

def Short {I : Type*} (v : Word I) : Prop := ∀ i, |v i| ≤ 1

def height {I : Type*} [Fintype I] (v : Word I) : ℤ := ∑ i, v i

structure Block (I : Type) [Fintype I] (h : ℕ) where
  ker : AddSubgroup (Word I)
  index_ne : ker.index ≠ 0
  port : ker →+ ℤ
  onto : Function.Surjective port
  read_short : ∀ v : ker, Short (v : Word I) →
    |port v| ≤ 1 ∧ height (v : Word I) = (h : ℤ) * port v ∧ (port v = 0 → (v : Word I) = 0)

noncomputable def Block.excess {I : Type} [Fintype I] {h : ℕ} (B : Block I h) : ℝ :=
  2 * (B.ker.index : ℝ) / 2 ^ Fintype.card I

def Near (h : ℕ) : Prop := ∀ e : ℝ, 1 < e →
  ∃ (I : Type) (_ : Fintype I) (B : Block I h), B.excess ≤ e

def Balanced {I : Type} [Fintype I] (K : AddSubgroup (Word I)) : Prop :=
  ∀ v : Word I, v ∈ K → Short v → height v = 0 → v = 0

/-! An indexed natural row with cap-to-cube ratio at most `c`. -/
def Witness (c : ℝ) : Prop := ∃ (I : Type) (_ : Fintype I) (w : I → ℕ) (N : ℕ),
  0 < N ∧ (∀ i, w i ≤ N) ∧ Function.Injective (fun s : Finset I => s.sum w) ∧
  (N : ℝ) ≤ c * 2 ^ Fintype.card I

end DSS
