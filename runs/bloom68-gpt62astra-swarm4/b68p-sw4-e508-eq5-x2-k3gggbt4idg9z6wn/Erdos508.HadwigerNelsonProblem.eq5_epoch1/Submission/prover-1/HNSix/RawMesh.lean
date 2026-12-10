import Mathlib

/-! Finite square boundary-index interface. All chains and test values use 𝔽₂. -/
namespace HNSix.Degree
open Set

abbrev H := Fin 5
abbrev Bit := ZMod 2

def Core (t : ℝ) : Set ℂ := Complex.reProdIm (Icc t (2000-t)) (Icc t (2000-t))

open scoped Classical in
/-- Oriented upward crossing of the open rightward horizontal ray from q. -/
noncomputable def ray (q a b : ℂ) : Bit :=
  if a.im ≤ q.im ∧ q.im < b.im ∧ q.re < (AffineMap.lineMap a b ((q.im-a.im)/(b.im-a.im))).re then 1 else 0

structure RawMesh (I : Type*) [Fintype I] (K : I → Set ℂ) (hue : I → H) (p : I → ℂ)
    (W : ℂ → H → H → Prop) where
  marks : Finset ℂ
  inSquare : ∀ x ∈ marks, x ∈ Core 0
  raw : ℂ → I → I → Bit
  symm : ∀ x i j, raw x i j = raw x j i
  diag : ∀ x i, raw x i i = 0
  euler : ∀ x i, ∑ j, raw x i j = 0
  incident : ∀ x ∈ marks, ∀ i j, raw x i j ≠ 0 → x ∈ K i ∧ x ∈ K j
  noWeak : ∀ x ∈ marks, x ∈ Core 1 → ∀ i j, raw x i j ≠ 0 → ¬ W x (hue i) (hue j)
  cancel : ∀ x ∈ marks, x ∈ Core 4 → ∀ i j, raw x i j ≠ 0 → ∃ y ∈ marks, y ≠ x ∧ raw y i j ≠ 0
  degreeOne : ∀ q ∈ Core 8,
    ∑ x ∈ marks, ∑ i, ∑ j, raw x i j * ray q (p i) (p j) = 1

end HNSix.Degree
