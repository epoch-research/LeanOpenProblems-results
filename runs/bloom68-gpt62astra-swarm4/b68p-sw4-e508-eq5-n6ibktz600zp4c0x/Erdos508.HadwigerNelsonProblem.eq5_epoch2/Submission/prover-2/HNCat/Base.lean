import Mathlib

namespace HNCat

abbrev Digit := Fin 5

structure OpenModel where
  part : Digit → Set ℂ
  isOpen_part : ∀ i, IsOpen (part i)
  dense_parts : Dense (⋃ i, part i)
  col : ℂ → Digit
  pin : ∀ {x i}, x ∈ part i → col x = i
  proper : ∀ {x y}, dist x y = 1 → col x ≠ col y
  in_support : ∀ x, x ∈ closure (part (col x))

def supp (M : OpenModel) (i : Digit) : Set ℂ := closure (M.part i)

def allowed (M : OpenModel) (z : ℂ) : Set Digit := {i | z ∈ supp M i}

def Link (M : OpenModel) (z : ℂ) (i j : Digit) : Prop := i ≠ j ∧ z ∈ closure {x | allowed M x = {i,j}}

def triple (M : OpenModel) : Set ℂ := {z | ∃ i j k : Digit, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ∈ allowed M z ∧ j ∈ allowed M z ∧ k ∈ allowed M z}

end HNCat
