import Mathlib

/-! Finite-height capture. -/

namespace Erdos104.HeightPurify15

def Cost {S : Type*} [Field S] (F : Subfield S) (n B : ℕ) : Prop :=
  ∀ {v h : ℕ} (w : Fin h → Fin 3 → Fin v) (x : Fin v → S × S) (q : Fin h → S × S),
    v ≤ n → Function.Injective x → Function.Injective q → (∀ e, Function.Injective (w e)) →
    (∀ e j, ((x (w e j)).1 - (q e).1)^2 + ((x (w e j)).2 - (q e).2)^2 = 1) → (∀ e, ((∃ j, (x (w e j)).1 ∈ F ∧ (x (w e j)).2 ∈ F) ∧
      ∃ j, ¬((x (w e j)).1 ∈ F ∧ (x (w e j)).2 ∈ F))) → h ≤ B

def Sparse {S : Type*} [Field S] (F : Subfield S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → Cost F n ⌊ε*(n:ℝ)^2⌋₊

end Erdos104.HeightPurify15
