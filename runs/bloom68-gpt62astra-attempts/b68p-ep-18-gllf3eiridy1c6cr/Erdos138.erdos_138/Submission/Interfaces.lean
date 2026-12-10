import Submission.Setup

/-! # Interfaces for the cofinal-length coloring construction -/

namespace VDW

open Filter Finset
open scoped Classical

def TableGoal : Prop := ∀ (k mass u p budget nlo nhi : ℕ), 0 < u → 2 ≤ p →
  ProbSmall k mass u p budget nlo nhi → CanTable k mass u p budget nlo nhi

def CostsGoal : Prop := TableGoal → ∀ C : ℕ, 2 ≤ C → ∃ s t : ℕ, ∀ᶠ n in atTop, CanSplit C n s t

def WordGoal : Prop := ∀ C : ℕ, 2 ≤ C → ∀ᶠ n in atTop,
  Fintype.card (ZTy n) ≤ Wd n ∧ (wordSet (fun v j ↦ key C n (point C n v j))).card ≤ Wd n

def GeometryGoal : Prop := ∀ C : ℕ, 2 ≤ C → ∀ᶠ n in atTop,
  ∃ rad : Fin (N C n) → Fin (B n + 1),
    Shape (B n) (fun v j ↦ key C n (point C n v j)) (fun v j ↦ (rad (point C n v j)).val)

def reduceRadius {Z : Type} {b : ℕ} (p : Z → ℕ) (v : Z × Fin (b+1)) : Z × Fin (b+1) :=
  (v.1, ⟨v.2.val % (p v.1), lt_of_le_of_lt (Nat.mod_le _ _) v.2.isLt⟩)

def PaletteGoal : Prop := ∀ᶠ n : ℕ in atTop,
  ∀ (V X Z : Type) [Fintype V] [Fintype Z]
    (pt : V → Fin (K n) → X) (z : X → Z) (rad : X → Fin (B n + 1)) (p : Z → ℕ),
    Fintype.card Z ≤ Wd n → (wordSet (fun v j ↦ z (pt v j))).card ≤ Wd n →
    Function.Injective p → (∀ a, (p a).Prime ∧ 2^(n^32) ≤ p a ∧ p a ≤ 2^(2*n^32)) →
    Shape (B n) (fun v j ↦ z (pt v j)) (fun v j ↦ (rad (pt v j)).val) →
    ∃ good : V → Z → Prop, Pal n pt (fun x ↦ (z x, rad x)) (reduceRadius p) Prod.fst good

def SplitGoal : Prop := ∀ (C n s t : ℕ), CanSplit C n s t →
  ∀ (V X Z E F : Type) [Fintype V] [Fintype Z] [Fintype E] [Fintype F]
    (pt : V → Fin (K n) → X) (f : X → F) (fe : F → E) (ez : E → Z) (good : V → Z → Prop),
    Fintype.card V ≤ (N C n)^2 → Pal n pt f fe ez good →
    ∃ col : X → Bool, ∀ v : V, ∃ i j : Fin (K n), col (pt v i) ≠ col (pt v j)

end VDW
