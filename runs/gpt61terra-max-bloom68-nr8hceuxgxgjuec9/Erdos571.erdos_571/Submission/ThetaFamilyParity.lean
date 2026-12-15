import Submission.ThetaFamilyGluing

/-!
# Parity along a graph path

In a graph whose edges cross a specified cut, the color of a vertex on a
path is determined by its position parity and the color of the root.
-/

open SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- A path in a graph crossing a cut alternates between the two sides. -/
theorem path_cut_parity {V : Type*} (G : SimpleGraph V) (A : Set V) (s : ℕ)
    (f : Fin (s+1) → V)
    (hadj : ∀ u v, (pathGraph (s+1)).Adj u v → G.Adj (f u) (f v))
    (hcross : ∀ ⦃x y⦄, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (u : Fin (s+1)) : f u ∈ A ↔ (u.val % 2 = 0 ↔ f ⟨0, by omega⟩ ∈ A) := by
  have haux : ∀ n : ℕ, ∀ u : Fin (s+1), u.val = n →
      (f u ∈ A ↔ (n % 2 = 0 ↔ f ⟨0, by omega⟩ ∈ A)) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hu0 : u = ⟨0, by omega⟩ := Fin.ext hu
      rw [hu0]
      simp
    | succ n ih =>
      intro u hu
      let v : Fin (s+1) := ⟨n, by have := u.isLt; omega⟩
      have hprev := ih v rfl
      have huv : (pathGraph (s+1)).Adj v u := by
        rw [pathGraph_adj]
        left
        dsimp [v]
        omega
      have hflip := hcross (hadj v u huv)
      have htoggle : ((n+1) % 2 = 0) ↔ ¬(n % 2 = 0) := by omega
      change (f u ∈ A ↔ ((n+1) % 2 = 0 ↔ f ⟨0, by omega⟩ ∈ A))
      tauto
  exact haux u.val u rfl

end E571ThetaFamily
