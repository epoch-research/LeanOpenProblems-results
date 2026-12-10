import Submission.MaxScale8
import Submission.Scratch.DiffuseWalk

/-! # Uniform bound on the maximum labeled walk count -/

namespace Erdos713.Diffuse

open Finset Filter SimpleGraph

/-- Uniformly at order `n`, the total labeled walk count, maximized over the
label separately at each endpoint pair, is `o(n³ √n)`. -/
theorem eventually_labeled.{u,v,w} (h P : ℕ) {A B ε : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj], Fintype.card V ≤ n →
      (completeBipartiteGraph (Fin h) (Fin h)).Free J → (J.maxDegree : ℝ) ≤ A * Real.sqrt n →
      ∀ {E : Type v} {W : Type w} [Fintype W] [DecidableEq W]
        (S : Finset E) (ends : E → V × V) (pal : E → Finset W), S.card ≤ n * J.maxDegree →
        (∀ e ∈ S, (pal e).card ≤ P) → (∀ w, ((carrying S pal w).card : ℝ) ≤ B * Real.sqrt n) →
        ((∑ a : V, ∑ b : V, univ.sup (labeledCount J S ends pal a b) : ℕ) : ℝ) ≤
          ε * (n : ℝ) ^ 3 * Real.sqrt n := by
  filter_upwards [eventually_max_scale.{u} h P hA hB he] with n hn V _ _ J _ hV hf hd
  obtain ⟨R, hr, hscale⟩ := hn J hf hd
  intro E W _ _ S ends pal hS hp hl
  let L := ⌊B * Real.sqrt n⌋₊
  have hload (w : W) : (carrying S pal w).card ≤ L := Nat.le_floor (hl w)
  apply hscale (L := L) hS hd (Nat.floor_le (mul_nonneg hB (Real.sqrt_nonneg _)))
  simpa only [Nat.mul_assoc] using
    labeledMax_sum_sq_le J S ends pal hV le_rfl hp hload le_rfl hr

end Erdos713.Diffuse
