import Submission.Mean

/-! # A lower bound on the energy of finite sums of bounded vector functions -/

namespace Erdos508.Average
open Finset
open scoped RealInnerProductSpace

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]

theorem Mean.energy_lower (M : Mean ℝ) (V : I → ℝ → H) (w : H) {B : ℝ}
    (h : ∀ i t, ‖V i t‖ ≤ B) :
    2 * (∑ i, M (fun t => ⟪V i t,w⟫)) ≤
      (∑ i, ∑ j, M (fun t => ⟪V i t,V j t⟫)) + ‖w‖ ^ 2 := by
  have b₁ (i : I) : Bnd (fun t => ⟪V i t,w⟫) :=
    ⟨B * ‖w‖,fun t => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h i t) (norm_nonneg _))⟩
  have b₂ (i j : I) : Bnd (fun t => ⟪V i t,V j t⟫) :=
    ⟨B * B,fun t => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (h i t) (h j t) (norm_nonneg _) ((norm_nonneg _).trans (h i t)))⟩
  have b₃ (i : I) : Bnd (fun t => ∑ j, ⟪V i t,V j t⟫) := Bnd.sum univ (fun j _ => b₂ i j)
  have b₄ := Bnd.sum univ (F := fun i t => ⟪V i t,w⟫) (fun i _ => b₁ i)
  have b₅ := Bnd.sum univ (F := fun i t => ∑ j, ⟪V i t,V j t⟫) (fun i _ => b₃ i)
  have a := M.mono (Bnd.scale 2 b₄) (b₅.add (Bnd.const (‖w‖^2))) (by
    intro t
    let x := ∑ i, V i t
    have e := real_inner_self_nonneg (x := x - w)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x w,
      real_inner_self_eq_norm_sq w] at e
    unfold x at e
    simp_rw [sum_inner,inner_sum] at e
    linarith)
  rw [M.scale _ b₄,M.add b₅ (Bnd.const _),M.const,
    M.sum univ (fun i _ => b₁ i),M.sum univ (fun i _ => b₃ i)] at a
  simpa only [M.sum univ (fun j _ => b₂ _ j)] using a

end Erdos508.Average
