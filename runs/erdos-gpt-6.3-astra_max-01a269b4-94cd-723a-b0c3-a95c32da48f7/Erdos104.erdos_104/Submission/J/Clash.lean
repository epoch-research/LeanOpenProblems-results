import Submission.J.Base

noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
variable {ι : Type} [Fintype ι] {s r c : ℝ} {f : FieldV ι} {u v : Vec ι}

private lemma separated (h : Segment s c r u v f) :
    ∃ F G A B C : ℝ → ℝ, ∀ x : ℝ, ‖(x, (0 : ℝ))‖ < r → ∀ y : ℝ, ‖(s*y, y)‖ < r →
      F x + y * G x + A y + x * B y + x^2 * C y = c * x^3 * y^2 / 12 := by
  let q := fun y : ℝ => (s*y, y)
  let w := s • u + v
  let W := fun y => f (q y) - D₁ f (q y) (q y)
  let L := fun y => D₁ f (q y) (1, 0)
  refine ⟨fun x => x * (f (x, 0) ⬝ᵥ u), fun x => -(f (x, 0) ⬝ᵥ w),
    fun y => y * (W y ⬝ᵥ w), fun y => y * (L y ⬝ᵥ w) - W y ⬝ᵥ u,
    fun y => -(L y ⬝ᵥ u), ?_⟩
  intro x hx y hy
  have H := h (x, 0) hx (q y) hy
  have hd : D₁ f (q y) (x, 0) = x • L y := by
    rw [show (x, (0 : ℝ)) = x • ((1, 0) : Pt) by simp, map_smul]
  rw [Taylor, map_sub, hd] at H
  simp only [W, w, pencil, raw, q, Prod.fst_sub, Prod.snd_sub, sub_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at H ⊢
  linear_combination H

theorem clash (h : Segment s c r u v f) (hr : 0 < r) : c = 0 := by
  obtain ⟨F, G, A, B, C, H⟩ := separated h
  let d := r / (|s| + 4)
  have hd : 0 < d := by unfold d; positivity
  have he : d * (|s| + 4) = r := div_mul_cancel₀ _ (by positivity)
  have h3 : 3*d < r := by linarith [mul_nonneg hd.le (abs_nonneg s)]
  have hx (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 3*d) : ‖(x, (0 : ℝ))‖ < r := by
    simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg h0, max_eq_left h0] using h1.trans_lt h3
  have hy (y : ℝ) (ey : |y| = d) : ‖(s*y, y)‖ < r := by
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, ey, max_lt_iff]
    constructor <;> linarith
  let Δ := fun (P : ℝ → ℝ) => P (3*d) - 3*P (2*d) + 3*P d - P 0
  have diff (y : ℝ) (hy : ‖(s*y, y)‖ < r) : Δ F + y * Δ G = c * d^3 * y^2 / 2 := by
    unfold Δ
    linear_combination H (3*d) (hx _ (by positivity) le_rfl) y hy -
      3 * H (2*d) (hx _ (by positivity) (by linarith)) y hy +
      3 * H d (hx _ hd.le (by linarith)) y hy - H 0 (hx _ le_rfl (by positivity)) y hy
  have hz := diff 0 (by simpa [Prod.norm_def] using hr)
  have hp := diff d (hy _ (abs_of_pos hd))
  have hm := diff (-d) (hy _ (by rw [abs_neg, abs_of_pos hd]))
  have hc : c * d^5 = 0 := by linear_combination 2 * hz - hp - hm
  exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ hd.ne')

end Erdos104.J
