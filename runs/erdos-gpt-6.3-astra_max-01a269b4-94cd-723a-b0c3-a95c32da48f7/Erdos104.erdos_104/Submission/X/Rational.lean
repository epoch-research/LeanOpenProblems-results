import Submission.X.Hyperbola
noncomputable section
namespace Erdos104.Flex.Pole

private lemma para_exact (t : ℝ) :
    0 < denom t ∧ 2 * para t = t * denom t ∧ 1 + para t ^ 2 = cosh t * denom t := by
  have hp := add_pos one_pos (coshPos t)
  have hd : denom t = 2 / (1 + cosh t) := by
    unfold denom para
    field_simp
    linear_combination coshSq t
  refine ⟨hd.symm ▸ div_pos (by norm_num) hp, ?_, ?_⟩
  · rw [hd, para]; ring
  · have hm := (eq_div_iff hp.ne').mp hd
    unfold denom at hm ⊢
    linear_combination -hm

private lemma tau_coord (A B y : ℝ) (hf : factor A (para (A + B*y)) ≠ 0) :
    tau A B (coord A B y) = para (A + B*y) := by
  have h : 2 * (para (A + B*y) - para A) * factor A (para (A + B*y)) =
      B*y * denom (A + B*y) := by
    have ht := (para_exact (A + B*y)).2.1
    have ha := (para_exact A).2.1
    unfold factor denom at *
    linear_combination ht - ha
  calc
    tau A B (coord A B y) = para A + (B*y * denom (A + B*y)) / factor A (para (A + B*y)) / 2 := by
      unfold tau coord; ring
    _ = para (A + B*y) := by rw [← h, mul_div_cancel_right₀ _ hf]; ring

private lemma cubic_scale (E v y D : ℝ) :
    cubic E v (y*D) D = (warp (E*y) - v) * D^3 := by
  unfold cubic warp; ring

private lemma numer_scale (a E v y t : ℝ) :
    numer a E v (para t) (denom t) (y * denom t) =
      denom t ^ 7 * implicitR a (warp (E*y) - v) t := by
  obtain ⟨_, ht, hc⟩ := para_exact t
  dsimp only [numer]
  rw [cubic_scale, ht, hc]
  generalize warp (E*y) - v = b
  unfold implicitR rad2; ring

lemma func_eq (a v E A B y : ℝ) (hf : factor A (para (A + B*y)) ≠ 0) :
    func a v E A B (coord A B y) = denom (A+B*y)^7 * along a v E A B y := by
  have hn : num A (coord A B y) (para (A + B*y)) = y * denom (A + B*y) :=
    div_mul_cancel₀ _ hf
  dsimp only [func]
  rw [tau_coord A B y hf, hn]
  exact numer_scale a E v y (A + B*y)

end Erdos104.Flex.Pole
