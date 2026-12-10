import Submission.RowExtraction

/-! # From small admissible minors and radix sets to the counterexamples -/

namespace Erdos1.Port
open Matrix

/-- Pure composition of the geometric construction and the binary expansion. -/
theorem no_uniform_bound
    (hrects : ∀ u : ℚ, 0 < u → ∃ (d : ℕ) (_ : 0 < d) (M : Matrix (Fin (d+1)) (Fin d) ℚ) (b : ℚ),
      (∀ z : Fin d → ℤ, (∀ i, |(M *ᵥ fun j => (z j : ℚ)) i| < 1) → z = 0) ∧
      0 < b ∧ b < u ∧ (∀ i : Fin (d+1), |(M.submatrix i.succAbove id).det| = b) ∧
      (∀ j, ∑ i, M i j = 0))
    (P : Finset ℕ → ℕ → Prop)
    (hbins : ∀ {d h N : ℕ} (w : Fin d → ℕ), 0 < h → (∀ i, 0 < w i ∧ w i ≤ N) →
      (∀ x : Fin d → ℤ, (∀ i, |x i| < (2:ℤ)^h) → ∑ i, x i * (w i : ℤ) = 0 → x = 0) →
      ∃ A : Finset ℕ, A.card = d*h ∧ P A (2^(h-1)*N)) :
    ¬∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ), P A N → N ≠ 0 → C * 2^A.card < N := by
  classical
  rintro ⟨C,hC,hall⟩
  obtain ⟨u,hu,huC⟩ := exists_rat_btwn hC
  obtain ⟨d,_,M,b,hR,hb,hbu,hmin,hs⟩ := hrects u (by exact_mod_cast hu)
  have hd : (M.submatrix (Fin.last d).succAbove id).det ≠ 0 := by
    intro h
    rw [← hmin (Fin.last d), h, abs_zero] at hb
    exact hb.false
  have hbnd (i : Fin (d+1)) : |(M.submatrix i.succAbove id).det| < u := (hmin i).trans_lt hbu
  obtain ⟨h,w,hh,hw,hr⟩ := separated_weights M u hs hR hd hbnd
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨A,he,hA⟩ := hbins w hh (fun j => ⟨(hw j).1,hi j (Finset.mem_univ _)⟩) hr
  have hN : 0 < 2^(h-1) * w i := Nat.mul_pos (pow_pos (by decide) _) (hw i).1
  have hclaim := hall _ A hA (Nat.ne_of_gt hN)
  have hwi : (w i : ℝ) < (u:ℝ)* (2:ℝ)^(h*d) := by exact_mod_cast (hw i).2
  rw [he] at hclaim
  push_cast at hclaim
  have hpow : (2:ℝ)^(h-1) ≤ 2^h := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcontr : (2:ℝ)^(h-1) * (w i : ℝ) < C * 2^((d+1)*h) := by
    calc
      _ ≤ 2^h * (w i : ℝ) := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ < 2^h * ((u:ℝ) * 2^(h*d)) := mul_lt_mul_of_pos_left hwi (by positivity)
      _ = (u:ℝ) * 2^((d+1)*h) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d h, pow_add]; ring
      _ ≤ C * 2^((d+1)*h) := mul_le_mul_of_nonneg_right huC.le (by positivity)
  exact hclaim.not_ge hcontr.le

end Erdos1.Port
