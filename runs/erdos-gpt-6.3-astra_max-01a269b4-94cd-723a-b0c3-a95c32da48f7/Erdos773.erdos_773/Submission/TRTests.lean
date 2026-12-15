import Submission.TRData

/-! # Packet tests for eigenvectors of the deficit kernel -/
noncomputable section
namespace E773.TR
open Filter Finset

/-- Bound a kernel row using the ℓ¹ estimate for a normalized vector. -/
private theorem row_bound {n : ℕ} {A : ℤ → ℤ → ℂ} {g : Fn} {b : ℝ} {x : ℤ}
    (hn : 0 < n) (hg : Minimize.normSq (bs n) n g = 1)
    (hA : ∀ y ∈ bs n, ‖A x y‖ ≤ b) :
    ‖Minimize.applyKernel (bs n) n A g x‖ ≤ 4 * b := by
  have hs : ∑ y ∈ bs n, ‖g y‖ ≤ 4 * (n : ℝ) := by
    calc
      _ ≤ ∑ y ∈ bs n, (1 + ‖g y‖ ^ 2) := sum_le_sum fun y _ => by
        nlinarith [sq_nonneg (‖g y‖ - 1)]
      _ = ((bs n).card : ℝ) + n := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
          Minimize.sum_sq_eq _ (Nat.cast_ne_zero.mpr hn.ne'), hg, mul_one]
      _ ≤ _ := by
        have : ((bs n).card : ℝ) ≤ 3 * n := by exact_mod_cast card_bs_le hn
        linarith
  rw [Minimize.applyKernel, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n), inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  calc
    _ ≤ ∑ y ∈ bs n, b * ‖g y‖ := by
      refine norm_sum_le_of_le _ fun y hy => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA y hy) (norm_nonneg _)
    _ = b * ∑ y ∈ bs n, ‖g y‖ := (mul_sum _ _ _).symm
    _ ≤ b * (4 * n) := mul_le_mul_of_nonneg_left hs ((norm_nonneg _).trans (hA 0 (zero_mem_bs _)))
    _ = _ := by ring

variable [Scale] {A : Mat} {W : Weights} {c : ℝ} {f g : Fam} {μ : ℕ → ℝ}

private theorem eigenvalue_abs (he : Eigen A g μ) : ¬ Tiny |val μ| :=
  fun h => he.2.2.2.1 (h.of_mono_abs (abs_abs _).symm.le)

/-- Divide the pointwise row estimate by the non-tiny eigenvalue. -/
private theorem eigen_bdd (ha : Kernel W c f A) (he : Eigen A g μ) : Bdd g := by
  obtain ⟨b,hb,hA⟩ := ha
  refine ⟨he.1, fun i => 4 * b i / |μ i|, ((mild_const 4).mul hb).div (eigenvalue_abs he), ?_⟩
  filter_upwards [N_pos, hA, he.1, veq.mp he.2.1, vlt.mp he.2.2.1, he.2.2.2.2]
    with i hn hA hs hg hm heq
  intro x
  by_cases hx : x ∈ bs (N i)
  · rw [le_div_iff₀ (abs_pos.mpr hm.ne), mul_comm, ← Real.norm_eq_abs,
      ← Complex.norm_real, ← norm_mul, ← heq x hx]
    exact row_bound hn hg (fun y hy => (hA.1 x hx y hy).1)
  · have hb0 : 0 ≤ b i := (norm_nonneg _).trans (hA.1 0 (zero_mem_bs _) 0 (zero_mem_bs _)).1
    rw [hs x hx, norm_zero]
    positivity

/-- A test vector correlating with the eigenvector has either non-tiny mean
or a non-tiny four-linear form, so in either case a packet detects it. -/
theorem eigen_tests (hs : ∀ᶠ i in U, SymWeight (W i)) (hi : Inverse W) (hf : Bdd f)
    (ha : Kernel W c f A) (he : Eigen A g μ) : Tests g := by
  intro v hv hgv
  by_cases hm : Tiny (vc (mean v))
  case neg => exact detect_of_mean _ hm
  refine hi v g f f hv (eigen_bdd ha he) hf hf ?_
  intro hL
  apply not_tiny_mul (eigenvalue_abs he) hgv
  have hc := (((mild_const |c|).mul he.ltwo.mean).mul_tiny hm).mul (hf.ltwo.mean.pow 2)
  refine (hL.add hc).mono (mul_nonneg (abs_nonneg _) (vc_nonneg _)) ?_
  obtain ⟨_,_,hA⟩ := ha
  to_ev
  filter_upwards [hs, hA, he.1, hv.1, he.pair_eq v] with i hs hA hg hv hp
  rw [← Real.norm_eq_abs (μ i), ← Complex.norm_real, ← norm_mul, ← hp, pair, op,
    hA.2 _ _ hg hv]
  refine (norm_sub_le _ _).trans ?_
  simp only [L, form4_swap12 _ _ _ hs (g i) (v i) (f i) (f i), mean, norm_star,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm, le_refl]

end E773.TR
