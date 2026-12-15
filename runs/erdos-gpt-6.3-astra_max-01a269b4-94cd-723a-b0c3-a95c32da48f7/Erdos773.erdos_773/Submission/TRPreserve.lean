import Submission.TRData

/-! # Stability of a negative Rayleigh quotient under packet approximation -/
noncomputable section
namespace E773.TR
open Filter Finset Minimize

/-- Apply Cauchy–Schwarz against each conjugated row, then sum over rows. -/
private theorem kernel_normSq {n : ℕ} {B : ℤ → ℤ → ℂ} {b : ℝ} (hn : 0 < n)
    (hB : ∀ x ∈ bs n, ∀ y ∈ bs n, ‖B x y‖ ≤ b) (v : Fn) :
    normSq (bs n) n (applyKernel (bs n) n B v) ≤ (3 * b)^2 * normSq (bs n) n v := by
  have hv := normSq_nat_nonneg (bs n) n v
  have hrow : ∀ x ∈ bs n, ‖applyKernel (bs n) n B v x‖^2 ≤
      normSq (bs n) n v * (3 * b^2) := by
    intro x hx
    let row : Fn := fun y => star (B x y)
    have hr : Bounded b (cut n row) := by
      intro y
      by_cases hy : y ∈ bs n
      · simpa only [cut_of_mem hy, row, norm_star] using hB x hx y hy
      · rw [cut_of_notMem hy, norm_zero]
        exact (norm_nonneg _).trans (hB x hx 0 (zero_mem_bs _))
    have hsq := hr.normSq_le n
    rw [normSq_cut] at hsq
    simpa only [inn, applyKernel, row, star_star, mul_comm] using
      (norm_inn_sq_le (bs n) n v row).trans (mul_le_mul_of_nonneg_left hsq hv)
  rw [normSq, inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ 3 * (n : ℝ) * (normSq (bs n) n v * (3 * b^2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_bs_le hn) (by positivity)
    _ = _ := by ring

variable [Scale] {A : Mat} {W : Weights} {c : ℝ} {f g : Fam} {μ : ℕ → ℝ}

private theorem kernel_bound (ha : Kernel W c f A) :
    ∃ b : H, Mild b ∧ ∀ {u v : Fam} {s t : H}, 0 ≤ s → 0 ≤ t →
      sqH u ≤ s^2 → sqH v ≤ t^2 → vc (pair (op A u) v) ≤ 3 * b * s * t := by
  obtain ⟨b,hb,hA⟩ := ha
  have hb0 : 0 ≤ val b := vle.mpr <| hA.mono fun _ hi =>
    (norm_nonneg _).trans (hi.1 0 (zero_mem_bs _) 0 (zero_mem_bs _)).1
  refine ⟨val b,hb,?_⟩
  intro u v s t hs ht hu hv
  have hop : sqH (op A u) ≤ (3 * val b)^2 * sqH u := by
    to_ev
    filter_upwards [N_pos, hA] with i hn hi
    exact kernel_normSq hn (fun x hx y hy => (hi.1 x hx y hy).1) (u i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow]
  exact (vc_pair_sq_le _ _).trans <| mul_le_mul
    (hop.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))) hv (sqH_nonneg _) (by positivity)

/-- Telescope the diagonal pairing, using the exact eigenvalue at `g`. -/
private theorem gap_bound (ha : Kernel W c f A) (he : Eigen A g μ) {y : Fam} (hy : Supp y) :
    -val μ ≤ Deficit W c y f + vc (pair (op A (g-y)) y) + vc (pair (op A g) (g-y)) := by
  have hs : op A (g-y) = op A g - op A y := by
    funext i x
    simp only [op, applyKernel, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [ha.diag hy, hs, pair_sub_left, pair_sub_right]
  to_ev
  filter_upwards [he.rayleigh] with i hi
  simp only [Pi.sub_apply, hi]
  have hr (x z : ℂ) : z.re - x.re ≤ ‖x-z‖ := by
    simpa only [Complex.sub_re, norm_sub_rev z x] using Complex.re_le_norm (z-x)
  have h₁ := hr (μ i : ℂ) (pair (op A g) y i)
  rw [Complex.ofReal_re] at h₁
  linarith only [h₁, hr (pair (op A g) y i) (pair (op A y) y i),
    le_max_left (-(pair (op A y) y i).re) 0]

private theorem tolerance {b m : H} (hb : Mild b) (hm : 0 < m) (hnt : ¬ Tiny m) :
    ∃ ε : ℕ → ℝ, 0 < val ε ∧ val ε ≤ 1 ∧ ¬ Tiny (val ε) ∧ 18 * b * val ε ≤ m := by
  let d := max (18 * b / m) 1
  have h1 : 1 ≤ d := le_max_right _ _
  have hd := zero_lt_one.trans_le h1
  obtain ⟨ε,hε⟩ : ∃ ε, val ε = d⁻¹ := Quot.exists_rep _
  refine ⟨ε,?_⟩
  rw [hε]
  refine ⟨inv_pos.mpr hd, inv_le_one_of_one_le₀ h1, not_tiny_of_inv ?_ (inv_ne_zero hd.ne'), ?_⟩
  · rw [inv_inv]
    exact (((mild_num 18).mul hb).div hnt).max mild_one
  · rw [← div_eq_mul_inv, div_le_iff₀ hd, mul_comm m, ← div_le_iff₀ hm]
    exact le_max_left _ _

/-- Choose the accuracy before approximating, so the two errors together cost
at most half the initial gap, independently of the packet complexity. -/
theorem preserve (ha : Kernel W c f A) (he : Eigen A g μ) (hy : Approximable g) :
    ∃ y : Fam, Structured 500 y ∧ ¬ Tiny (Deficit W c y f) := by
  obtain ⟨b,hb,hpair⟩ := kernel_bound ha
  have hm := neg_pos.mpr he.2.2.1
  have hnt : ¬ Tiny (-val μ) := fun h => he.2.2.2.1 (by simpa only [neg_neg] using h.neg)
  obtain ⟨ε,hε,hε1,hntε,hgap⟩ := tolerance hb hm hnt
  obtain ⟨y,hstr,herr⟩ := hy ε hε hε1 hntε
  refine ⟨y,hstr,?_⟩
  have h1 : sqH g ≤ (1 : H)^2 := by rw [he.2.1, one_pow]
  have h2 : sqH y ≤ (2 : H)^2 := by
    have hs := sqH_sub_le g (g-y)
    rw [sub_sub_cancel, he.2.1] at hs
    linarith only [hs, herr.trans (pow_le_pow_left₀ hε.le hε1 2)]
  have hl := hpair hε.le (by norm_num : 0 ≤ (2 : H)) herr h2
  have hr := hpair zero_le_one hε.le h1 herr
  have hD := gap_bound ha he hstr.bdd.1
  intro ht
  exact hnt (((mild_num 2).mul_tiny ht).mono hm.le (by linarith only [hD, hgap, hl, hr]))

end E773.TR
