import Submission.Common

/-! Two estimates for finite exponential sums: telescoping with reciprocal increments,
and van der Corput differencing with an arbitrary set of shifts. -/

noncomputable section
namespace ET.Vdc
open Finset Real ComplexConjugate

private lemma wave_lower {x : ℝ} (hx : |x| ≤ 1) : |x| / 2 ≤ ‖wave x - 1‖ := by
  rw [wave, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, Nat.abs_ofNat]
  have hπ : 1 / 2 ≤ 2 / π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_le_four]
  calc
    |x| / 2 = 2 * (1 / 2 * |x / 2|) := by rw [abs_div, Nat.abs_ofNat]; ring
    _ ≤ 2 * (2 / π * |x / 2|) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.mul_abs_le_abs_sin
      rw [abs_div, Nat.abs_ofNat]
      linarith [pi_gt_three]

private lemma wave_lipschitz (x y : ℝ) : ‖wave x - wave y‖ ≤ |x - y| := by
  have h : wave x - wave y = (wave (x-y) - 1) * wave y := by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
  rw [h, norm_mul, norm_wave, mul_one, wave, mul_comm, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A first difference test. We use an upper bound on *second* differences
rather than monotonicity to bound the variation in the reciprocals. -/
theorem firstDiscrete {N : ℕ} {f : ℕ → ℝ} {L D : ℝ} (hL : 0 < L)
    (h₁ : ∀ i ≤ N, L ≤ |f (i+1) - f i| ∧ |f (i+1) - f i| ≤ 1)
    (h₂ : ∀ i < N, |(f (i+1+1) - f (i+1)) - (f (i+1) - f i)| ≤ D) :
    ‖∑ i ∈ range N, wave (f i)‖ ≤ 2 * (2/L) + N * (2/L * D * (2/L)) := by
  let u (i : ℕ) := wave (f i)
  let v (i : ℕ) := wave (f (i+1) - f i) - 1
  have hv (i : ℕ) (hi : i ≤ N) : L/2 ≤ ‖v i‖ :=
    (div_le_div_of_nonneg_right (h₁ i hi).1 (by norm_num)).trans (wave_lower (h₁ i hi).2)
  have hpos : 0 < L/2 := by positivity
  have hne (i : ℕ) (hi : i ≤ N) : v i ≠ 0 := norm_pos_iff.mp (hpos.trans_le (hv i hi))
  have hinv (i : ℕ) (hi : i ≤ N) : ‖(v i)⁻¹‖ ≤ 2/L := by
    rw [norm_inv, ← inv_div]
    exact (inv_le_inv₀ (hpos.trans_le (hv i hi)) hpos).mpr (hv i hi)
  have hu (i : ℕ) : ‖u i‖ = 1 := norm_wave _
  let w (i : ℕ) := u i * (v i)⁻¹
  have hw (i : ℕ) (hi : i ≤ N) : ‖w i‖ ≤ 2/L := by
    dsimp only [w]
    rw [norm_mul, hu, one_mul]
    exact hinv i hi
  have step (i : ℕ) (hi : i ∈ range N) :
      u i = (w (i+1) - w i) + u (i+1) * ((v i)⁻¹ - (v (i+1))⁻¹) := by
    have e : u (i+1) - u i = u i * v i := by
      dsimp only [u, v]
      rw [mul_sub, mul_one, ← wave_add, add_sub_cancel]
    calc
      u i = (u (i+1) - u i) * (v i)⁻¹ := by
        rw [e, mul_inv_cancel_right₀ (hne i (mem_range.mp hi).le)]
      _ = _ := by dsimp only [w]; ring
  have err (i : ℕ) (hi : i ∈ range N) :
      ‖u (i+1) * ((v i)⁻¹ - (v (i+1))⁻¹)‖ ≤ 2/L * D * (2/L) := by
    have h := mem_range.mp hi
    have hd : ‖v (i+1) - v i‖ ≤ D := by
      dsimp only [v]
      rw [sub_sub_sub_cancel_right]
      exact (wave_lipschitz _ _).trans (h₂ i h)
    rw [norm_mul, hu, one_mul, inv_sub_inv' (hne i h.le) (hne (i+1) h),
      norm_mul, norm_mul]
    have hD := (norm_nonneg _).trans hd
    exact mul_le_mul (mul_le_mul (hinv i h.le) hd (norm_nonneg _) (by positivity))
      (hinv (i+1) h) (norm_nonneg _) (by positivity)
  change ‖∑ i ∈ range N, u i‖ ≤ _
  rw [sum_congr rfl step, sum_add_distrib, sum_range_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hw N le_rfl) (hw 0 N.zero_le))
  · simpa only [sum_const, card_range, nsmul_eq_mul] using norm_sum_le_of_le _ err

private lemma shift_bound {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ = 1) (N s : ℕ) :
    ‖(∑ i ∈ range N, f i) - ∑ i ∈ range N, f (i+s)‖ ≤ 2 * (s : ℝ) := by
  have eq : (∑ i ∈ range N, f i) - ∑ i ∈ range N, f (i+s) =
      (∑ i ∈ range s, f i) - ∑ i ∈ range s, f (i+N) := by
    have h := sum_range_add f s N
    rw [Nat.add_comm s N, sum_range_add] at h
    simp_rw [Nat.add_comm s, Nat.add_comm N] at h
    exact sub_eq_sub_iff_add_eq_add.mpr h
  rw [eq, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
    apply le_trans (norm_sum_le _ _) <;> simp [hf]

private lemma norm_sum_sq (N : ℕ) (g : ℕ → ℂ) :
    ‖∑ i ∈ range N, g i‖ ^ 2 ≤ (N : ℝ) * ∑ i ∈ range N, ‖g i‖ ^ 2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun i => ‖g i‖)

private lemma matrix_sq (N H : ℕ) (a : ℕ → ℕ → ℂ) :
    (∑ i ∈ range N, ‖∑ j ∈ range H, a i j‖ ^ 2) =
    ∑ j ∈ range H, ∑ k ∈ range H, (∑ i ∈ range N, a i j * conj (a i k)).re := by
  have e (i : ℕ) : ‖∑ j ∈ range H, a i j‖ ^ 2 =
      ∑ j ∈ range H, ∑ k ∈ range H, (a i j * conj (a i k)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum]
    simp_rw [sum_mul, mul_sum, Complex.re_sum]
  simp_rw [e, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma matrix_bound {N H : ℕ} {a : ℕ → ℕ → ℂ} {X : ℝ}
    (hX : 0 ≤ X) (ha : ∀ i j, ‖a i j‖ = 1)
    (hcorr : ∀ j ∈ range H, ∀ k ∈ range H, k < j →
      ‖∑ i ∈ range N, a i j * conj (a i k)‖ ≤ X) :
    ‖∑ i ∈ range N, ∑ j ∈ range H, a i j‖ ^ 2 ≤
      (N : ℝ) * (H * (N + H * X)) := by
  refine (norm_sum_sq N _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
  rw [matrix_sq]
  have bound (j : ℕ) (hj : j ∈ range H) (k : ℕ) (hk : k ∈ range H) :
      (∑ i ∈ range N, a i j * conj (a i k)).re ≤ (if j = k then (N : ℝ) else 0) + X := by
    apply (Complex.re_le_norm _).trans
    split_ifs with he
    · subst k
      apply le_add_of_le_of_nonneg _ hX
      apply (norm_sum_le _ _).trans
      simp [ha]
    rw [zero_add]
    rcases lt_or_gt_of_ne he with h|h
    · rw [← Complex.norm_conj, map_sum]
      simp_rw [map_mul, Complex.conj_conj, mul_comm (conj _)]
      exact hcorr k hk j hj h
    · exact hcorr j hj k hk h
  have row (j : ℕ) (hj : j ∈ range H) :
      (∑ k ∈ range H, (∑ i ∈ range N, a i j * conj (a i k)).re) ≤ N + H * X := by
    simpa only [sum_add_distrib, sum_ite_eq, if_pos hj, sum_const, card_range, nsmul_eq_mul]
      using sum_le_sum (bound j hj)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum row

private lemma average_arith {N H M Q A : ℝ} (hN : 0 ≤ N) (hM : 0 < M)
    (hQ : 24 ≤ Q) (hH : Q^3 ≤ H) (hn : N ≤ 2*M) (hA : 0 ≤ A)
    (hsq : A^2 ≤ N * (H * (N + H * (M/Q^3)))) :
    A + H * (2 * (M/Q^3)) ≤ H * (M/Q) := by
  have hq : 0 < Q := by linarith
  have hh : 0 < H := (by positivity : 0 < Q^3).trans_le hH
  have hm : M ≤ H * (M/Q^3) := by
    calc M = Q^3 * (M/Q^3) := by field_simp
         _ ≤ _ := by gcongr
  have h : A ≤ H * (M/(2*Q)) := by
    apply (sq_le_sq₀ hA (by positivity)).mp
    calc A^2 ≤ _ := hsq
         _ ≤ 2*M * (H * (2*(H * (M/Q^3)) + H * (M/Q^3))) := by
           have hh' := hn.trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
           gcongr
         _ = 24 * ((H*M)^2 / (4*Q^3)) := by ring
         _ ≤ Q * ((H*M)^2 / (4*Q^3)) := by gcongr
         _ = (H * (M/(2*Q)))^2 := by field_simp; norm_num
  have h' : 2 * (M/Q^3) ≤ M/(2*Q) := by
    field_simp
    nlinarith
  calc A + H * (2 * (M/Q^3)) ≤ H * (M/(2*Q)) + H * (M/(2*Q)) := by gcongr
       _ = _ := by ring

/-- Averaging over small shifts and using Cauchy-Schwarz gives cancellation if
all distinct pairs of shifts give small correlations on the *original* range. -/
theorem differencing {N H : ℕ} {M Q : ℝ} {s : ℕ → ℕ} {f : ℕ → ℂ}
    (hM : 0 < M) (hQ : 24 ≤ Q) (hN : (N : ℝ) ≤ 2*M) (hH : Q^3 ≤ H)
    (hs : ∀ j ∈ range H, (s j : ℝ) ≤ M/Q^3) (hf : ∀ i, ‖f i‖ = 1)
    (hcorr : ∀ j ∈ range H, ∀ k ∈ range H, k < j →
      ‖∑ i ∈ range N, f (i + s j) * conj (f (i + s k))‖ ≤ M/Q^3) :
    ‖∑ i ∈ range N, f i‖ ≤ M/Q := by
  have hq : 0 < Q := by linarith
  have hh : 0 < (H : ℝ) := (by positivity : 0 < Q^3).trans_le hH
  let A := ∑ i ∈ range N, ∑ j ∈ range H, f (i + s j)
  let S := ∑ i ∈ range N, f i
  have ha : ‖A‖^2 ≤ (N : ℝ) * (H * (N + H * (M/Q^3))) :=
    matrix_bound (a := fun i j => f (i + s j)) (by positivity) (fun _ _ => hf _) hcorr
  have err : ‖A - H * S‖ ≤ H * (2 * (M/Q^3)) := by
    have eq : (H : ℂ) * S = ∑ _j ∈ range H, S := by simp [nsmul_eq_mul]
    dsimp only [A]
    rw [eq, sum_comm, ← sum_sub_distrib]
    have small (j : ℕ) (hj : j ∈ range H) :
        ‖(∑ i ∈ range N, f (i + s j)) - S‖ ≤ 2 * (M/Q^3) := by
      rw [norm_sub_rev]
      exact (shift_bound hf N (s j)).trans (mul_le_mul_of_nonneg_left (hs j hj) (by norm_num))
    simpa only [sum_const, card_range, nsmul_eq_mul] using norm_sum_le_of_le _ small
  apply (mul_le_mul_iff_of_pos_left hh).mp
  calc
    (H : ℝ) * ‖S‖ = ‖(H : ℂ) * S‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ ‖A‖ + ‖A - H * S‖ := norm_le_norm_add_norm_sub _ _
    _ ≤ ‖A‖ + H * (2 * (M/Q^3)) := add_le_add le_rfl err
    _ ≤ _ := average_arith (Nat.cast_nonneg N) hM hQ hH hN (norm_nonneg A) ha

end ET.Vdc
