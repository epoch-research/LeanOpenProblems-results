import Submission.Mix
import Submission.Det
import Submission.Discrep

/-! The mixed term between the single-divisor ray and the low-frequency projection. -/
namespace E821.Frame
open Finset Real
open scoped ComplexConjugate
variable {a : Frame} {N M R H c : ℕ}

private lemma sum_modes_mult (R D : ℕ) (f : ℕ → ℕ × ℕ → ℝ) :
    (∑ r ∈ dy R, ∑ z ∈ modesQ r D, f r z) =
      ∑ z ∈ freq D, ∑ r ∈ mult R z.1, f r z := by
  apply sum_comm'
  intro r z
  simp only [modesQ, mult, mem_filter, and_assoc, and_left_comm, and_comm]

/-- On the support of the ray, the projection depends on `n` instead of `m`.
The factor `r` cancels, and interchanging `m` with its quotient gives the grid. -/
private lemma inner_grid (s : a.Span N M R H c) (α V : ℕ → ℝ) :
    inner R c (a.ray N α V) (a.proj N α) =
      ∑ z ∈ freq (a.K^1000), ∑ n ∈ a.pool N,
        α n * (ph z n * hat (a.pool N) α z).re * grid R c n z.1 V := by
  calc
    _ = ∑ r ∈ dy R, ∑ z ∈ modesQ r (a.K^1000), ∑ n ∈ a.pool N,
        α n * (ph z n * hat (a.pool N) α z).re *
          ∑ y ∈ Ico (c*n) (4*c*n) with n ∣ r*y+1, V y := by
      rw [inner]
      refine sum_congr rfl fun r hr => ?_
      have hr' : 0 < r := s.rp.trans (mem_Ico.mp hr).1
      simp only [ray, sum_mul]
      rw [sum_comm, mul_sum, sum_comm (s := modesQ r _)]
      refine sum_congr rfl fun n hn => ?_
      have hn' := (a.pool_rough hn).1
      rw [← interchange n r c hn' hr' s.cp V]
      simp only [ite_mul, zero_mul, ← sum_filter]
      rw [mul_sum, ← sum_mul, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hm, hd⟩ := mem_filter.mp hm
      have hm' : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
      rw [proj, project_on r _ m n hr' _ _ hd hn' hm', ← mul_sum,
        mul_left_comm (r : ℝ), mul_div_cancel₀ _ (by positivity)]
      exact mul_right_comm _ _ _
    _ = _ := by
      rw [sum_modes_mult]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [grid, mul_sum]

private lemma sum_ph_hat (I : Finset ℕ) (α : ℕ → ℝ) (z : ℕ × ℕ) :
    ∑ n ∈ I, α n * (ph z n * hat I α z).re = ‖hat I α z‖^2 := by
  have h : (∑ n ∈ I, (α n : ℂ) * ph z n) = conj (hat I α z) := by
    simp only [hat, ph, neg_mul, e_neg, map_sum, map_mul, Complex.conj_ofReal]
  calc
    _ = ((∑ n ∈ I, (α n : ℂ) * ph z n) * hat I α z).re := by
      simp only [sum_mul, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul]
    _ = _ := by rw [h, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The main term of each grid counts the moduli carrying that frequency. -/
private lemma spec_grid (a : Frame) (N R c : ℕ) (α : ℕ → ℝ) :
    a.mean1 * a.spec N R c α =
      ∑ z ∈ freq (a.K^1000), ∑ n ∈ a.pool N,
        α n * (ph z n * hat (a.pool N) α z).re * (3*(c:ℝ)*a.mean1*(mult R z.1).card) := by
  unfold spec power
  rw [sum_modes_mult, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_const, nsmul_eq_mul, ← sum_mul, sum_ph_hat]
  ac_rfl

private lemma ph_hat_bound (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (z : ℕ × ℕ) (n : ℕ) :
    |(ph z n * hat (a.pool N) α z).re| ≤ a.K * (2*(N:ℝ)*a.K) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, ph, norm_e, one_mul, hat]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
    using small_sum a N s.nx α ha 1 (by decide)

/-- The extra two divisor factors in the grid error cost only a third moment. -/
private lemma small_tau_sq (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α) :
    (∑ n ∈ a.pool N, |α n| * tau n^2) ≤ a.K * (2*(N:ℝ)*a.K) := by
  have h2 : 2*N ≤ a.X^8 := calc
    _ ≤ a.X*a.X := Nat.mul_le_mul (le_trans (by decide) (a.kbig.trans a.kx)) s.nx
    _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right a.xpos (by decide)
  have hs : a.pool N ⊆ Icc 1 (2*N) := fun n hn =>
    mem_Icc.mpr ⟨(a.pool_rough hn).1, (mem_Ico.mp (a.pool_dy N hn)).2.le⟩
  have ht := a.moments.sum _ h2 3 (by decide)
  rw [Nat.cast_mul, Nat.cast_ofNat] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => pow_nonneg (tau_nonneg n) _)).trans ht) a.kr.le)
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [pow_succ' _ 2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n hn) (sq_nonneg _)

theorem cross (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α) (hg : a.GridOK N R c) :
    |inner R c (a.ray N α a.single) (a.proj N α) - a.mean1 * a.spec N R c α| ≤
      scale N M / (a.K:ℝ)^1500 := by
  let B := a.K * (2*(N:ℝ)*a.K)
  have hB : 0 ≤ B := by unfold B; positivity
  rw [inner_grid s, spec_grid]
  simp only [← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ freq (a.K^1000), B * (B * ((c:ℝ)*R/a.K^30000)) := by
      refine sum_le_sum fun z hz => ?_
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (small_tau_sq s α ha) (by positivity))
      rw [sum_mul]
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_mul]
      have hp := mul_le_mul_of_nonneg_left (ph_hat_bound s α ha z n) (abs_nonneg (α n))
      have he := hg n hn z.1 (freq_pos hz).1 (freq_pos hz).2
      refine (mul_le_mul hp he (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_comm ((c:ℝ)*R), mul_div_assoc, mul_mul_mul_comm]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hf : ((freq (a.K^1000)).card:ℝ) ≤ ((a.K:ℝ)^1000)^2 := by
        exact_mod_cast freq_card (a.K^1000)
      refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
      have hr : 0 < R := s.rp
      have hc : 0 < c := s.cp
      have hn := s.np
      have hk := a.kr
      rw [scale, s.mr]
      unfold B
      push_cast
      grow [a.k2]

end E821.Frame
