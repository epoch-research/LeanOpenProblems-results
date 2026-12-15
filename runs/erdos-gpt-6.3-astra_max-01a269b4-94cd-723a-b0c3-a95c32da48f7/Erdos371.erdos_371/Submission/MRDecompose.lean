import Submission.Setup
import Submission.LogFourier
import Submission.Primes
import Submission.MDWeight

/-!
# A binned prime decomposition of the dyadic polynomial

The prime average factors into a short sum of products. The mean-value estimate
is applied to the aggregate coefficient error, before Cauchy-Schwarz is used on
the factored terms. Thus the cost of the partition appears only in the main sum.
-/

noncomputable section
namespace ET
open MR Real Filter Finset
namespace MD

lemma mass_eventually : ∀ᶠ L : ℝ in atTop,
    2 ≤ mass (band L) ∧ log L ≤ 2*mass (band L) ∧ mass (band L) ≤ 2*L := by
  obtain ⟨K, hK, h⟩ := mertens
  filter_upwards [eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*K + 2))] with L hL hlog
  have hx : 2 ≤ exp L := by linarith only [hL, add_one_le_exp L]
  have hxy : exp L ≤ exp (L^2) := exp_le_exp.mpr (le_self_pow₀ (by linarith) (by decide))
  have hu := h _ _ hx hxy
  rw [log_exp, log_exp, log_pow, Nat.cast_ofNat, abs_le] at hu
  have hl := log_le_sub_one_of_pos (show 0 < L by linarith)
  unfold band
  exact ⟨by linarith only [hu.1, hlog, hK], by linarith only [hu.1, hlog],
    by linarith only [hu.2, hlog, hl, hL]⟩

/-- The mean-square cost of the error before dividing by the prime mass. -/
lemma error_mean : ∃ C : ℝ, 0 < C ∧ ∀ {L N : ℝ}, 2 ≤ L → exp (L^3) ≤ N →
    1 ≤ mass (band L) → mass (band L) ≤ 2*L → ∀ {F : ℕ → ℂ}, (∀ n, ‖F n‖ ≤ 1) →
    ∀ {S : Finset ℤ}, S ⊆ freqs N →
      (∑ t ∈ S, ‖scaled N (box N (4*N)) (err L N F) t‖^2) ≤ C*mass (band L) := by
  obtain ⟨D, hD, hdp⟩ := dp_mean
  refine ⟨36*D, by positivity, ?_⟩
  intro L N hL hN hm hm' F hF S hS
  have hN₀ := (exp_pos _).trans_le hN
  have hN₁ : 1 ≤ N := by linarith only [hL, le_scale hL hN]
  have hs : ∀ n ∈ box N (4*N), N ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*N := by
    intro n hn
    obtain ⟨hl, hu⟩ := (mem_box hN₀.le).mp hn
    exact ⟨hl.le, by linarith⟩
  have hu := hdp hN₁ hN₀.le le_rfl _ hs (err L N F)
  simp only [scaled, norm_div, Complex.norm_of_nonneg hN₀.le, div_pow, ← sum_div]
  apply (div_le_iff₀ (by positivity : 0 < N^2)).mpr
  calc
    _ ≤ ∑ t ∈ freqs N, ‖dp (box N (4*N)) (err L N F) t‖^2 :=
      sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _
    _ ≤ D*N * ∑ n ∈ box N (4*N), ‖err L N F n‖^2 := hu
    _ ≤ D*N * (36*N*mass (band L)) :=
      mul_le_mul_of_nonneg_left (error_sq hL hN hm hm' hF) (by positivity)
    _ = _ := by ring

private lemma bin_sum_sq {m : ℕ} (d : Fin m → ℂ) :
    ‖∑ i, d i‖^2 ≤ (m:ℝ) * ∑ i, ‖d i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa only [card_univ, Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ ‖d i‖))

/-- Cauchy-Schwarz for the bin terms, keeping the error separate. -/
lemma energy {m : ℕ} {S : Finset ℤ} {A H L : ℝ} (hA : 0 < A) (hH : 2 ≤ H)
    (hl : 0 < log L) (hlH : log L ≤ 2*H) (hm : (m:ℝ) ≤ L^30)
    (a e : ℤ → ℂ) (d : Fin m → ℤ → ℂ)
    (hid : ∀ t, (H:ℂ) * a t = e t + ∑ i, d i t)
    (he : (∑ t ∈ S, ‖e t‖^2) ≤ A*H) :
    (∑ t ∈ S, ‖a t‖^2) ≤ 4*A / log L + L^30 * ∑ i, ∑ t ∈ S, ‖d i t‖^2 := by
  have hH₀ : 0 < H := by linarith
  have hterm (t : ℤ) : H^2 * ‖a t‖^2 ≤ 2*‖e t‖^2 + 2*m * ∑ i, ‖d i t‖^2 := by
    calc
      _ = ‖e t + ∑ i, d i t‖^2 := by
        rw [← hid, norm_mul, Complex.norm_of_nonneg hH₀.le, mul_pow]
      _ ≤ (‖e t‖ + ‖∑ i, d i t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ ≤ _ := by
        linarith only [sq_nonneg (‖e t‖ - ‖∑ i, d i t‖), bin_sum_sq (fun i ↦ d i t)]
  have ha : 2*(A*H) ≤ H^2 * (4*A / log L) := by
    rw [mul_div, le_div_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hlH (show 0 ≤ 2*(A*H) by positivity)]
  have hb : 2*(m:ℝ) ≤ H^2 * L^30 := by
    have h₂ : 2 ≤ H^2 := hH.trans (le_self_pow₀ (by linarith) (by decide))
    exact mul_le_mul h₂ hm (by positivity) (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < H^2)).mp
  calc
    _ ≤ ∑ t ∈ S, (2*‖e t‖^2 + 2*m * ∑ i, ‖d i t‖^2) := by
      rw [mul_sum]
      exact sum_le_sum fun t _ ↦ hterm t
    _ = 2*(∑ t ∈ S, ‖e t‖^2) + (2*m) * ∑ i, ∑ t ∈ S, ‖d i t‖^2 := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    _ ≤ H^2 * (4*A / log L) + (H^2 * L^30) * ∑ i, ∑ t ∈ S, ‖d i t‖^2 :=
      add_le_add ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ha)
        (mul_le_mul_of_nonneg_right hb (by positivity))
    _ = _ := by rw [mul_add, mul_assoc (H^2)]

end MD

/-- Decompose a stable polynomial twisted by a root of unity into a bounded number
of products with short prime factors, uniformly for every subset of frequencies. -/
theorem mr_decompose : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ᶠ L : ℝ in atTop,
    ∀ N : ℝ, exp (L^3) ≤ N → ∀ f : ℕ → ℝ, OneBounded f → Stable (exp (L^2)) f →
    ∀ z : ℂ, ‖z‖ = 1 → z^q = 1 →
    ∃ (m : ℕ) (b : Fin m → MR.Bin L) (g : Fin m → ℕ → ℂ), (m:ℝ) ≤ L^30 ∧
      (∀ i n, ‖g i n‖ ≤ 1) ∧ ∀ S : Finset ℤ, S ⊆ freqs N →
      (∑ t ∈ S, ‖scaled N (dyad N) (twist f z) t‖^2) ≤
        C / log L + L^30 * ∑ i, ∑ t ∈ S, ‖(b i).term N (g i) t‖^2 := by
  obtain ⟨A, hA, he⟩ := MD.error_mean
  refine ⟨4*A, by positivity, ?_⟩
  intro q hq
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (q:ℝ), MD.mass_eventually]
    with L hL hqL hM
  intro N hN f hf hs z hz hzq
  obtain ⟨m, b, g, hm, hg, hbg⟩ := MD.factor hL hq hqL N hf hs hz hzq
  refine ⟨m, b, g, hm, hg, ?_⟩
  intro S hS
  obtain ⟨hH, hlH, hH'⟩ := hM
  have hl := log_pos (show 1 < L by linarith)
  have he' := he hL hN (by linarith) hH' (MD.twist_bound hf hz) hS
  refine MD.energy hA hH hl hlH hm (scaled N (dyad N) (twist f z))
    (scaled N (box N (4*N)) (MD.err L N (twist f z))) (fun i ↦ (b i).term N (g i)) ?_ he'
  intro t
  rw [hbg]
  exact MD.factor_identity hL ((exp_pos _).le.trans hN) _ _

end ET
