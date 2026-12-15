import Submission.Common
import Submission.LFMean
import Submission.LFSmooth

/-!
# Mean square and interpolation for finite logarithmic Fourier sums

`ET.dp_mean` (in `LFMean`) uses a squared geometric sum and separation of points
on the logarithmic circle. For `ET.dp_interpolate`, a cubic kernel on a finite grid
produces an approximation by a short trigonometric polynomial. Its pairing with
the given function is controlled by the low-frequency mean square, with no loss
depending on the grid size.
-/

noncomputable section
namespace ET
open Finset Filter
namespace LF

/-- Finite interpolation estimate for a subset of a multiplicative interval.
`X` bounds the low-frequency ℓ² norm and `E` is the error per sample. -/
lemma interp_finite {M R τ E X : ℝ} {T : ℕ} {s : Finset ℕ} {f g : ℕ → ℂ}
    (hM : 0 < M) (hτ : 0 ≤ τ) (hT : 0 < T) (hL : ((2*T:ℕ):ℝ) ≤ R)
    (hE : 64*τ*M ≤ E*T) (hX : 0 ≤ X)
    (hs : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*M)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (h : ∀ n, ‖g (n+1) - g n‖ ≤ τ)
    (he : (∑ t ∈ freqs R, ‖dp s f t‖^2) ≤ X^2) :
    ‖∑ n ∈ s, f n * g n‖ ≤ (s.card:ℝ) * E + X := by
  obtain ⟨b, hb, happ⟩ := interp_approx hM hτ hE hs hg h
  have hsc := scale_pos hT
  refine le_of_mul_le_mul_left ?_ hsc
  calc
    _ = ‖(scale T:ℂ) * ∑ n ∈ s, f n * g n‖ := by rw [norm_mul, Complex.norm_of_nonneg hsc.le]
    _ ≤ ‖(scale T:ℂ) * (∑ n ∈ s, f n * g n) - (∑ n ∈ s, f n * interpolant T b n)‖ +
        ‖∑ n ∈ s, f n * interpolant T b n‖ := norm_le_norm_sub_add _ _
    _ ≤ (∑ _n ∈ s, scale T * E) + scale T * X := by
      refine add_le_add ?_ (interp_pair_bound hL hX hb he)
      rw [mul_sum, ← sum_sub_distrib]
      refine norm_sum_le_of_le _ fun n hn ↦ ?_
      rw [mul_left_comm (scale T:ℂ) (f n) (g n), ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf n hn)).trans (happ n hn)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private lemma grid_size {h N : ℝ} (hh : 1 ≤ h) (hN : 2*h ≤ N) :
    ∃ T : ℕ, 0 < T ∧ ((2*T:ℕ):ℝ) ≤ N/h ∧ N ≤ 4*h*T := by
  have hh₀ : 0 < h := by linarith
  have hN₀ : 0 < N := by linarith
  have hp : 0 < 2*h := by positivity
  let T := ⌊N / (2*h)⌋₊
  have ht : 1 ≤ T := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ hp).mpr (by linarith))
  refine ⟨T, ht, ?_, ?_⟩
  · have hf : (T:ℝ) ≤ N/(2*h) := Nat.floor_le (by positivity)
    push_cast
    apply (le_div_iff₀ hh₀).mpr
    linarith only [(le_div_iff₀ hp).mp hf]
  · have ht' : (1:ℝ) ≤ T := Nat.one_le_cast.mpr ht
    have hf : N/(2*h) < (T:ℝ) + 1 := Nat.lt_floor_add_one _
    have hr : N/(2*h) ≤ 2*T := by linarith only [ht', hf]
    linarith only [(div_le_iff₀ hp).mp hr]

private lemma dyad_size {N : ℝ} (hN : 0 ≤ N) : ((dyad N).card:ℝ) ≤ 2*N := by
  rw [dyad, box, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

end LF

open LF in
/-- Small low-frequency energy implies small correlation with all uniformly bounded
functions varying sufficiently slowly on consecutive integers. The energy threshold
is chosen before the parameter `h` fixing the bandwidth. -/
theorem dp_interpolate (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 1 ≤ h → ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ N : ℝ in Filter.atTop, ∀ f g : ℕ → ℂ,
        (∀ n ∈ dyad N, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
        (∀ n, ‖g (n+1) - g n‖ ≤ τ) →
        (∑ t ∈ freqs (N/h), ‖dp (dyad N) f t‖^2) ≤ δ * N^2 →
        ‖∑ n ∈ dyad N, f n * g n‖ ≤ ε * N := by
  refine ⟨(ε/2)^2, by positivity, ?_⟩
  intro h hh
  have hh₀ : 0 < h := by linarith
  refine ⟨ε/4/(256*h), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*h)] with N hN
  intro f g hf hg hslow he
  have hN₀ : 0 < N := by linarith
  obtain ⟨T, hT, hL, hNT⟩ := grid_size hh hN
  have hE : 64 * (ε/4/(256*h)) * N ≤ (ε/4) * T := by
    calc
      _ ≤ 64 * (ε/4/(256*h)) * (4*h*T) := mul_le_mul_of_nonneg_left hNT (by positivity)
      _ = (ε/4/(256*h) * (256*h)) * T := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (by positivity : (256:ℝ)*h ≠ 0)]
  have hs : ∀ n ∈ dyad N, N ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*N := by
    intro n hn
    obtain ⟨hl, hu⟩ := (mem_dyad hN₀.le).mp hn
    exact ⟨hl.le, by linarith⟩
  have hX : (∑ t ∈ freqs (N/h), ‖dp (dyad N) f t‖^2) ≤ (ε/2 * N)^2 := by
    rwa [mul_pow]
  calc
    _ ≤ ((dyad N).card:ℝ) * (ε/4) + ε/2 * N :=
      interp_finite hN₀ (by positivity) hT hL hE (by positivity) hs hf hg hslow hX
    _ ≤ 2*N * (ε/4) + ε/2 * N :=
      add_le_add_left (mul_le_mul_of_nonneg_right (dyad_size hN₀.le) (by positivity)) _
    _ = _ := by ring

end ET
