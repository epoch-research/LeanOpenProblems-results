import Submission.LadderSetup
import Submission.STDyad

/-!
# Uniform absence of approximate tones for the centered smooth indicator

A finite cover of the unit circle makes the fixed-phase dyad bound uniform.
Since the tolerance is independent of the dilate, we can use it on every
member of a finite dyadic decomposition and estimate the short tail trivially.
-/

noncomputable section
namespace ET
open Finset Filter
namespace ST

lemma near_phase {N ε r τ : ℝ} {z w : ℂ} {f : ℕ → ℝ} (hw : PhaseBound N ε r w f)
    (hz : dist z w < r/2) (hτ : τ ≤ r/2) : PhaseBound N ε τ z f := by
  intro g hg hstep
  refine hw g hg fun n ↦ ?_
  rw [dist_eq_norm] at hz
  calc
    _ ≤ ‖g (n+1) - z * g n‖ + ‖z * g n - w * g n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r/2 + r/2 := by
      refine add_le_add ((hstep n).trans hτ) ?_
      rw [← sub_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg n)).trans hz.le
    _ = _ := add_halves _

/-- Use half the minimum tolerance from a finite subcover by half-radius balls. -/
lemma uniform_dyads (he : EnergyCriterion) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ u : ℝ, 0 < u → ∀ᶠ X : ℕ in atTop,
      ∀ y : ℕ, (X:ℝ)^a ≤ y → NoToneOn (dyad (u*X)) (u*X) ε τ (centered X y) := by
  let S := {z : ℂ | ‖z‖ = 1}
  have hs : IsCompact S := by
    simpa only [S, Metric.sphere, dist_zero_right] using isCompact_sphere (0:ℂ) 1
  choose r hr hp using fun z : S ↦ each_phase he ha hε z z.2
  let U := fun z : S ↦ Metric.ball (z:ℂ) (r z / 2)
  have hcov : S ⊆ ⋃ z : S, U z := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr _))⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hcov
  obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.mp (ht (show (1:ℂ) ∈ S by simp [S]))
  obtain ⟨w, -, hw⟩ := exists_min_image t r ⟨z, hz⟩
  refine ⟨r w / 2, half_pos (hr w), ?_⟩
  intro u hu
  filter_upwards [(eventually_all_finset t).mpr (fun z _ ↦ hp z u hu)] with X hX
  intro y hy z hz
  obtain ⟨v, hv, hclose⟩ := Set.mem_iUnion₂.mp (ht (show z ∈ S from hz))
  exact near_phase (hX v hv y hy) (Metric.mem_ball.mp hclose) (by linarith only [hw v hv])

lemma box_bound {R : ℝ} (hR : 0 ≤ R) {f : ℕ → ℝ} (hf : OneBounded f)
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) : ‖∑ n ∈ box 0 R, (f n:ℂ) * g n‖ ≤ R := by
  calc
    _ ≤ ∑ _n ∈ box 0 R, (1:ℝ) := by
      refine norm_sum_le_of_le _ fun n _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_one₀ (hf n) (norm_nonneg _) (hg n)
    _ ≤ R := by
      rw [sum_const, nsmul_eq_mul, mul_one, EP.card_box]
      exact Nat.floor_le hR

lemma split_box {N : ℝ} (hN : 0 ≤ N) (F : ℕ → ℂ) :
    (∑ n ∈ box 0 (2*N), F n) = (∑ n ∈ box 0 N, F n) + ∑ n ∈ dyad N, F n :=
  (sum_Ioc_consecutive F (Nat.floor_mono hN)
    (Nat.floor_mono (show N ≤ 2*N by linarith))).symm

/-- After `k` dyads the untreated initial interval has relative length `2⁻ᵏ`. -/
lemma assemble {a ε τ : ℝ} (hε : 0 < ε)
    (hd : ∀ u : ℝ, 0 < u → ∀ᶠ X : ℕ in atTop,
      ∀ y : ℕ, (X:ℝ)^a ≤ y → NoToneOn (dyad (u*X)) (u*X) ε τ (centered X y))
    (k : ℕ) (u : ℝ) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, (X:ℝ)^a ≤ y →
      NoToneOn (box 0 (u*X)) (u*X) (ε + (1/2:ℝ)^k) τ (centered X y) := by
  induction k generalizing u with
  | zero =>
    refine Eventually.of_forall fun X y _ z _ g hg _ ↦ ?_
    exact (box_bound (by positivity) (centered_bounded X y) hg).trans
      (le_mul_of_one_le_left (by positivity) (by rw [pow_zero]; linarith))
  | succ k ih =>
    filter_upwards [ih (u/2) (half_pos hu), hd (u/2) (half_pos hu)] with X hsmall hband
    intro y hy z hz g hg hstep
    have hs := hsmall y hy z hz g hg hstep
    have hb := hband y hy z hz g hg hstep
    rw [show u * X = 2 * (u/2 * X) by ring, split_box (by positivity)]
    refine (norm_add_le _ _).trans ((add_le_add hs hb).trans_eq ?_)
    rw [pow_succ]
    ring

end ST

/-- The short-interval energy criterion rules out approximate tones uniformly
for the centered smooth indicator on every fixed positive integer dilate. -/
theorem smooth_tones (he : EnergyCriterion) : SmoothTones := by
  intro a ε ha hε
  obtain ⟨τ, hτ, hd⟩ := ST.uniform_dyads he ha (half_pos hε)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨τ, hτ, ?_⟩
  intro C hC
  filter_upwards [ST.assemble (half_pos hε) hd k C (by positivity)] with X hX
  intro y hy z hz g hg hstep
  have hc := hX y hy z hz g hg hstep
  rw [← Nat.cast_mul] at hc
  simp only [box, Nat.floor_zero, Nat.floor_natCast] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith only [hk]) (Nat.cast_nonneg _))

end ET
