import Submission.STModel
import Submission.LogFourier
import Submission.DivisorPhase
import Submission.Katai

/-!
# Approximate tones on a dilated dyad, at a fixed phase

For a root of unity, obtain the energy threshold by interpolation, then the
bandwidth from the energy criterion, then the tolerance by interpolation.
The short divisor model transfers this estimate to the centered indicator.
For the remaining phases, Kátai's estimate applies directly.
-/

noncomputable section
namespace ET.ST
open Real Finset Filter

/-- Test on the dyad at one specified phase. -/
def PhaseBound (N ε τ : ℝ) (z : ℂ) (f : ℕ → ℝ) : Prop :=
  ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → (∀ n, ‖g (n+1) - z * g n‖ ≤ τ) →
    ‖∑ n ∈ dyad N, (f n:ℂ) * g n‖ ≤ ε * N

lemma unscale {N δ : ℝ} (hN : 0 < N) {s : Finset ℕ} {T : Finset ℤ} {f : ℕ → ℂ}
    (he : (∑ t ∈ T, ‖scaled N s f t‖^2) ≤ δ) :
    (∑ t ∈ T, ‖dp s f t‖^2) ≤ δ * N^2 := by
  simp only [scaled, norm_div, Complex.norm_of_nonneg hN.le, div_pow, ← sum_div] at he
  exact (div_le_iff₀ (sq_pos_of_pos hN)).mp he

/-- Pair the twist with the slowly varying function `g n / z^n`. -/
lemma criterion_phase (he : EnergyCriterion) {a c ε : ℝ} {q : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) (hq : 0 < q) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ N : ℝ in atTop, ∀ f : ℕ → ℝ,
      OneBounded f → Stable (N^a) f → ∀ z : ℂ, ‖z‖ = 1 → z^q = 1 →
      (∀ t ∈ freqs N, ‖scaled N (dyad N) (twist f z) t‖ ≤ N^(-c)) →
      PhaseBound N ε τ z f := by
  obtain ⟨δ, hδ, hi⟩ := dp_interpolate ε hε
  obtain ⟨h, hh, he'⟩ := he a c δ q ha hc hδ hq
  obtain ⟨τ, hτ, hi⟩ := hi h hh
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), he', hi] with N hN hen hint
  intro f hf hst z hz hzq hsave g hg hstep
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  let G := fun n ↦ g n / z^n
  have hf' (n : ℕ) (_ : n ∈ dyad N) : ‖twist f z n‖ ≤ 1 := by
    rw [twist, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, one_pow, mul_one]
    exact hf n
  have hG (n : ℕ) : ‖G n‖ ≤ 1 := by
    simpa only [G, norm_div, norm_pow, hz, one_pow, div_one] using hg n
  have hslow (n : ℕ) : ‖G (n+1) - G n‖ ≤ τ := by
    have heq : g n / z^n = z * g n / z^(n+1) := by
      rw [pow_succ', mul_div_mul_left _ _ hz₀]
    dsimp only [G]
    rw [heq, ← sub_div, norm_div, norm_pow, hz, one_pow, div_one]
    exact hstep n
  have hpair := hint (twist f z) G hf' hG hslow (unscale hN (hen f hf hst z hz hzq hsave))
  simpa only [twist, G, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hz₀)] using hpair

/-- A fixed change of scale is absorbed by a strict increase in the exponent. -/
lemma dilate_bound {u v c d : ℝ} (hu : 0 < u) (hv : 0 < v) (hcd : c < d) :
    ∀ᶠ X : ℕ in atTop, (u * X)^c ≤ (v * X)^d := by
  have hnat : Tendsto (fun X : ℕ ↦ (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh := (tendsto_rpow_atTop (sub_pos.mpr hcd)).comp hnat
  filter_upwards [hnat.eventually_gt_atTop 0, hh.eventually_ge_atTop (u^c / v^d)] with X hX hr
  rw [mul_rpow hu.le hX.le, mul_rpow hv.le hX.le]
  calc
    _ ≤ ((X:ℝ)^(d-c) * v^d) * (X:ℝ)^c :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hr) (by positivity)
    _ = _ := by rw [mul_comm _ (v^d), mul_assoc, ← rpow_add hX, sub_add_cancel]

lemma root_phase (he : EnergyCriterion) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    {z : ℂ} (hz : ‖z‖ = 1) {q : ℕ} (hq : 0 < q) (hzq : z^q = 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ u : ℝ, 0 < u → ∀ᶠ X : ℕ in atTop,
      ∀ y : ℕ, (X:ℝ)^a ≤ y → PhaseBound (u*X) ε τ z (centered X y) := by
  obtain ⟨B, hB, hm⟩ := smooth_model a ha
  have hB₀ := zero_lt_one.trans_le hB
  obtain ⟨b, hb, hb₁, hm⟩ := hm (ε/4) (by positivity)
  obtain ⟨c, hc, hd⟩ := divisor_saving (b/2) (by positivity) (by linarith) q hq
  obtain ⟨τ, hτ, hp⟩ := criterion_phase he (half_pos ha) hc
    (show 0 < ε/2/B by positivity) hq
  refine ⟨τ, hτ, ?_⟩
  intro u hu
  have hnat : Tendsto (fun X : ℕ ↦ (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN := hnat.const_mul_atTop hu
  have hcut := dilate_bound zero_lt_one hu (show 1-b < 1-b/2 by linarith)
  have hst := dilate_bound hu zero_lt_one (show a/2 < a by linarith)
  simp only [one_mul] at hcut hst
  filter_upwards [hm (2*u) (by positivity), hN.eventually hd, hN.eventually hp, hcut, hst,
    ((tendsto_rpow_atTop ha).comp hnat).eventually_ge_atTop (q:ℝ)] with X hm hd hp hcut hst hqX
  intro y hy
  obtain ⟨s, w, hs, hbound, herr⟩ := hm y hy
  let N := u * X
  have hsub : dyad N ⊆ box 0 (2*u*X) := by
    intro n hn
    rw [mul_assoc]
    exact (mem_box le_rfl).mpr ⟨Nat.cast_pos.mpr (pos_of_mem_dyad hn),
      ((mem_dyad (by positivity : 0 ≤ N)).mp hn).2⟩
  have hm' : ∀ n ∈ dyad N, |divSum s w n| ≤ B := fun n hn ↦ hbound n (hsub hn)
  have hq' : q ≤ y := Nat.cast_le.mp (hqX.trans hy)
  have hsave := hd s (fun d hd ↦ ⟨(hs d hd).1, (hs d hd).2.1.trans hcut,
    coprime_of_rough (hs d hd).2.2.1 hq hq'⟩) w (fun d hd ↦ (hs d hd).2.2.2) z hz hzq
  have hphase : PhaseBound N (ε/2/B) τ z (clip B (divSum s w)) :=
    hp _ (clip_bounded _ _) (clip_stable (fun d hd ↦ (hs d hd).2.2.1) (hst.trans hy) B w)
      z hz hzq fun t ht ↦ (clip_saving hB hm' N z t).trans (hsave t ht)
  have he' : (∑ n ∈ dyad N, |centered X y n - divSum s w n|) ≤ ε/4 * (2*u*X) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)).trans herr
  intro g hg hstep
  refine (model_bound hB₀ hm' he' hg).trans ?_
  calc
    _ ≤ ε/4 * (2*u*X) + B * (ε/2/B * N) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hphase g hg hstep) hB₀.le)
    _ = _ := by rw [← mul_assoc B, mul_div_cancel₀ _ hB₀.ne']; dsimp [N]; ring

/-- The tolerance may depend on the phase, but is chosen before the dilate. -/
lemma each_phase (he : EnergyCriterion) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ u : ℝ, 0 < u → ∀ᶠ X : ℕ in atTop,
      ∀ y : ℕ, (X:ℝ)^a ≤ y → PhaseBound (u*X) ε τ z (centered X y) := by
  by_cases h : ∃ q : ℕ, 0 < q ∧ z^q = 1
  · obtain ⟨q, hq, hzq⟩ := h
    exact root_phase he ha hε hz hq hzq
  push Not at h
  obtain ⟨τ, R, hτ, hk⟩ := katai z hz h ε hε
  refine ⟨τ, hτ, ?_⟩
  intro u hu
  have hnat : Tendsto (fun X : ℕ ↦ (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(hnat.const_mul_atTop hu).eventually hk,
    ((tendsto_rpow_atTop ha).comp hnat).eventually_ge_atTop R] with X hk hR
  intro y hy
  exact hk _ (centered_bounded X y) fun p hp hpy ↦
    centered_stable X y p hp ((hpy.trans hR).trans hy)

end ET.ST
