import Submission.PhaseSum
import Submission.Separated

/-!
# Incomplete divisor sums twisted by a completely multiplicative function

The mean of the absolute value is negligible for any logarithmic intervals,
even chosen separately at each polynomial value, provided the twists satisfy
a divergence condition on the primes. The twist may vary with `N`.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped ArithmeticFunction.sigma

namespace Erdos975

variable {f : ℤ[X]} {g : ℕ → ℕ → ℂ} {ε α H : ℝ}

/-- Cancellation for any sufficiently slowly varying cutoffs. -/
theorem phaseSum_small (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hg : ∀ N, IsTwist (g N))
    (hprime : Tendsto (fun N => primeMass f (phaseCost (g N)) N) atTop atTop)
    (hε : 0 < ε) (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ → ℝ → ℝ, (∀ n x, |w n x| ≤ 1) →
      (∀ n x y, 0 ≤ y → |w n (x+y) - w n x| ≤ 1 / (α*log N) * y) →
      ∑ n ∈ Iic N, ‖phaseSum (g N) (w n) (polyVal f n) 0‖ ≤ ε * scale N := by
  obtain ⟨η,hη,htrans⟩ := rare_divisor_transfer hd hi hpos (half_pos hε)
  obtain ⟨_,B,_,hB⟩ := tauSum_order hd hi hpos
  let t := max 0 (B / (ε/2))
  have ht : 0 ≤ t := le_max_left ..
  have htb : B ≤ ε/2 * (t+1) := (div_le_iff₀ (half_pos hε)).mp
    (show B / (ε / 2) ≤ t+1 from (le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)) |>.trans_eq
      (mul_comm ..)
  let δ := 1/(2*(t+1))
  have hδ : 0 < δ := by unfold δ; positivity
  let k := f.natDegree + 1
  let K := max 0 (8 * (2 * k / (α * δ) - log δ))
  have hK : 0 ≤ K := le_max_left ..
  have hK' : 8 * (2 * k / (α * δ) - log δ) ≤ K := le_max_right ..
  have hcost := primeCost_typical hd hi (fun N _ hp => phaseCost_mem (hg N) hp) hprime hK hη
  filter_upwards [htrans, hB, hcost, polyVal_bound_uniform hd hpos,
    log_N_atTop.eventually_gt_atTop 0, scale_atTop.eventually_gt_atTop 0]
    with N h₁ h₂ h₃ h₄ hN hN'
  intro w hw hw'
  calc
    _ ≤ tauSum f N / (t+1) + ε/2 * scale N := by
      refine h₁ _ h₃ _ t ht (fun n _ => phaseSum_le (hg N) (hw n) _ _) ?_
      intro n hn d hd _ hbad
      obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
      have hcost₁ := primeCost_mono (fun _ hp => (phaseCost_mem (hg N) hp).1) hd hm
      have hcost₂ : K ≤ primeCost (phaseCost (g N)) (polyVal f n) :=
        (le_of_not_ge hbad).trans hcost₁
      let L := 1 / (α * log N)
      have hL : 0 ≤ L := by unfold L; positivity
      have hu : log (polyVal f n) ≤ k * log N := by
        have h := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (Nat.cast_le.mpr (h₄ n hn))
        rwa [Nat.cast_pow, log_pow] at h
      have he : exp (2 * L * log (polyVal f n) / δ -
          primeCost (phaseCost (g N)) (polyVal f n) / 8) ≤ δ := by
        refine le_trans (exp_le_exp.mpr ?_) (exp_log hδ).le
        have ht' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu
          (show 0 ≤ 2*L by positivity)) hδ.le
        rw [show 2 * L * (k * log N) / δ = 2*k / (α*δ) by unfold L; field_simp] at ht'
        linarith
      refine (phaseSum_bound (hg N) hL hδ (hw n) (hw' n) _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add_right he δ) (Nat.cast_nonneg _)).trans ?_
      apply le_of_eq; unfold δ; field_simp; ring
    _ ≤ ε/2 * scale N + ε/2 * scale N := by
      refine add_le_add ?_ le_rfl
      rw [div_le_iff₀ (by positivity),mul_right_comm]
      exact ((div_le_iff₀ hN').mp h₂.2).trans (mul_le_mul_of_nonneg_right htb hN'.le)
    _ = _ := by ring

private def ramp (H u x : ℝ) := max (1 - max ((x-u)/H) 0) 0

private lemma ramp_le (H u x : ℝ) : |ramp H u x| ≤ 1 := by
  rw [ramp,abs_of_nonneg (le_max_right ..)]
  exact max_le (sub_le_self _ (le_max_right ..)) zero_le_one

private lemma ramp_lip (hH : 0 < H) (u x y : ℝ) (hy : 0 ≤ y) :
    |ramp H u (x+y) - ramp H u x| ≤ 1 / H * y := by
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [← sub_div, show x+y-u-(x-u) = y by ring, abs_of_nonneg (div_nonneg hy hH.le)]
  exact le_of_eq (by ring)

def phasePrefix (g : ℕ → ℂ) (u : ℝ) (m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors, if log d ≤ u then g d else 0

private lemma prefix_approx {g : ℕ → ℂ} (hg : IsTwist g) (hH : 0 < H) (u : ℝ) (m : ℕ) :
    ‖phasePrefix g u m‖ ≤ #(band u (u+H) m) + ‖phaseSum g (ramp H u) m 0‖ := by
  refine (norm_le_norm_sub_add ..).trans (add_le_add_left ?_ _)
  rw [phasePrefix,phaseSum,← sum_sub_distrib,band, ← sum_boole]
  refine norm_sum_le_of_le _ fun d hd => ?_
  rw [zero_add]
  by_cases h : log d ≤ u
  · have he : ramp H u (log d) = 1 := by
      rw [ramp,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hH.le)]
      simp
    simp [he,h,not_lt.mpr h]
  rw [if_neg h,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases h' : log d ≤ u + H
  · rw [if_pos ⟨lt_of_not_ge h,h'⟩]
    exact mul_le_one₀ (hg.1 d (Nat.pos_of_mem_divisors hd)) (abs_nonneg _) (ramp_le ..)
  · have h₁ : 1 ≤ (log d - u)/H := (le_div_iff₀ hH).mpr (by linarith)
    have he : ramp H u (log d) = 0 := max_eq_right (sub_nonpos.mpr (h₁.trans (le_max_left ..)))
    simp [h',he]

lemma phasePrefix_small (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hg : ∀ N, IsTwist (g N))
    (hprime : Tendsto (fun N => primeMass f (phaseCost (g N)) N) atTop atTop) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℕ → ℝ,
      ∑ n ∈ Iic N, ‖phasePrefix (g N) (u n) (polyVal f n)‖ ≤ ε * scale N := by
  obtain ⟨α,hα,hbands⟩ := narrow_divisor_bound hd hi hpos (half_pos hε)
  filter_upwards [hbands, phaseSum_small hd hi hpos hg hprime (half_pos hε) hα,
    log_N_atTop.eventually_gt_atTop 0] with N hb hN hN'
  intro u
  have hH := mul_pos hα hN'
  refine (sum_le_sum fun n _ => prefix_approx (hg N) hH (u n) (polyVal f n)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (hb _ ?_) (hN _ (fun _ x => ramp_le _ _ x) (fun _ => ramp_lip hH _))).trans
    (le_of_eq (by ring))
  intro n hn
  refine ⟨filter_subset ..,?_⟩
  intro d hd e he
  linarith [(mem_filter.mp hd).2.2,(mem_filter.mp he).2.1]

/-- Uniform cancellation of non-pretentious multiplicative twists in bands,
with arbitrary upper and lower limits at each polynomial value. -/
theorem phase_band_bound (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hg : ∀ N, IsTwist (g N))
    (hprime : Tendsto (fun N => primeMass f (phaseCost (g N)) N) atTop atTop) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℕ → ℝ,
      ∑ n ∈ Iic N, ‖∑ d ∈ band (u n) (v n) (polyVal f n), g N d‖ ≤ ε * scale N := by
  filter_upwards [phasePrefix_small hd hi hpos hg hprime (half_pos hε)] with N hN
  intro u v
  refine le_trans ?_ ((add_le_add (hN v) (hN (fun n => min (u n) (v n)))).trans (by apply le_of_eq; ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  refine le_trans ?_ (norm_sub_le ..)
  apply le_of_eq; congr 1
  rw [phasePrefix,phasePrefix,← sum_sub_distrib,band,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  simp only [le_min_iff,← not_le]
  by_cases hu : log d ≤ u n <;> by_cases hv : log d ≤ v n <;> simp [hu,hv]

end Erdos975
