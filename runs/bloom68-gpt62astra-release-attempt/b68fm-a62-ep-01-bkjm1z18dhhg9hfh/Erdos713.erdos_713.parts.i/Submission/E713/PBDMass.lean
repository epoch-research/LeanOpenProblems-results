import Submission.E713.PBDTail
import Submission.E713.PBDScale

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! First-tail and mixed square mass on the original trimmed sequence. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Erdos713Partial.Prism.PBD

private lemma cutoff_grows : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.mpr; intro k
  filter_upwards [eventually_ge_atTop (2^k : ℕ)] with n hn
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_add_right ..)

private lemma cutoff_le {n : ℕ} (hn : 1 ≤ n) : (cutoff n : ℝ) ≤ 212*(n:ℝ)^(1/100 : ℝ) := by
  have hp := Real.le_log_of_pow_le (x := 2) (y := (n:ℝ)) (n := Nat.log 2 n) (by norm_num)
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have h₂ : (1/2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h := (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 n) : 0 ≤ (Nat.log 2 n : ℝ))).trans
    (hp.trans (Real.log_natCast_le_rpow_div n (by norm_num : (0:ℝ) < 1/100)))
  have h₁ := Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 1/100)
  simp only [cutoff, Nat.cast_add, Nat.cast_ofNat]; linarith only [h,h₁]

lemma high_vanish (hs : Hosts) {K : ℝ} (hK : 0 < K) (hb : ∀ᶠ i in atTop, ∀ a : ℕ, 2 ≤ a →
    (flux (hs.G i) a : ℝ) ≤ a*(K*(hs.n i : ℝ)^(49/25 : ℝ))) :
    Tendsto (fun i ↦ (highMass (hs.G i) : ℝ) / (hs.n i : ℝ)^2) atTop (𝓝 0) := by
  have hg : Tendsto (fun i ↦ (cutoff (hs.n i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (cutoff_grows.comp hs.grows)
  have he := (tendsto_const_nhds (x := (36 : ℝ))).div_atTop hg
  have he' := (power_over_square hs (r := 197/100) (by norm_num)).const_mul (1484*K)
  apply squeeze_zero' (.of_forall fun _ ↦ by positivity) _ (by simpa only [mul_zero,add_zero] using he.add he')
  filter_upwards [hs.grows.eventually_ge_atTop 1,hb] with i hn hi
  let x : ℝ := hs.n i
  let a : ℝ := cutoff (hs.n i)
  have hp : 0 < x := by dsimp only [x]; exact_mod_cast (show 0 < hs.n i by omega)
  have h := absorbed (hs.G i) hi
  simp only [Nat.card_fin] at h
  have hcost : 7*a*(K*x^(49/25 : ℝ)) ≤ 1484*K*x^(197/100 : ℝ) := calc
    _ ≤ 7*(212*x^(1/100 : ℝ))*(K*x^(49/25 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (cutoff_le hn) (by norm_num)
    _ = (1484*K)*(x^(1/100 : ℝ)*x^(49/25 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hp]; norm_num
  change (highMass (hs.G i) : ℝ) / x^2 ≤ 36 / a + 1484*K*(x^(197/100 : ℝ)/x^2)
  calc
    _ ≤ (36*x^2/a + 1484*K*x^(197/100 : ℝ))/x^2 :=
      div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl hcost)) (sq_nonneg x)
    _ = _ := by rw [add_div]; congr 1 <;> field_simp

/-- Both vanishing conclusions from reversal, before using the peak assumption. -/
theorem masses (hb : FluxBound) (hs : Hosts) (ht : Thin hs) (hc : Capped hs) :
    Tendsto (fun i ↦ (highMass (hs.G i) : ℝ) / (hs.n i : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ ((∑ q ∈ above (hs.G i) 4, low (hs.G i) q 3 : ℕ) : ℝ) / (hs.n i : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨K,hK,bound⟩ := scaled_flux hb hs ht hc
  have hH := high_vanish hs hK bound
  refine ⟨hH,?_⟩
  have hf := (power_over_square hs (r := 49/25) (by norm_num)).const_mul (3*K)
  apply squeeze_zero' (.of_forall fun _ ↦ by positivity) _ (by simpa only [mul_zero,add_zero] using hH.add hf)
  filter_upwards [bound] with i hi
  have hlo : ((∑ q ∈ above (hs.G i) 4, low (hs.G i) q 3 : ℕ) : ℝ) ≤
      (highMass (hs.G i) : ℝ) + flux (hs.G i) 3 := by exact_mod_cast high_low (hs.G i) 3
  have hfl := hi 3 (by decide)
  rw [Nat.cast_ofNat] at hfl
  exact (div_le_div_of_nonneg_right (hlo.trans (add_le_add le_rfl hfl)) (sq_nonneg (hs.n i : ℝ))).trans_eq
    (by rw [add_div]; ring)

end Erdos713Partial.Prism.PBD
