import FormalConjecturesUtil

/-! Rotation correction for thin antipodal configurations. -/
open Filter Set Real
open scoped Topology

namespace Erdos97.RotFix

private noncomputable def gap (a b ε u : ℝ) : ℝ :=
  a+b + ε^2*(a+b)^2/16 - (1+ε^2*a/4)*(1+ε^2*b/4)*u^2*(sinc (ε*u/2))^2

/-- An arbitrarily small rescaled angular correction realizes the exact prescribed chord. -/
theorem nearby (a b d K : ℝ) (hd : 0 < d) (hs : a+b=d^2) (hK : 0<K) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ δ:ℝ, |δ|<K*ε ∧
     (1+ε^2*a/4)^2+(1+ε^2*b/4)^2+2*(1+ε^2*a/4)*(1+ε^2*b/4)*cos (ε*d+δ)=4 := by
  let c : ℝ := min K d / 2
  have hc : 0<c := by dsimp [c]; positivity
  have hcd : c < d := by dsimp [c]; linarith [min_le_right K d]
  have hcK : c < K := by dsimp [c]; linarith [min_le_left K d]
  have lo : 0 < gap a b 0 (d-c) := by
    simp only [gap, zero_pow (by decide : 2 ≠ 0),zero_mul, zero_div, add_zero, sinc_zero, one_pow, mul_one, one_mul]
    nlinarith [mul_pos hc (show 0<2*d-c by linarith)]
  have hi : gap a b 0 (d+c)<0 := by
    simp only [gap, zero_pow (by decide : 2 ≠ 0),zero_mul, zero_div, add_zero, sinc_zero, one_pow, mul_one, one_mul]
    nlinarith [mul_pos hc (show 0<2*d+c by linarith)]
  have cont (u : ℝ) : Continuous (fun ε => gap a b ε u) := by unfold gap; fun_prop
  have h1 : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < gap a b ε (d-c) :=
    continuousAt_const.eventually_lt (cont _).continuousAt lo
  have h2 : ∀ᶠ ε in 𝓝 (0:ℝ), gap a b ε (d+c)<0 :=
    (cont _).continuousAt.eventually_lt continuousAt_const hi
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,hh] with ε h1 h2 he
  have hu : Continuous (gap a b ε) := by unfold gap; fun_prop
  obtain ⟨u,hu',heq⟩ := intermediate_value_Icc' (f:=gap a b ε) (show d-c≤d+c by linarith)
    hu.continuousOn (show 0∈Icc (gap a b ε (d+c)) (gap a b ε (d-c)) from ⟨h2.le,h1.le⟩)
  refine ⟨ε*(u-d), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos he, mul_comm K ε]; apply mul_lt_mul_of_pos_left _ he
    apply abs_lt.mpr; obtain ⟨h3,h4⟩ := hu'; constructor <;> linarith
  · have hc' : cos (ε*d + ε*(u-d)) = 1-2*((ε*u/2)*sinc (ε*u/2))^2 := by
      have hsc (x:ℝ) : x*sinc x=sin x := by
        by_cases hx : x=0
        · simp [hx]
        · rw [sinc_of_ne_zero hx]; field_simp
      rw [hsc,show ε*d + ε*(u-d) = 2*(ε*u/2) by ring,cos_two_mul]
      linarith [sin_sq_add_cos_sq (ε*u/2)]
    rw [hc']; unfold gap at heq; linear_combination ε^2*heq

end Erdos97.RotFix
