import Submission.D713DeckDefs

/-! Collect all asymptotic slack into an integer scale. The combinatorial proof
below this interface uses only natural-number inequalities. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Filter Finset
open scoped Classical Topology
noncomputable section

set_option exponentiation.threshold 512 in
theorem scale (c C θ B₀ : ℝ) (hc : 0<c) (hθ : 0<θ) (hB : 0<B₀) (F m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, m ≤ t ∧ 0<n ∧ n ≤ t^256 ∧ (n:ℝ)^(1/256:ℝ) ≤ t ∧
      (4*t^382:ℕ) ≤ c*(n:ℝ)^(3/2:ℝ) ∧ C*Real.sqrt n ≤ (t^129:ℕ) ∧
      F*⌈B₀*(n:ℝ)^(1+Route.gamma)⌉₊ ≤ t^259 ∧ 1 ≤ θ*(c*Real.sqrt n) := by
  let r (n : ℕ) := (n:ℝ)^(1/256:ℝ)
  have lim : Tendsto r atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop (m:ℝ),lim.eventually_ge_atTop (1:ℝ),lim.eventually_ge_atTop (4*2^382/c),
    lim.eventually_ge_atTop C,lim.eventually_ge_atTop (F*(B₀+1):ℝ),lim.eventually_ge_atTop (1/(θ*c)),eventually_gt_atTop (0:ℕ)] with n hm h₁ hlow hcap hweak hfib hn
  let t := ⌈r n⌉₊
  have rt : r n ≤ t := Nat.le_ceil _
  have rt' : (t:ℝ) ≤ 2*r n := by linarith only [Nat.ceil_lt_add_one (by linarith only [h₁] : 0 ≤ r n),h₁]
  have hn' := (Nat.cast_pos (α := ℝ)).mpr hn
  have power (k : ℕ) : r n ^ k = (n:ℝ)^((1/256:ℝ)*k) := (Real.rpow_mul_natCast hn'.le _ _).symm
  have sqrt_eq : Real.sqrt n = r n^128 := by rw [Real.sqrt_eq_rpow,power]; norm_num
  have low_eq : (n:ℝ)^(3/2:ℝ) = r n^384 := by rw [power]; norm_num
  have weak_eq : (n:ℝ)^(1+Route.gamma) ≤ r n^257 := by rw [power]; apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn); norm_num [Route.gamma]
  refine ⟨t,by exact_mod_cast hm.trans rt,hn,?_,rt,?_,?_,?_,?_⟩
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ r n) rt 256; rw [power] at h; norm_num at h; exact_mod_cast h
  · have h := pow_le_pow_left₀ (by positivity : 0 ≤ (t:ℝ)) rt' 382
    rw [mul_pow] at h; have hb := (div_le_iff₀ hc).mp hlow
    rw [low_eq]; push_cast; calc
      4*(t:ℝ)^382 ≤ (4*2^382)*(r n)^382 := by linarith only [h]
      _ ≤ (r n*c)*r n^382 := by gcongr
      _ = c*r n^383 := by rw [pow_succ (r n) 382]; ring
      _ ≤ c*r n^384 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) hc.le
  · push_cast; rw [sqrt_eq,pow_succ (t:ℝ) 128,mul_comm ((t:ℝ)^128)]; exact mul_le_mul (hcap.trans rt) (pow_le_pow_left₀ (by positivity) rt _) (by positivity) (by positivity)
  · have wp : (1:ℝ) ≤ r n^257 := one_le_pow₀ h₁
    have ceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ B₀*(n:ℝ)^(1+Route.gamma))).le
    have le : (F:ℝ)*⌈B₀*(n:ℝ)^(1+Route.gamma)⌉₊ ≤ (t:ℝ)^259 := calc
      _ ≤ F*((B₀+1)*r n^257) := by gcongr; nlinarith only [ceil,mul_le_mul_of_nonneg_left weak_eq hB.le,wp]
      _ ≤ (t:ℝ)*(t:ℝ)^257 := by rw [← mul_assoc]; gcongr; exact hweak.trans rt
      _ ≤ _ := by rw [mul_comm,← pow_succ]; exact pow_le_pow_right₀ (h₁.trans rt) (by decide)
    exact_mod_cast le
  · rw [sqrt_eq,← mul_assoc,mul_comm]; apply (div_le_iff₀ (mul_pos hθ hc)).mp
    exact hfib.trans (by simpa using pow_le_pow_right₀ h₁ (by decide : 1 ≤ 128))
end
end D713.Pack.Light
