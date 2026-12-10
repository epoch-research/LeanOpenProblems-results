import FormalConjecturesUtil
/-! # The quadratic Jacobsthal sieve margin for non-minimal Euler densities
Use `x=log k`, `τ=Σ_{p∈P}1/p`, `V=∏_{p∈P}(1−1/p)` for the primes `p≤k log⁴ k`.
These elementary inequalities turn a depth-limited additive Rosser interval estimate
into a strict positive survivor margin under `V log k ≥ C log log k`.
-/
namespace Erdos970.Margin
noncomputable section
open Real

/-- Deliberately generous upper bound for `log ⌈k log⁴ k⌉` in the application. -/
def U (x : ℝ) := x + 5*log x
/-- Odd depth, so the last unconstrained branch still retains one Euler unit. -/
def R (x : ℝ) : ℕ := 2 * ⌈16*log x⌉₊ + 1
/-- Unnormalized level in Euler units. -/
def S (x V : ℝ) := (2*U x + log x) / (U x * V)

lemma R_odd (x : ℝ) : R x % 2 = 1 := by simp [R]

private lemma auxlog {x : ℝ} (hx : 64 ≤ x) : 1 ≤ log x :=
  (Real.le_log_iff_exp_le (by linarith)).mpr <| by linarith [Real.exp_one_lt_d9]

lemma R_lower {x : ℝ} : 32 * log x ≤ (R x : ℝ) := by
  unfold R; push_cast; linarith [Nat.le_ceil (16 * log x)]

lemma R_upper {x : ℝ} (hx : 64 ≤ x) : (R x : ℝ) ≤ 35*log x := by
  have ht := auxlog hx
  have hR := Nat.ceil_lt_add_one (a:=16 * log x) (by positivity)
  unfold R; push_cast; linarith

lemma U_pos {x : ℝ} (hx : 64 ≤ x) : 0 < U x := by dsimp [U]; linarith [auxlog hx]

/-- Inequality `2a(L)≤S` for `a=1/V`. -/
lemma S_ge {x V : ℝ} (hx : 64 ≤ x) (hV : 0 < V) : 2 * (1/V) ≤ S x V := by
  rw [S,le_div_iff₀ (mul_pos (U_pos hx) hV)]
  field_simp [hV.ne']; nlinarith [auxlog hx]

/-- The Rosser cutoff loses at most the reciprocal-fourth-power margin to
all prefixes of the terminal depth. -/
lemma depth_error {x τ : ℝ} (hx : 64 ≤ x) (hτ : 0 ≤ τ) (ht : τ ≤ log x) :
    τ^(R x+1) / ((R x+1).factorial : ℝ) ≤ 1/x^4 := by
  have hx0 : 0 < x := by linarith
  have hlog := auxlog hx
  let n := R x + 1
  have hn : 32 * log x ≤ (n:ℝ) := by dsimp [n]; push_cast; linarith [R_lower (x:=x)]
  have h2log : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h2 := mul_le_mul_of_nonneg_left h2log (Nat.cast_nonneg n)
  have hpart := Real.pow_div_factorial_le_exp (x:=2*τ) (mul_nonneg (by norm_num : (0:ℝ)≤2) hτ) n
  rw [mul_pow,mul_div_assoc] at hpart
  have h2p : 0 < (2:ℝ)^n := by positivity
  calc
    _ ≤ exp (2*τ) / 2^n := (le_div_iff₀ h2p).2 (by simpa only [mul_comm ((2:ℝ)^n)] using hpart)
    _ = exp (2*τ - ↑n*log 2) := by
      rw [Real.exp_sub,Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ exp (-(4 * log x)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg,show (4:ℝ) * log x = ↑(4:ℕ)*log x by norm_num,
      Real.exp_nat_mul,Real.exp_log hx0,one_div]

private lemma one_le_prod {x V B : ℝ} (hx : 64 ≤ x) (hB : 0 ≤ B)
    (hden : (36*B+24) * log x ≤ V*x) : 1 ≤ V*x := by
  nlinarith [auxlog hx,mul_nonneg hB (show 0≤log x by linarith [auxlog hx])]

/-- The raw `s>2` loss leaves enough main term. -/
lemma main_gain {x V B : ℝ} (hx : 64 ≤ x) (hV : 0<V) (hB : 0 ≤ B)
    (hden : (36*B+24) * log x ≤ V*x) : 1/(13 * x^2) ≤ V - 2/S x V := by
  have hx0 : 0 < x := by linarith
  have hlog := auxlog hx
  have hlu : log x ≤ x := Real.log_le_self hx0.le
  have hU := U_pos hx
  have hT : 0 < 2*U x + log x := by linarith
  have he : V - 2/S x V = V * log x / (2*U x + log x) := by unfold S; field_simp; ring
  rw [he, div_le_div_iff₀ (show 0 < 13*x^2 by positivity) hT]
  have hVx := one_le_prod hx hB hden
  have hVxt : 1 ≤ V*x*log x := one_le_mul_of_one_le_of_one_le hVx hlog
  have hh := mul_le_mul_of_nonneg_left hVxt hx0.le
  dsimp [U]; nlinarith

/-- The spare unit in the support budget saves a power of `log k`, even when
the smallest prime is 2. -/
lemma leaves_error {x V B : ℝ} (hx : 64 ≤ x) (hV : 0<V) (hB : 0 ≤ B)
    (hden : (36*B+24) * log x ≤ V*x) :
    exp ((U x * V)*(S x V - 1) + B*R x) ≤ exp (2*x) / x^4 := by
  have hx0 : 0 < x := by linarith
  have ht := auxlog hx
  have hUV : 0 < U x * V := mul_pos (U_pos hx) hV
  have hS : U x * V * S x V = 2*U x + log x := by unfold S; field_simp [(U_pos hx).ne',hV.ne']
  have hBR := mul_le_mul_of_nonneg_left (R_upper hx) hB
  rw [show exp (2*x)/x^4 = exp (2*x - (4:ℕ)*log x) by
    rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log hx0]]
  apply Real.exp_le_exp.mpr
  rw [mul_sub,hS]
  dsimp only [U]
  push_cast
  nlinarith [mul_nonneg hV.le (show 0≤log x by linarith),
    mul_nonneg hB (show 0≤log x by linarith)]

private lemma fourth_pow_le_exp {x : ℝ} (hx : 64 ≤ x) : x^4 ≤ exp x := by
  have he := Real.pow_div_factorial_le_exp (x:=x) (by linarith) 8
  norm_num at he
  have hx2 : 64^2 ≤ x^2 := by gcongr
  have hx4 : 64^2 * 64^2 ≤ x^2*x^2 := mul_le_mul hx2 hx2 (by norm_num) (sq_nonneg x)
  nlinarith [mul_nonneg (show 0≤x^4 by positivity) (show 0≤x^4 - 40320 by nlinarith)]

/-- Ready-to-use strictly positive quantitative margin, including a allowance for
`k` primes beyond `k(log k)^4`, each costing at most `H/p+1`.
Set `H=exp(2x), k=exp(x), x=log k`; substitute `W≤2/S` in `depthCut_interval`. -/
theorem density_margin {x V B τ : ℝ} (hx : 64 ≤ x) (hV : 0<V) (hB : 0 ≤ B)
    (hden : (36*B+24) * log x ≤ V*x) (hτ : 0≤τ) (ht : τ≤log x) :
    exp (2*x) / x^4 + exp x < exp (2*x)*(V - 2/S x V - τ^(R x + 1)/(R x+1).factorial) -
      (exp ((U x * V)*(S x V - 1) + B*R x)+1) := by
  have hx0 : 0 < x := by linarith
  have hH : 0 < exp (2*x) := Real.exp_pos _
  have h1 := mul_le_mul_of_nonneg_left (main_gain hx hV hB hden) hH.le
  have h2 := mul_le_mul_of_nonneg_left (depth_error hx hτ ht) hH.le
  have h3 := leaves_error hx hV hB hden
  have h4 : exp x ≤ exp (2*x) / x^4 := by
    rw [le_div_iff₀ (pow_pos hx0 _),two_mul,Real.exp_add]
    gcongr; exact fourth_pow_le_exp hx
  have h5 : 1 ≤ exp x := Real.one_le_exp hx0.le
  have h6 : 6/x^4 < 1/(13*x^2) := by
    rw [div_lt_div_iff₀ (pow_pos hx0 _) (show 0 < 13*x^2 by positivity)]
    nlinarith [mul_pos (sq_pos_of_pos hx0) (show 0 < x^2 - 78 by nlinarith [sq_nonneg (x-64)])]
  have h7 := mul_lt_mul_of_pos_left h6 hH
  rw [mul_sub]
  rw [show exp (2*x)*(1/x^4) = exp (2*x)/x^4 by ring] at h2
  rw [show exp (2*x)*(6/x^4) = 6*(exp (2*x)/x^4) by ring] at h7
  linarith only [h1,h2,h3,h4,h5,h7, div_pos hH (pow_pos hx0 4)]

end
end Erdos970.Margin
