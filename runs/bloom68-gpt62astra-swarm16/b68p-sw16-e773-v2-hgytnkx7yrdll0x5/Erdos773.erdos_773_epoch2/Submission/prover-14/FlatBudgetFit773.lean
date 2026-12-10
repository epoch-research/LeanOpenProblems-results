import Submission.MatchBudgetLaw773

/-! # Quantitative fit for the physical window and all three tail estimates

The exceptional-row gcd cutoff is chosen *after* the CRT threshold. It only
needs to dominate a polynomial in subpower quantities: thus it simultaneously
fits in the fourth/square-root sieve ranges. No positive lower density on a
subset conditioned by this cutoff is needed.
-/
namespace Erdos773.FlatBudgetFit
open Filter MatchBudgetLaw
noncomputable section

/-- If `c,h` are the (unconditional) good and bad fourth-moment budgets, a
polynomially large bad-row cutoff removes the entire inverse threshold cost. -/
theorem tail {K r A c h B x : ℝ} (_hK : 1≤K) (hr : 1≤r) (hA : 1≤A) (hc : c≤A^4)
    (hB : 0<B) (hfit : h*(20*K^2)^4*r^1200 ≤ B)
    (hsum : x^4 ≤ c*(1/r^160)^4 + h/B * (20*K^2/(1/r^160))^4) :
    x ≤ A*(1/r^160 + 1/r^140) := by
  have hA0 : 0<A := by linarith
  have hr0 : 0<r := by linarith
  have hm : h/B * (20*K^2/(1/r^160))^4 ≤ (1/r^140)^4 := by
    field_simp
    nlinarith only [hfit]
  have hm' := hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) hm)
  have ha : 1≤A^4 := one_le_pow₀ hA
  have hf : x^4 ≤ (A*(1/r^160+1/r^140))^4 := by
    rw [mul_pow]
    apply hm'.trans
    calc A^4*(1/r^160)^4 + (1/r^140)^4 ≤ A^4*((1/r^160)^4+(1/r^140)^4) := by
           rw [mul_add]; exact add_le_add_right (le_mul_of_one_le_left (by positivity) ha) _
         _ ≤ _ := by gcongr; exact pow_add_pow_le (by positivity) (by positivity) (by decide)
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hf

/-- Small parameters at the canonical heights cost at most one power of the
short scale, even on arbitrary subsequences; no rate of divergence needed. -/
theorem eventually_le_M {M : ℕ → ℕ} {x : ℕ → ℝ} (hx : Slow (fun k => M k^1000) x) :
    ∀ᶠ k in atTop, x k ≤ (M k:ℝ) := by
  filter_upwards [hx.2 (1/1000) (by norm_num)] with k hk
  simpa only [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
    show (1000:ℝ)*(1/1000)=1 by norm_num, Real.rpow_one] using hk

/-- `N^η` beats the exact logarithmic window loss recorded in the physical
kernel argument. -/
theorem slow_log {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Slow N (fun k => Real.log (10*(N k:ℝ))) := by
  have hnr : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have he := (Real.tendsto_log_atTop.comp hnr).eventually_ge_atTop 1
  have h10 : (0:ℝ)<10 := by norm_num
  constructor
  · filter_upwards [hnr.eventually_gt_atTop 0,he] with k hk hi
    exact hi.trans (Real.log_le_log hk (by linarith))
  · intro ε hε
    have hsmall := (isLittleO_log_rpow_atTop hε).bound (show 0<(1/2:ℝ) by norm_num)
    filter_upwards [hnr.eventually hsmall,hnr.eventually_ge_atTop 10] with k hk hkn
    have hpos : (0:ℝ)<N k := h10.trans_le hkn
    have he := Real.log_le_log h10 hkn
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at hk
    rw [Real.log_mul h10.ne' hpos.ne']; linarith

abbrev N (M : ℕ→ℕ) : ℕ→ℕ := fun k => M k^1000
abbrev W (n : ℕ) := 810000 * Real.log (10*(n:ℝ))^4

def invRho (n : ℕ) (d : ℝ) := 2*W n*d^2
def envelope (K Cg : ℝ) := max ((27*K^4)^3) Cg
def branchBudget (A P : ℝ) := 10*A*P
def badCut (K Cb r : ℝ) := ⌈Cb*(20*K^2)^4*r^1200⌉₊

/-- Algebra of the actual first moment, with `d` the reciprocal row hit
after the genuine-to-unmasked cut. -/
theorem window_fit {n H : ℕ} {δ d : ℝ} (hd : 1≤d) (hw : 1≤W n)
    (hδ : 1/d ≤ δ) (hH : 25*invRho n d ≤ H) :
    1/invRho n d ≤ δ^2/W n - 25/H := by
  have hd0 : 0<d := by linarith
  have hw0 : 0<W n := by linarith
  have hp : 0 < invRho n d := by dsimp [invRho]; positivity
  have hH' : (0:ℝ)<H := lt_of_lt_of_le (by positivity : 0<25*invRho n d) hH
  have hz : 25/(H:ℝ) ≤ 1/invRho n d := (div_le_div_iff₀ hH' hp).mpr (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity : 0≤1/d) hδ 2
  have hs : 2/invRho n d ≤ δ^2/W n := by
    calc 2/invRho n d = (1/d)^2/W n := by unfold invRho; field_simp
         _ ≤ _ := div_le_div_of_nonneg_right hsq hw0.le
  linarith only [hz,hs,show 2/invRho n d = 1/invRho n d + 1/invRho n d by ring]

/-- A single choice of subpower budgets. The output gives all eventual scalar
room for the flat-count lower bound and the good/bad decomposition of the
squared tails, independent of the three actual tensor words. -/
theorem scales {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) {K Cg Cb d : ℕ → ℝ}
    (hK : Slow (N M) K) (hg : Slow (N M) Cg) (hb : Slow (N M) Cb) (hd : Slow (N M) d) :
    let P := fun k => invRho (N M k) (d k); let A := fun k => envelope (K k) (Cg k)
    let r := fun k => branchBudget (A k) (P k); let B := fun k => badCut (K k) (Cb k) (r k)
    Slow (N M) P ∧ Slow (N M) A ∧ Slow (N M) r ∧ CheapNat (N M) B ∧
    ∀ᶠ k in atTop, 1≤W (N M k) ∧ 1≤P k ∧ 1≤A k ∧ 1≤r k ∧
      25*P k ≤ ((M k:ℝ)^998) ∧ 10*A k ≤ r k*(1/P k) ∧
      (27*(K k)^4)^3 ≤ A k ∧ Cg k ≤ (A k)^4 ∧
      0<B k ∧ B k^4 ≤ M k ∧ B k^2 ≤ M k ∧ Cb k*(20*(K k)^2)^4*(r k)^1200 ≤ B k := by
  dsimp only
  let P := fun k => invRho (N M k) (d k); let A := fun k => envelope (K k) (Cg k)
  let r := fun k => branchBudget (A k) (P k); let B := fun k => badCut (K k) (Cb k) (r k)
  have hN : Tendsto (N M) atTop atTop := (tendsto_pow_atTop (by decide : 1000≠0)).comp hm
  have c (v : ℝ) (hv : 1≤v) := Slow.const hN hv
  have hW : Slow (N M) (fun k => W (N M k)) := (c 810000 (by norm_num)).mul ((slow_log hN).pow 4)
  have hP : Slow (N M) P := ((c 2 (by norm_num)).mul hW).mul (hd.pow 2)
  have hA : Slow (N M) A := (((c 27 (by norm_num)).mul (hK.pow 4)).pow 3).max hg
  have hr : Slow (N M) r := ((c 10 (by norm_num)).mul hA).mul hP
  have hB : CheapNat (N M) B := cheap_ceil hN
    ((hb.mul (((c 20 (by norm_num)).mul (hK.pow 2)).pow 4)).mul (hr.pow 1200))
  refine ⟨hP,hA,hr,hB,?_⟩
  have hlarge := eventually_le_M ((c 25 (by norm_num)).mul hP)
  filter_upwards [hW.1,hP.1,hA.1,hr.1,hB.pos,hlarge,eventually_le_M (hB.pow 4),
    eventually_le_M (hB.pow 2),hm.eventually_gt_atTop 0] with k hWk hp ha hr' hBk hx h4 h2 hm'
  change 1≤_ ∧ 1≤P k ∧ 1≤A k ∧ 1≤r k ∧ 25*P k≤_ ∧ 10*A k≤r k*(1/P k) ∧ _ ∧ _ ∧ 0<B k ∧ _ ∧ _ ∧ _
  refine ⟨hWk,hp,ha,hr',hx.trans ?_,?_,le_max_left _ _,?_,by exact_mod_cast hBk,
    by exact_mod_cast h4,by exact_mod_cast h2,Nat.le_ceil _⟩
  · simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast hm' : 1 ≤ (M k:ℝ)) (show 1 ≤ 998 by decide)
  · have hP0 : P k ≠ 0 := (zero_lt_one.trans_le hp).ne'
    change 10*A k ≤ 10*A k*P k*(1/P k); rw [one_div, mul_inv_cancel_right₀ hP0]
  · apply (le_max_right _ _).trans
    change A k ≤ A k^4
    simpa only [pow_one] using pow_le_pow_right₀ ha (show 1 ≤ 4 by decide)

end
end Erdos773.FlatBudgetFit
