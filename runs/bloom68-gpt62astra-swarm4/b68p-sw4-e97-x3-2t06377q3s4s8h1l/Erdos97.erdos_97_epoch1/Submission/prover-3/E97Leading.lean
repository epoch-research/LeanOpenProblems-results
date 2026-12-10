import Submission.E97Weights
import Submission.E97SameMask
import Submission.E97PairDefs

/-! # Strict supporting slopes within each cardinality layer -/

namespace E97
noncomputable section
open Filter
open scoped Topology

variable {J E : Type} [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E]

def leadT (cfg : ConfigData J E) (Y : ℝ) (s : J → ℝ) (i : E) : ℝ :=
  ∑ b ∈ cfg.sel i, pairTLim Y (s b.1) b.2

def leadQ (cfg : ConfigData J E) (Y : ℝ) (s : J → ℝ) (i : E) : ℝ :=
  ∑ b ∈ cfg.sel i, (pairTLim Y (s b.1) b.2)^2

private theorem lpos (Y : ℝ) : 0 < pairLam Y := by unfold pairLam pairM; positivity

private theorem llim : Tendsto pairLam atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (max (1:ℝ) b)] with Y hY
  have h1 := (le_max_left (1:ℝ) b).trans hY
  have h2 := (le_max_right (1:ℝ) b).trans hY
  change b ≤ 2*(Y^2+1/4)+1
  nlinarith [mul_nonneg (by linarith : 0 ≤ Y) (by linarith : 0 ≤ Y-1)]

private theorem ml : Tendsto pairMu atTop (𝓝 1) := by
  change Tendsto (fun Y => 1 - 2*pairLam Y) _ _
  simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (llim.const_mul 2)

private theorem mag_nonneg {s : ℝ} (hs : 0 < s ∧ s < 1) (Y : ℝ) :
    0 ≤ 1 - (1-3*pairLam Y/2)*s^2 := by
  nlinarith [mul_pos (sub_pos.mpr hs.2) (show 0 < 1+s by linarith [hs.1]),
    mul_nonneg (lpos Y).le (sq_nonneg s)]

private theorem scaled_t {s : ℝ} (_hs : 0 < s ∧ s < 1) (b : Bool) :
    Tendsto (fun Y => Real.sqrt (pairLam Y) * pairTLim Y s b) atTop
      (𝓝 (if b then Real.sqrt ((1-s^2)/2) else -Real.sqrt ((1-s^2)/2))) := by
  have hz : Tendsto (fun Y => Real.sqrt (pairLam Y)) atTop (𝓝 0) := by simpa using llim.sqrt
  have htr : Tendsto (fun Y => (1 - (1-3*pairLam Y/2)*s^2)/2) atTop (𝓝 ((1-s^2)/2)) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (((tendsto_const_nhds (x := (1:ℝ))).sub ((llim.const_mul 3).div_const 2)).mul_const (s^2))
    convert h.div_const 2 using 1; norm_num
  have hmul (Y : ℝ) : Real.sqrt (pairLam Y) *
      Real.sqrt ((1-(1-3*pairLam Y/2)*s^2)/(2*pairLam Y)) =
      Real.sqrt ((1-(1-3*pairLam Y/2)*s^2)/2) := by
    rw [← Real.sqrt_mul (lpos Y).le]
    congr 1
    field_simp [ne_of_gt (lpos Y)]
  have hx : Tendsto (fun Y => Real.sqrt (pairLam Y)*pairX Y s) atTop (𝓝 (Real.sqrt ((1-s^2)/2))) := by
    simpa only [pairX, mul_add, hmul, zero_mul, zero_add] using (hz.mul_const (s/2)).add htr.sqrt
  cases b
  · simpa [pairTLim, mul_sub] using (hz.mul_const s).sub hx
  · simpa [pairTLim] using hx

private theorem pairSq (Y s : ℝ) (hs : 0 < s ∧ s < 1) :
    pairLam Y * ((pairTLim Y s false)^2 + (pairTLim Y s true)^2) = 1 - pairMu Y * s^2 := by
  simp only [pairTLim, Bool.false_eq_true, if_false, if_true, pairX, pairMu]
  have hv := Real.sq_sqrt (div_nonneg (mag_nonneg hs Y) (show 0 ≤ 2*pairLam Y by positivity [lpos Y]))
  have hv' := (eq_div_iff (show (2*pairLam Y) ≠ 0 by positivity [lpos Y])).mp hv
  nlinarith only [hv']

private theorem sz (Y s : ℝ) : pairTLim Y s false + pairTLim Y s true = s := by simp [pairTLim]

private def slope (cfg : ConfigData J E) (s : J → ℝ) (Y : ℝ) (i : E) :=
  2 * leadT cfg Y s i - 2 * pairMu Y * s (cfg.var i)

private theorem same (cfg : ConfigData J E) {s : J → ℝ} (hs : ∀ k, 0 < s k ∧ s k < 1)
    (hin : Function.Injective s) {i j : E} (hij : i ≠ j) (hl : cfg.lev i = cfg.lev j)
    (he : sgn (cfg.sel i) = sgn (cfg.sel j)) (Y : ℝ) :
    slope cfg s Y i * (leadT cfg Y s j - leadT cfg Y s i) <
    (leadT cfg Y s j)^2 + pairLam Y * leadQ cfg Y s j -
    ((leadT cfg Y s i)^2 + pairLam Y * leadQ cfg Y s i) := by
  have ht := sum_diff_same cfg hl he (fun b => pairTLim Y (s b.1) b.2)
  change leadT cfg Y s j - leadT cfg Y s i = _ at ht
  simp only [sz] at ht
  have hq := sum_diff_same cfg hl he (fun b => (pairTLim Y (s b.1) b.2)^2)
  change leadQ cfg Y s j - leadQ cfg Y s i = _ at hq
  have hq' := congrArg (fun v => pairLam Y * v) hq
  simp only [mul_sub, pairSq Y _ (hs _)] at hq'
  have hv : s (cfg.var j) ≠ s (cfg.var i) := fun e => var_ne_of_ne cfg hl he hij (hin e.symm)
  have hpos := mul_pos (show 0 < 1 - pairMu Y by unfold pairMu; linarith [lpos Y]) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))
  unfold slope
  rw [show leadT cfg Y s j = leadT cfg Y s i + (s (cfg.var j) - s (cfg.var i)) by linarith [ht]]
  linarith only [hpos,hq']

private def wt (s : J → ℝ) (b : J × Bool) : ℝ :=
  if b.2 then Real.sqrt ((1-(s b.1)^2)/2) else -Real.sqrt ((1-(s b.1)^2)/2)

private theorem tlim (cfg : ConfigData J E) (s : J → ℝ) (hs : ∀ k, 0 < s k ∧ s k < 1) (i : E) :
    Tendsto (fun Y => Real.sqrt (pairLam Y) * leadT cfg Y s i) atTop
      (𝓝 (∑ b ∈ cfg.sel i, wt s b)) := by
  simp only [leadT, Finset.mul_sum]
  exact tendsto_finsetSum _ fun b hb => scaled_t (hs b.1) b.2

private theorem qlim (cfg : ConfigData J E) (s : J → ℝ) (hs : ∀ k, 0 < s k ∧ s k < 1) (i : E) :
    Tendsto (fun Y => pairLam Y * leadQ cfg Y s i) atTop
      (𝓝 (∑ b ∈ cfg.sel i, (wt s b)^2)) := by
  simp only [leadQ, Finset.mul_sum]
  apply tendsto_finsetSum
  intro b _
  convert (scaled_t (hs b.1) b.2).pow 2 using 1
  · funext Y
    simp only [mul_pow, Real.sq_sqrt (lpos Y).le]
  · rfl

/-- Select parameters giving strict supporting lines in all three limiting layers. -/
theorem exists_leading (cfg : ConfigData J E) :
    ∃ (Y : ℝ) (s : J → ℝ) (m : E → ℝ), 1 < Y ∧ (∀ k, 0 < s k ∧ s k < 1) ∧
      ∀ i j, cfg.lev i = cfg.lev j → i ≠ j →
        m i * (leadT cfg Y s j - leadT cfg Y s i) <
          (leadT cfg Y s j)^2 + pairLam Y * leadQ cfg Y s j -
          ((leadT cfg Y s i)^2 + pairLam Y * leadQ cfg Y s i) := by
  classical
  obtain ⟨s, hs, hin, hsg⟩ := exists_weights J
  let T := fun Y i => leadT cfg Y s i
  let Q := fun Y i => leadQ cfg Y s i
  let B := fun i => ∑ b ∈ cfg.sel i, wt s b
  have hl (i j : E) : ∀ᶠ Y in atTop, cfg.lev i = cfg.lev j → i ≠ j →
      slope cfg s Y i * (T Y j - T Y i) < (T Y j)^2 + pairLam Y * Q Y j -
      ((T Y i)^2 + pairLam Y * Q Y i) := by
    by_cases hlv : cfg.lev i = cfg.lev j
    · by_cases hij : i = j
      · simp [hij]
      · by_cases he : sgn (cfg.sel i) = sgn (cfg.sel j)
        · exact Eventually.of_forall fun Y _ _ => same cfg hs hin hij hlv he Y
        have hB : B j ≠ B i := by
          have hB' (k : E) : B k = ∑ a, (sgn (cfg.sel k) a : ℝ)*Real.sqrt ((1-(s a)^2)/2) :=
            signed_sum_mask (cfg.sel k) (fun a => Real.sqrt ((1-(s a)^2)/2))
          rw [hB',hB']
          exact (hsg _ _ he).symm
        have h0 : Tendsto (fun Y => Real.sqrt (pairLam Y)) atTop (𝓝 0) := by simpa using llim.sqrt
        have h1 : Tendsto (fun Y => Real.sqrt (pairLam Y) * (T Y j - T Y i)) atTop (𝓝 (B j-B i)) := by
          simpa only [mul_sub] using (tlim cfg s hs j).sub (tlim cfg s hs i)
        have h2 : Tendsto (fun Y => pairLam Y * Q Y j - pairLam Y * Q Y i) atTop
            (𝓝 ((∑ b ∈ cfg.sel j, (wt s b)^2) - ∑ b ∈ cfg.sel i, (wt s b)^2)) :=
          (qlim cfg s hs j).sub (qlim cfg s hs i)
        have h3 := ((h1.pow 2).add (((((ml.const_mul 2).mul_const (s (cfg.var i))).mul h0)).mul h1)).add (llim.mul h2)
        simp only [mul_zero, zero_mul, add_zero] at h3
        filter_upwards [h3.eventually_const_lt (sq_pos_of_ne_zero (sub_ne_zero.mpr hB))] with Y hY
        intro _ _
        have heq : (Real.sqrt (pairLam Y) * (T Y j - T Y i))^2 +
            2 * pairMu Y * s (cfg.var i) * Real.sqrt (pairLam Y) *
              (Real.sqrt (pairLam Y) * (T Y j - T Y i)) +
            pairLam Y * (pairLam Y * Q Y j - pairLam Y * Q Y i) =
            pairLam Y * ((T Y j)^2 + pairLam Y * Q Y j - ((T Y i)^2 + pairLam Y * Q Y i) -
              slope cfg s Y i * (T Y j - T Y i)) := by
          unfold slope
          change _ = pairLam Y * (_ - (2 * T Y i - 2*pairMu Y*s (cfg.var i))*_)
          linear_combination ((T Y j-T Y i)^2 + 2*pairMu Y*s (cfg.var i)*(T Y j-T Y i)) * Real.sq_sqrt (lpos Y).le
        exact sub_pos.mp ((mul_pos_iff_of_pos_left (lpos Y)).mp (heq ▸ hY))
    · exact Eventually.of_forall fun _ h => (hlv h).elim
  obtain ⟨Y, hY, h⟩ := ((eventually_gt_atTop (1:ℝ)).and (eventually_all.mpr fun i => eventually_all.mpr (hl i))).exists
  exact ⟨Y, s, slope cfg s Y, hY, hs, h⟩

end
end E97
