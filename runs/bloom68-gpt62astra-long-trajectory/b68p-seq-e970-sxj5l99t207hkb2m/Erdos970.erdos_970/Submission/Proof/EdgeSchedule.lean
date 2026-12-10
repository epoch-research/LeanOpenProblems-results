import Submission.Proof.EdgeEnvelope

/-! # Choosing one envelope for an entire descent

At root log-length `L` we use the rates `(1+L)*L/h³ + 1/h` and `h+1`
in the primary and secondary units. A factor `V⁵` pays for the weight at
*every* node, and `V²` pays for the crude bound below log-length `12*h`.
No rate or width is reset when the length decreases.
-/

namespace Erdos970.Research.Brun.Edge
open Filter Real
noncomputable section
namespace Schedule

/-- The absolute coefficient pays for either the bottom or the `1/200` active budget. -/
def cost : ℝ := 109 * crudeGapConst + 200 * (2 + Parity.massBudget + exitSumConst)

theorem cost_pos : 0 < cost := by
  unfold cost
  positivity [crudeGapConst_pos, Parity.massBudget_pos, exitSumConst_pos]

/-- Worst primary rate for lengths with `log T ≤ L`. -/
def rate (L h : ℝ) : ℝ := (1 + L) * L / h^3 + 1/h

def primaryCoeff (L V h : ℝ) : ℝ := cost * V^7 * rate L h

def secondaryCoeff (V h : ℝ) : ℝ := cost * V^7 * (h + 1)

private theorem rate_nonneg {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) : 0 ≤ rate L h := by
  unfold rate
  positivity

private theorem one_le_b : 1 ≤ b := by norm_num [b]

/-- Pay the inverse weight uniformly, without assuming the node parameter is fixed. -/
private theorem weight_floor {V s : ℝ} (hb : b ≤ V) (hs : s ≤ V) : 1 ≤ V^5 * wt s := by
  have hV := zero_le_one.trans (one_le_b.trans hb)
  have hm := (zero_lt_one.trans_le one_le_b).trans_le (le_max_left b s)
  rw [wt, ← mul_pow, ← mul_div_assoc]
  exact one_le_pow₀ ((one_le_div hm).mpr ((max_le hb hs).trans (le_mul_of_one_le_right hV one_le_b)))

private theorem units_nonneg {T : ℝ} (ht : 2 ≤ T) : 0 ≤ primaryUnit T ∧ 0 ≤ secondaryUnit T := by
  have hT := zero_lt_one.trans (one_lt_two.trans_le ht)
  exact ⟨div_nonneg hT.le (log_pos (one_lt_two.trans_le ht)).le, div_nonneg hT.le (sq_nonneg _)⟩

/-- A common lower bound on the weighted allowance. All subsequent node bounds
use the small, unweighted allowance on the left. -/
private theorem weighted {L V h T s : ℝ} (hL : 0 ≤ L) (hh : 1 ≤ h) (ht : 2 ≤ T)
    (hb : b ≤ V) (hs : s ≤ V) :
    cost * V^2 * allowance (rate L h) (h+1) T ≤
      allowance (primaryCoeff L V h) (secondaryCoeff V h) T * wt s := by
  obtain ⟨hg, hf⟩ := units_nonneg ht
  have hr := rate_nonneg hL (zero_le_one.trans hh)
  have hu : 0 ≤ allowance (rate L h) (h+1) T := by unfold allowance; positivity
  calc
    _ ≤ (cost * V^2 * allowance (rate L h) (h+1) T) * (V^5 * wt s) :=
      le_mul_of_one_le_right (by positivity [cost_pos]) (weight_floor hb hs)
    _ = _ := by unfold allowance primaryCoeff secondaryCoeff; ring

/-- The mass-calibration term can always be charged at the *root* primary rate. -/
private theorem mass_term {L h T : ℝ} (ht : 2 ≤ T) (hL : log T ≤ L) (hh : 0 < h) :
    (1 + log T) * T / h^3 ≤ rate L h * primaryUnit T := by
  have hl := log_pos (one_lt_two.trans_le ht)
  calc
    _ = ((1+log T)*log T/h^3) * primaryUnit T := by
      unfold primaryUnit; field_simp
    _ ≤ rate L h * primaryUnit T := by
      apply mul_le_mul_of_nonneg_right _ (units_nonneg ht).1
      apply le_trans _ (le_add_of_nonneg_right (one_div_pos.mpr hh).le)
      exact div_le_div_of_nonneg_right (mul_le_mul (add_le_add_right hL 1) hL hl.le (by linarith))
        (pow_nonneg hh.le 3)

private theorem log_factor {T X : ℝ} (ht : 2 ≤ T) (htX : T ≤ X) :
    256 * log (max 2 (log T)) ≤ 256 * log (max 2 (log X)) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact log_le_log ((by norm_num : (0:ℝ) < 2).trans_le (le_max_left ..))
    (max_le_max_left 2 (log_le_log (by linarith) htX))

/-- Below `12*h` trade the crude primary cost for at most `12*h` secondary units. -/
private theorem bottom_bound {T X V h s : ℝ} (ht : 2 ≤ T) (htX : T ≤ X) (hs : 2 ≤ s)
    (hsV : s ≤ V) (hb : b ≤ V) (hv : 256 * log (max 2 (log X)) ≤ V) (hh : 1 ≤ h)
    (hbot : log T < 12*h) :
    crudeGapConst * (1+s+256*log (max 2 (log T)))^2 * primaryUnit T +
      crudeGapConst * (1+log T) * T/h^3 ≤
    allowance (primaryCoeff (log X) V h) (secondaryCoeff V h) T * wt s := by
  have hl := log_pos (one_lt_two.trans_le ht)
  have hL := log_le_log (zero_lt_one.trans (one_lt_two.trans_le ht)) htX
  have hh₀ := zero_lt_one.trans_le hh
  have hV := one_le_b.trans hb
  obtain ⟨hg, hf⟩ := units_nonneg ht
  let U := allowance (rate (log X) h) (h+1) T
  have hprim : rate (log X) h * primaryUnit T ≤ U := le_add_of_nonneg_right (by positivity : 0 ≤ (h+1)*secondaryUnit T)
  have hsec : (h+1) * secondaryUnit T ≤ U :=
    le_add_of_nonneg_left (mul_nonneg (rate_nonneg (hl.le.trans hL) hh₀.le) hg)
  have hU : 0 ≤ U := (mul_nonneg (by linarith only [hh]) hf).trans hsec
  have hparam : (1+s+256*log (max 2 (log T)))^2 ≤ 9*V^2 := by
    have hw := log_nonneg (one_le_two.trans (le_max_left 2 (log T)))
    calc _ ≤ (3*V)^2 := pow_le_pow_left₀ (by linarith only [hs, hw])
             (by linarith only [hV, hsV, (log_factor ht htX).trans hv]) 2
         _ = _ := by ring
  have htrade : primaryUnit T ≤ 12*h * secondaryUnit T := by
    calc _ = log T * secondaryUnit T := by unfold primaryUnit secondaryUnit; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right hbot.le hf
  have h₁ : crudeGapConst * (1+s+256*log (max 2 (log T)))^2 * primaryUnit T ≤
      108 * crudeGapConst * V^2 * U := calc
    _ ≤ crudeGapConst * (9*V^2) * (12*h * secondaryUnit T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hparam crudeGapConst_pos.le) htrade hg (by positivity [crudeGapConst_pos])
    _ = (108 * crudeGapConst * V^2) * (h * secondaryUnit T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hf).trans hsec) (by positivity [crudeGapConst_pos])
  have h₂ : crudeGapConst * (1+log T) * T/h^3 ≤ crudeGapConst * V^2 * U := calc
    _ = crudeGapConst * ((1+log T)*T/h^3) := by ring
    _ ≤ crudeGapConst * U := mul_le_mul_of_nonneg_left ((mass_term ht hL hh₀).trans hprim) crudeGapConst_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right crudeGapConst_pos.le (one_le_pow₀ hV)) hU
  have hcost : 109*crudeGapConst ≤ cost := le_add_of_nonneg_right (by positivity [Parity.massBudget_pos, exitSumConst_pos])
  calc
    _ ≤ 108*crudeGapConst*V^2*U + crudeGapConst*V^2*U := add_le_add h₁ h₂
    _ = 109*crudeGapConst*V^2*U := by ring
    _ ≤ cost*V^2*U := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (sq_nonneg _)) hU
    _ ≤ _ := weighted (hl.le.trans hL) hh ht hb hsV

/-- At an active node the high-seed power saving costs at most two secondary
units, and the two terms in the exit budget already have the correct rates. -/
private theorem active_bound {T X V h s : ℝ} (ht : 2 ≤ T) (htX : T ≤ X)
    (hsV : s ≤ V) (hb : b ≤ V) (hh : 1 ≤ h) (hact : 12*h ≤ log T) :
    Model.seedError h T + exitSumConst * exitBudget h T ≤
    (1/200) * (allowance (primaryCoeff (log X) V h) (secondaryCoeff V h) T * wt s) := by
  have ht₀ := zero_lt_one.trans (one_lt_two.trans_le ht)
  have hl : 1 ≤ log T := by linarith only [hh, hact]
  have hL := log_le_log ht₀ htX
  have hL₀ := zero_le_one.trans (hl.trans hL)
  have hh₀ := zero_lt_one.trans_le hh
  obtain ⟨hg, hf⟩ := units_nonneg ht
  let U := allowance (rate (log X) h) (h+1) T
  have hprim : rate (log X) h * primaryUnit T ≤ U := le_add_of_nonneg_right (by positivity : 0 ≤ (h+1)*secondaryUnit T)
  have hsec : (h+1) * secondaryUnit T ≤ U := le_add_of_nonneg_left (mul_nonneg (rate_nonneg hL₀ hh₀.le) hg)
  have hU : 0 ≤ U := (mul_nonneg (by linarith only [hh]) hf).trans hsec
  have h₁ : T / log T^6 ≤ U := calc
    _ ≤ secondaryUnit T := div_le_div_of_nonneg_left ht₀.le (sq_pos_of_pos (zero_lt_one.trans_le hl))
        (pow_le_pow_right₀ hl (by decide : 2 ≤ 6))
    _ ≤ (h+1) * secondaryUnit T := le_mul_of_one_le_left hf (by linarith only [hh])
    _ ≤ U := hsec
  have h₂ := (mass_term ht hL hh₀).trans hprim
  have he : exitBudget h T ≤ U := by
    rw [exitBudget, add_comm]; apply add_le_add_left
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ (1+log X)*log X/h^3)) hg
  have hc : 2 + Parity.massBudget + exitSumConst ≤ (1/200)*cost := by
    unfold cost; linarith only [crudeGapConst_pos]
  calc
    _ = 2 * (T / log T^6) + Parity.massBudget * ((1 + log T)*T/h^3) + exitSumConst * exitBudget h T := by
      unfold Model.seedError; ring
    _ ≤ 2*U + Parity.massBudget*U + exitSumConst*U :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (mul_le_mul_of_nonneg_left h₂ Parity.massBudget_pos.le)) (mul_le_mul_of_nonneg_left he exitSumConst_pos.le)
    _ = (2 + Parity.massBudget + exitSumConst)*U := by ring
    _ ≤ ((1/200)*cost)*U := mul_le_mul_of_nonneg_right hc hU
    _ ≤ ((1/200)*cost)*V^2*U := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity [cost_pos]) (one_le_pow₀ (one_le_b.trans hb))) hU
    _ = (1/200) * (cost*V^2*U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted hL₀ hh ht hb hsV) (by norm_num)

/-- Finite, fixed-width schedule. The absolute width threshold only serves to
put all active lengths beyond the threshold of `Model.high_seed_sifted`. -/
theorem exists_width_threshold : ∃ h₀ : ℝ, ∀ {X V h : ℝ}, 2 ≤ X → 1 ≤ h → h₀ ≤ h →
    b ≤ V → 256 * log (max 2 (log X)) ≤ V → log discreteThreshold * V ≤ 12*h →
    Envelope X V h (primaryCoeff (log X) V h) (secondaryCoeff V h) := by
  obtain ⟨T₀, hseed⟩ := eventually_atTop.mp Model.high_seed_sifted
  refine ⟨T₀, ?_⟩
  intro X V h hX hh hlarge hb hv hcut
  have hh₀ := zero_lt_one.trans_le hh
  have hV₀ := zero_lt_one.trans_le (one_le_b.trans hb)
  have hL := log_nonneg (one_le_two.trans hX)
  have hr := rate_nonneg hL hh₀.le
  refine ⟨hh, by unfold primaryCoeff; positivity [cost_pos], by unfold secondaryCoeff; positivity [cost_pos],
    fun ht htX hs hsV => bottom_bound ht htX hs hsV hb hv hh, ?_, ?_,
    fun ht htX _ hsV => active_bound ht htX hsV hb hh⟩
  · intro T ht _ hact
    have ht₀ := zero_lt_one.trans (one_lt_two.trans_le ht)
    apply (log_le_log_iff ((by norm_num : (0:ℝ) < 2).trans_le two_le_discreteThreshold) (rpow_pos_of_pos ht₀ _)).mp
    rw [log_rpow ht₀, one_div_mul_eq_div, le_div_iff₀ hV₀]
    exact hcut.trans hact
  · intro T ht htX hact P hP d hd hc a m hlen σ hσ
    have ht₁ := one_lt_two.trans_le ht
    have ht₀ := zero_lt_one.trans ht₁
    have hl : 2 ≤ log T := by linarith only [hh, hact]
    have hT₀ : T₀ ≤ T := by linarith only [hlarge, hh, hact, log_le_sub_one_of_pos ht₀]
    have hVT : 256 * log (log T) ≤ V := by simpa only [max_eq_right hl] using (log_factor ht htX).trans hv
    have hcutT : T^(1/V) ≤ bracketCutoff T := rpow_le_rpow_of_exponent_le ht₁.le
      (one_div_le_one_div_of_le (mul_pos (by norm_num) (log_pos (one_lt_two.trans_le hl))) hVT)
    exact hseed T hT₀ (hP.trans (Nat.primesLE_mono (Nat.floor_mono hcutT))) hd hc a m hlen hσ hh₀

/-- With `L = k⁴` and `h = k³`, both rates together cost at most `5/k`
in primary units. In particular the secondary coefficient need not be small. -/
private theorem root_rate {k : ℝ} (hk : 1 ≤ k) :
    rate (k^4) (k^3) + (k^3+1)/k^4 ≤ 5/k := by
  have hk₀ := zero_lt_one.trans_le hk
  have H (n : ℕ) : 1/k^n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hk)
  calc
    _ = (2 + 1/k^4 + 1/k^2 + 1/k^3)/k := by unfold rate; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [H 4, H 2, H 3]) hk₀.le

/-- Quantitative root estimate for the fixed schedule, uniform even in the
root weight. Take `k` equal to the fourth root of the root log-length. -/
theorem root_allowance_le {X V k : ℝ} (hX : 2 ≤ X) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hL : k^4 = log X) (s : ℝ) :
    allowance (primaryCoeff (log X) V (k^3)) (secondaryCoeff V (k^3)) X * wt s ≤
      (5*cost*V^7/k) * primaryUnit X := by
  have hl := log_pos (one_lt_two.trans_le hX)
  obtain ⟨hg, hf⟩ := units_nonneg hX
  have hr := rate_nonneg hl.le (pow_nonneg (zero_le_one.trans hk) 3)
  have hU : 0 ≤ allowance (primaryCoeff (log X) V (k^3)) (secondaryCoeff V (k^3)) X := by
    unfold allowance primaryCoeff secondaryCoeff; positivity [cost_pos]
  have hm := (zero_lt_one.trans_le one_le_b).trans_le (le_max_left b s)
  have hw : wt s ≤ 1 := pow_le_one₀ (div_nonneg (zero_le_one.trans one_le_b) hm.le)
    ((div_le_one hm).mpr (le_max_left b s))
  calc
    _ ≤ allowance (primaryCoeff (log X) V (k^3)) (secondaryCoeff V (k^3)) X := mul_le_of_le_one_right hU hw
    _ = cost*V^7 * (rate (log X) (k^3) + (k^3+1)/log X) * primaryUnit X := by
      unfold allowance primaryCoeff secondaryCoeff primaryUnit secondaryUnit; ring
    _ ≤ cost*V^7 * (5/k) * primaryUnit X := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL ▸ root_rate hk) (by positivity [cost_pos])) hg
    _ = _ := by ring

/-- The same little-o estimate both makes the root error small and keeps the
cutoff at the least active log-length above the discrete threshold. -/
private theorem eventually_log_power {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, D*(256*log L)^7 ≤ ε * L^(1/4 : ℝ) := by
  have H := ((isLittleO_log_rpow_rpow_atTop 7 (s := 1/4) (by norm_num)).const_mul_left (D*256^7)).bound hε
  filter_upwards [H, eventually_ge_atTop (1 : ℝ)] with L h hl
  have hlog := log_nonneg hl
  have hn := norm_of_nonneg (by positivity : 0 ≤ D*256^7*log L^7)
  calc _ = D*256^7*log L^7 := by ring
       _ ≤ _ := by simpa only [rpow_ofNat, hn, norm_of_nonneg (rpow_nonneg (zero_le_one.trans hl) _)] using h

end Schedule

/-- **Fixed-width root schedule.** For each fixed `s > 2` the root can use
any positive relative primary error `δ`. The same `V,h,A,B` work at all
nodes in `Envelope`; in particular they are chosen before any sieve row. -/
theorem eventually_exists_envelope {s δ : ℝ} (hs : 2 < s) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∃ V h A B : ℝ,
      Envelope X V h A B ∧ s ≤ V ∧ 6*primeReciprocalConst ≤ h ∧ 12*h ≤ log X ∧
      allowance A B X * wt s ≤ δ * primaryUnit X := by
  obtain ⟨h₀, hfin⟩ := Schedule.exists_width_threshold
  have hqgrow : Tendsto (fun X : ℝ => (log X)^(1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_log_atTop
  have hvgrow : Tendsto (fun X : ℝ => 256 * log (log X)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_log_atTop.comp tendsto_log_atTop)
  have hd := Schedule.eventually_log_power (log_nonneg (one_le_two.trans two_le_discreteThreshold)) one_pos
  have he := Schedule.eventually_log_power (by positivity [Schedule.cost_pos] : 0 ≤ 5*Schedule.cost) hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    hvgrow.eventually_ge_atTop (max b s), hqgrow.eventually_ge_atTop (max 12 (max h₀ (6*primeReciprocalConst))),
    tendsto_log_atTop.eventually hd, tendsto_log_atTop.eventually he] with X hX hL hv hq hd' he'
  let V := 256 * log (log X)
  let k := (log X)^(1/4 : ℝ)
  have hb : b ≤ V := (le_max_left ..).trans hv
  have hsV : s ≤ V := (le_max_right ..).trans hv
  have hV := one_le_two.trans (hs.le.trans hsV)
  have hk₁₂ : 12 ≤ k := (le_max_left ..).trans hq
  have hk : 1 ≤ k := by linarith only [hk₁₂]
  have hk₀ := zero_lt_one.trans_le hk
  have hk₄ : k^4 = log X := by
    dsimp only [k]; rw [← rpow_mul_natCast (by linarith only [hL] : 0 ≤ log X)]; norm_num
  have hh : k ≤ k^3 := le_self_pow₀ hk (by decide)
  have hthreshold : log discreteThreshold * V ≤ 12*k^3 := calc
    _ ≤ log discreteThreshold * V^7 := mul_le_mul_of_nonneg_left (le_self_pow₀ hV (by decide))
        (log_nonneg (one_le_two.trans two_le_discreteThreshold))
    _ ≤ k := by simpa only [one_mul] using hd'
    _ ≤ 12*k^3 := hh.trans (le_mul_of_one_le_left (pow_nonneg hk₀.le _) (by norm_num))
  have henv := hfin hX (hk.trans hh) (((le_max_left ..).trans ((le_max_right ..).trans hq)).trans hh)
    hb (by simp only [max_eq_right hL, V]; exact le_rfl) hthreshold
  refine ⟨V, k^3, _, _, henv, hsV, ((le_max_right ..).trans ((le_max_right ..).trans hq)).trans hh, ?_, ?_⟩
  · calc 12*k^3 ≤ k*k^3 := mul_le_mul_of_nonneg_right hk₁₂ (pow_nonneg hk₀.le _)
         _ = log X := (by ring : k*k^3 = k^4).trans hk₄
  · exact (Schedule.root_allowance_le hX (zero_le_one.trans hV) hk hk₄ s).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hk₀).mpr he') (Schedule.units_nonneg hX).1)

end
end Erdos970.Research.Brun.Edge
