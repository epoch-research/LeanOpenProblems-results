import Submission.Proof.SmallAP128Repel

/-! Siegel's ineffective power lower bound for L(1,χ), INCLUDING imprimitive
characters. Proved from ordered real Dirichlet sums, sign and a locked
fourfold convolution. No zero-free-region or prime estimate imported. -/
namespace Erdos970.Research.SmallAP128
open Real Finset DirichletCharacter Filter
open scoped Topology Classical
noncomputable section

/-- Pay a fixed power of log of the level by an arbitrarily small power of the level. -/
theorem log_cost_eventually (K C : ℝ) (kp : 0 ≤ K) (cp : 0 < C) (n : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, C*(K+log q)^n ≤ (q:ℝ)^ε := by
  have p : 0 < C*2^n := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) ep).bound (one_div_pos.mpr p)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K] with q hb hl
  have l : 0 ≤ log q := log_natCast_nonneg _
  simp only [rpow_natCast,norm_of_nonneg (pow_nonneg l n),norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hb
  change K ≤ log q at hl
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg kp l) (by linarith only [hl] : K+log q ≤ 2*log q) n) cp.le
  rw [mul_pow,←mul_assoc] at z; apply z.trans
  calc _  ≤  (C*2^n)*((1/(C*2^n))*(q:ℝ)^ε) := mul_le_mul_of_nonneg_left hb p.le
       _ = _ := by field_simp

private theorem same_repulsion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hc : χ≠1) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ ψ : DirichletCharacter ℂ r, ψ≠1 → ψ^2=1 → mixed χ ψ=1 → (r:ℝ)^(-ε) ≤ ‖ψ.LFunction 1‖ := by
  have ch := norm_pos_iff.mpr (χ.LFunction_apply_one_ne_zero hc)
  filter_upwards [log_cost_eventually (1+log q) (1/‖χ.LFunction 1‖) (by positivity) (by positivity) 3 ep,eventually_gt_atTop (0:ℕ)] with r bill rp
  intro ir ψ nt pq same; have h := common_source_log χ ψ hc nt pq same
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (NeZero.ne q)) (Nat.cast_ne_zero.mpr rp.ne'),←add_assoc] at h
  have b : (1+log q+log r)^3 ≤ ‖χ.LFunction 1‖*(r:ℝ)^ε := by
    have c := mul_le_mul_of_nonneg_left bill ch.le; rwa [←mul_assoc,mul_one_div_cancel ch.ne',one_mul] at c
  rw [rpow_neg (Nat.cast_nonneg r),←one_div,div_le_iff₀ (rpow_pos_of_pos (Nat.cast_pos.mpr rp) _)]
  apply le_of_mul_le_mul_left (a:=‖χ.LFunction 1‖) _ ch; rw [mul_one]; apply h.trans
  exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq (by ring)

private theorem no_small_nonreal {ε : ℝ} (ep : 0 < ε) : ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
    χ^2≠1 → (q:ℝ)^(-ε) ≤ ‖χ.LFunction 1‖ := by
  filter_upwards [log_cost_eventually 1000 2 (by norm_num) (by norm_num) 22 ep,eventually_gt_atTop (0:ℕ)] with q h _
  intro iq χ nr; apply le_trans _ (nonreal_L_lower χ nr); rw [rpow_neg (Nat.cast_nonneg q),←one_div]; exact one_div_le_one_div_of_le (by positivity) h

private theorem small_cut {ε d : ℝ} (dp : 0 < d) (fit : 16*d < ε) : ∀ᶠ q : ℕ in atTop, (q:ℝ)^(-ε)<d/(4*(q:ℝ)^(16*d)) := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr fit)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (4/d),eventually_gt_atTop (0:ℕ)] with q h qp
  have p : (0:ℝ)<q := Nat.cast_pos.mpr qp; change 4/d < (q:ℝ)^(ε-16*d) at h
  rw [div_lt_iff₀ dp,rpow_sub p] at h
  rw [rpow_neg p.le,←one_div,div_lt_div_iff₀ (rpow_pos_of_pos p ε) (by positivity)]
  have t := (lt_div_iff₀ (rpow_pos_of_pos p (16*d))).mp (by simpa only [div_mul_eq_mul_div] using h : 4 < (q:ℝ)^ε*d/(q:ℝ)^(16*d)); linarith only [t]

/-- **Siegel lower bound**, in the form uniform in every character and level ABOVE
an ineffective threshold. The coefficient on the right is 1 by slightly
shrinking exponents in the proof. `∀ᶠ` is over integer levels, not fixed χ. -/
theorem siegel_value {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ≠1 → (q:ℝ)^(-ε) ≤ ‖χ.LFunction 1‖ := by
  let δ := min (1/1024:ℝ) (ε/256); have dp : 0 < δ := lt_min (by norm_num) (by positivity)
  have d1 : δ ≤ 1/1024 := min_le_left ..; have d2 : δ ≤ ε/256 := min_le_right ..
  by_cases has : ∃ q : ℕ, ∃ iq : NeZero q, ∃ χ : DirichletCharacter ℂ q, χ≠1 ∧ χ^2=1 ∧ ∃ b ∈ Set.Ioo (1-δ) 1, orderedL χ b=0
  · obtain ⟨q,iq,χ,hc,cq,b,hb,root⟩ := has; let _ := iq; let d := 1-b
    have dd : 0 < d := sub_pos.mpr hb.2
    have ds : d ≤ δ := by dsimp [d]; linarith only [hb.1.le]
    have eqn : 1-d=b := by dsimp [d]; ring
    have repel := fixed_root_repulsion χ hc cq ep dd (ds.trans d1) (by linarith only [ds,d2,ep]) (eqn.symm ▸ root)
    filter_upwards [repel,same_repulsion χ hc ep,no_small_nonreal ep] with r four same other
    intro ir ψ nt; by_cases quad : ψ^2=1
    · by_cases agree : mixed χ ψ=1
      · exact same ψ nt quad agree
      · exact four ψ nt quad agree
    · exact other ψ quad
  · filter_upwards [exceptional_root dp (by linarith only [d1]),small_cut (ε:=ε) dp (by linarith only [d2,ep]),no_small_nonreal ep] with q alt cap nonreal
    intro iq χ nt; by_cases quad : χ^2=1
    · apply le_of_not_gt; intro fail; obtain ⟨b,hb,zero⟩ := alt χ nt quad (fail.trans cap)
      exact has ⟨q,iq,χ,nt,quad,b,hb,zero⟩
    · exact nonreal χ quad

end
end Erdos970.Research.SmallAP128
