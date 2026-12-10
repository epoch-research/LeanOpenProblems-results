import Submission.NonFano.ReimanCode
import Submission.NonFano.ReimanTrim
import Submission.NonFano.BlockLatin

/-! # A near-Reiman, pattern-free sequence forces near-full Latin tables -/

namespace NonFano.Reiman
open Filter Finset SimpleGraph
open scoped Classical Topology
noncomputable section

private theorem normalize_error {n d w e : ℝ} (hn : 0 < n) (hd : 0 < d) :
    24 * (w*d*(n+d^2)+e*d^3+n*d^4+n^2*d^2) / (n^2*d^3) =
      24 * (w/n^2*(1/(d^2/n)+1) + e/n^2 + d/n + 1/d) := by
  field_simp

private theorem sq_ratio (n d : ℕ → ℕ)
    (hd : Tendsto (fun t => (d t : ℝ) / Real.sqrt (n t)) atTop (𝓝 1)) :
    Tendsto (fun t => (d t : ℝ)^2 / (n t : ℝ)) atTop (𝓝 1) := by
  simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow] using hd.pow 2

private theorem error_ratio (n d : ℕ → ℕ) (R : ∀ t, SimpleGraph (Fin (n t)))
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun t => (d t : ℝ) / Real.sqrt (n t)) atTop (𝓝 1))
    (hw : Tendsto (fun t => (CB.W (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0))
    (he : Tendsto (fun t => (CB.Ecount (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun t => (CB.error (R t) (d t) : ℝ) / ((n t : ℝ)^2 * (d t : ℝ)^3))
      atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hr := sq_ratio n d hd
  have hi : Tendsto (fun t => 1 / Real.sqrt (n t)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have hi' : Tendsto (fun t => 1 / (d t : ℝ)) atTop (𝓝 0) := by
    have H := hi.div hd one_ne_zero
    rw [zero_div] at H
    apply H.congr'
    filter_upwards [hn.eventually_gt_atTop 0] with t ht
    have hp := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr ht : 0 < (n t : ℝ))
    exact div_div_div_cancel_right₀ hp.ne' 1 (d t : ℝ)
  have hd' : Tendsto (fun t => (d t : ℝ) / (n t : ℝ)) atTop (𝓝 0) := by
    have H := hd.mul hi
    rw [one_mul] at H
    apply H.congr
    intro t
    change (d t : ℝ)/Real.sqrt (n t) * (1/Real.sqrt (n t)) = _
    rw [one_div, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have H := ((((hw.mul (((tendsto_const_nhds (x := (1 : ℝ))).div hr one_ne_zero).add_const 1)).add he).add hd').add hi').const_mul 24
  norm_num only [zero_mul, zero_add, mul_zero] at H
  apply H.congr'
  filter_upwards [hn.eventually_gt_atTop 0, hd.eventually_const_lt zero_lt_one] with t ht hu
  have hp : 0 < (n t : ℝ) := Nat.cast_pos.mpr ht
  have hq : 0 < (d t : ℝ) := (div_pos_iff_of_pos_right (Real.sqrt_pos_of_pos hp)).1 hu
  simp only [CB.error, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  exact (normalize_error hp hq).symm

private theorem covered {n d m e s C : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : 0 < m)
    (h : n*m ≤ m*s+e) (ht : 0 < C)
    (hgap : 1 - 1/(C : ℝ) < (1 - (e : ℝ)/((n : ℝ)*m)) / ((d : ℝ)^2/n)) :
    C*(d^2 - s) ≤ d^2 := by
  by_cases hs : s ≤ d^2
  · have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hmr : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcr : 0 < (C : ℝ) := Nat.cast_pos.mpr ht
    have hh : (n : ℝ)*m ≤ m*s+e := by exact_mod_cast h
    have hcon : (C : ℝ) * ((d : ℝ)^2 - s) ≤ d^2 := by
      have hf : 1 - (e : ℝ)/((n:ℝ)*m) ≤ s/n := by
        field_simp
        linarith only [hh]
      have hh' := hgap.trans_le (div_le_div_of_nonneg_right hf (by positivity))
      rw [div_div_div_cancel_right₀ hnr.ne'] at hh'
      field_simp at hh'
      linarith only [hh']
    exact_mod_cast (show (C : ℝ) * ↑(d^2 - s) ≤ ↑(d^2 : ℕ) by
      rw [Nat.cast_sub hs, Nat.cast_pow]; exact hcon)
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hs), mul_zero]; exact Nat.zero_le _

/-- Independent of the underlying orders: normalized edge saturation and small off-diagonal
excess, with the split-rectangle graph forbidden, force asymptotically full partial Latin tables
of approximately square-root order. The loss multiplier can be any fixed natural number. -/
theorem quotient_tables (n : ℕ → ℕ) (Q : ∀ t, SimpleGraph (Fin (n t))) (M : ℕ)
    (hn : Tendsto n atTop atTop) (hfree : ∀ t, pattern.Free (Q t))
    (hdeg : Tendsto (fun t => 2 * (edgeCount (Q t) : ℝ) / scale (n t)) atTop (𝓝 1))
    (hex : Tendsto (fun t => (extra (Q t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0)) :
    ∃ d : ℕ → ℕ, Tendsto (fun t => (d t : ℝ)^2 / (n t : ℝ)) atTop (𝓝 1) ∧
      ∀ᶠ t in atTop, 0 < d t ∧ ∃ T : Latin.Table (d t),
        M*((d t)^3 - Latin.successCount T) ≤ (d t)^3 := by
  classical
  obtain ⟨R,d,hRQ,hd,hcap,he,hx⟩ := exists_trim n Q hn hdeg hex
  obtain ⟨hw,hb,hm⟩ := code_limits n R d hn hcap hd he hx
  have hsq := sq_ratio n d hd
  refine ⟨d, hsq, ?_⟩
  have hpos := hn.eventually_gt_atTop 0
  have hdp : ∀ᶠ t in atTop, 0 < d t := by
    filter_upwards [hpos,hd.eventually_const_lt zero_lt_one] with t hn ht
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn))).1 ht)
  have hamp : ∀ᶠ t in atTop, 0 < CB.mass (R t) := by
    filter_upwards [hpos, hdp, hm.eventually_const_lt zero_lt_one] with t hn hd ht
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (by positivity)).1 ht)
  have herr := error_ratio n d R hn hd hw hb
  have hrat : Tendsto (fun t => (CB.error (R t) (d t) : ℝ) / ((n t : ℝ)* CB.mass (R t)))
      atTop (𝓝 0) := by
    have H := herr.div hm one_ne_zero
    rw [zero_div] at H
    apply H.congr'
    filter_upwards [hpos,hdp,hamp] with t hn hd hm
    change (_ / (_ ^ 2 * _ ^ 3) / (_ / (_ * _ ^ 3)) : ℝ) = _
    field_simp
  let C := 4 * M + 1
  have hC : 0 < (C : ℝ) := by dsimp only [C]; positivity
  have hgap : ∀ᶠ t in atTop, 1 - 1/(C : ℝ) <
    (1 - (CB.error (R t) (d t) : ℝ) / ((n t : ℝ)*CB.mass (R t))) / ((d t : ℝ)^2/(n t : ℝ)) := by
    have H := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrat).div hsq one_ne_zero
    rw [sub_zero, div_one] at H
    exact H.eventually_const_lt (by linarith [one_div_pos.mpr hC])
  filter_upwards [hpos,hdp,hamp,hgap,hrat.eventually_lt_const zero_lt_one] with t hnt hdt hmt hgap hrat
  have hpos' : CB.error (R t) (d t) < Fintype.card (Fin (n t)) * CB.mass (R t) := by
    simp only [Fintype.card_fin]
    exact_mod_cast (div_lt_one (by positivity)).mp hrat
  obtain ⟨B,hB,hcov⟩ := CB.exists_block_samples (G := R t) (d := d t) (fun v =>
    (congrArg (@SimpleGraph.degree _ (R t) v) (Subsingleton.elim _ _)).le.trans (hcap t v)) hdt hpos'
  rw [Fintype.card_fin] at hcov
  have hcov' := covered hnt hdt hmt hcov (Nat.cast_pos.mp hC) hgap
  have hfl : pattern.Free (R t) := fun h => hfree t (h.trans (.of_le (hRQ t)))
  exact ⟨hdt, B.exists_latin_table_scaled hfl hB <|
    (Nat.mul_le_mul_right _ (show 4*M ≤ C by omega)).trans hcov'⟩

end
end NonFano.Reiman
