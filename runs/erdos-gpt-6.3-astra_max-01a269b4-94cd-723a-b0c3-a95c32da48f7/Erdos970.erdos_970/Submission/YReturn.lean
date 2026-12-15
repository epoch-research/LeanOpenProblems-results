import Submission.RootDef

/-! # Returning the contribution of the first two prime bands to the root -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

private lemma band_prime {u v : ℝ} {p : ℕ} (hp : p ∈ pr (exp u) (exp v)) :
    p.Prime ∧ u < log p ∧ log p ≤ v := by
  obtain ⟨hp, hl, hu⟩ := mem_pr.mp hp
  refine ⟨hp, ?_, ?_⟩
  · simpa only [log_exp] using log_lt_log (exp_pos u) hl
  · simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr hp.pos) hu

/-- The floor in the starting cutoff costs at most `log 2`, so the entire
first band lies strictly below the cutoff. -/
private lemma root_geometry {X : ℝ} (hx : 0 < X) (hL : 100 ≤ log X) :
    Live true (log X) (rootCut X) ∧ first X ⊆ kids true (log X) (rootCut X) := by
  unfold rootCut
  have hs := sqrt_pos.mpr hx
  have hs2 : 2 ≤ √X := by
    apply (log_le_log_iff (by norm_num) hs).mp
    rw [log_sqrt hx.le]
    linarith only [hL, log_two_lt_d9]
  have hz : 2 ≤ ⌊√X⌋₊ := Nat.le_floor (by simpa using hs2)
  have hz2 : (2 : ℝ) ≤ ⌊√X⌋₊ := by exact_mod_cast hz
  have hzpos : (0 : ℝ) < ⌊√X⌋₊ := by linarith only [hz2]
  have hzu := log_le_log hzpos (Nat.floor_le hs.le)
  have hzl : log √X ≤ log 2 + log ⌊√X⌋₊ := by
    rw [← log_mul (by norm_num) hzpos.ne']
    exact log_le_log hs (by linarith only [Nat.lt_floor_add_one (√X), hz2])
  rw [log_sqrt hx.le] at hzu hzl
  refine ⟨⟨hz, by linarith only [hzu, hL], fun _ ↦ by linarith only [hzu]⟩, ?_⟩
  intro r hr
  obtain ⟨hrp, _, hru⟩ := band_prime hr
  refine mem_kids.mpr ⟨?_, hrp, Or.inl rfl⟩
  apply Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr hrp.pos) hzpos).mp ?_)
  linarith only [hru, hzl, log_two_lt_d9, hL]

/-- After a first-band prime, all second-band primes pass both the decreasing
cutoff and the extra cubic restriction at the odd vertex. -/
private lemma second_geometry {X K : ℝ} (hx : 0 < X) (hK : 10 ≤ K) (hL : 10*K ≤ log X)
    {r : ℕ} (hr : r ∈ first X) :
    2*K ≤ log (X/r) ∧ second X ⊆ kids false (log (X/r)) r := by
  obtain ⟨hrp, hrl, hru⟩ := band_prime hr
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hrp.pos
  rw [log_div hx.ne' hr0.ne']
  refine ⟨by linarith only [hK, hL, hru], ?_⟩
  intro s hs
  obtain ⟨hsp, _, hsu⟩ := band_prime hs
  refine mem_kids.mpr ⟨?_, hsp, Or.inr ?_⟩
  · apply Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr hsp.pos) hr0).mp ?_)
    linarith only [hK, hL, hrl, hsu]
  · linarith only [hK, hL, hru, hsu]

/-- Apply the bank inequality twice, discarding only nonnegative contributions
at each of the first two levels. -/
theorem root_return : Return := by
  intro K hK
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop (10*K)]
    with X hx hL
  obtain ⟨hlive, hfirst⟩ := root_geometry hx (by linarith only [hK, hL])
  refine ⟨hlive, ?_⟩
  intro a G hG
  have hn : Node X true 1 (rootCut X) := ⟨Nat.one_pos, rough_one _, by simpa using hlive⟩
  calc
    _ ≤ ∑ r ∈ first X, G false r r := by
      refine sum_le_sum fun r hr ↦ ?_
      have hr' : r ∈ kids true (log (X / (1 : ℕ))) (rootCut X) := by
        simpa using hfirst hr
      have hnr : Node X false r r := by simpa using hn.child hx hr'
      obtain ⟨ht, hsecond⟩ := second_geometry hx hK hL hr
      refine le_trans ?_ (hG.step false r r hnr ht)
      exact sum_le_sum_of_subset_of_nonneg hsecond (fun _ _ _ ↦ hG.nonneg _ _ _)
    _ ≤ ∑ r ∈ kids true (log X) (rootCut X), G false r r :=
      sum_le_sum_of_subset_of_nonneg hfirst (fun _ _ _ ↦ hG.nonneg _ _ _)
    _ ≤ G true 1 (rootCut X) := by
      have ht : 2*K ≤ log (X / (1 : ℕ)) := by
        rw [Nat.cast_one, div_one]
        linarith only [hK, hL]
      simpa using hG.step true 1 (rootCut X) hn ht

end E970.Tree
