import Submission.Proof66.Work66.LogPrimesAP
/-! Prime selection on the logarithmic scale. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter
namespace E66
/-- A convenient form of the logarithmic-window lemma, in terms of natural congruences. -/
theorem primes_in_window (m r:ℕ) (hm : 0 < m) (hr:r.Coprime m) : ∀ᶠ t:ℝ in atTop,
    ∃p:ℕ,p.Prime ∧ p ≡ r [MOD m] ∧ t≤Real.log p ∧ Real.log p≤3/2*t := by
  letI : NeZero m := ⟨hm.ne'⟩
  have h := Real.tendsto_exp_atTop.eventually
    (Erdos66.LogPrimesAP.eventually_exists_prime_in_power_window (q:=m)
      ((ZMod.isUnit_iff_coprime r m).2 hr) (ε:=(1/2:ℝ)) (by norm_num))
  filter_upwards [h] with t ht
  obtain ⟨p,hp,hc,hl,hu⟩ := ht
  refine ⟨p,hp,(ZMod.natCast_eq_natCast_iff ..).1 hc, ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos t) hl.le
  · rw [← Real.exp_mul] at hu
    have := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hu.le
    rw [Real.log_exp] at this; linarith
end E66
