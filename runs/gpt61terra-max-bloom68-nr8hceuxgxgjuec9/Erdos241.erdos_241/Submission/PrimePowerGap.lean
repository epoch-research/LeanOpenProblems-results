import Submission.BoseChebyshev

/-!
# Prime-power form of the missing relative-gap condition

The Bose--Chowla construction works for every prime power, not just a prime.
This file isolates that weaker sufficient condition, proves the corresponding
liminf statement from it, and records what is actually available unconditionally.
No form of relative prime-power gaps is assumed globally.
-/

open Filter Topology

namespace PrimePowerGap

/-- Every sufficiently large real interval of fixed relative width contains a
prime power. This is stated as a proposition, not asserted as a theorem. -/
def RelativePrimePowerGaps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ q : ℕ, IsPrimePow q ∧ (1 - ε) * x ≤ (q : ℝ) ∧ (q : ℝ) ≤ x

/-- The previously isolated prime-gap assertion implies the formally weaker
prime-power assertion, since every prime is a prime power. -/
theorem of_relative_prime_gaps (h : BoseAsymptotic.RelativePrimeGaps) :
    RelativePrimePowerGaps := by
  intro ε hε
  filter_upwards [h ε hε] with x hx
  obtain ⟨p, hp, hlo, hhi⟩ := hx
  exact ⟨p, hp.isPrimePow, hlo, hhi⟩

/-- Prime powers are sufficient to feed the Bose--Chowla construction. -/
theorem eventually_lower_of_prime_power_gaps (h : RelativePrimePowerGaps)
    {r : ℕ} (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * BoseAsymptotic.scale r N ≤ (Erdos241.f N r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hroot := BoseAsymptotic.scale_tendsto r (by omega)
  filter_upwards [hroot.eventually (h ε hε)] with N hN
  obtain ⟨q, hq, hlo, hhi⟩ := hN
  have hpowR : (q : ℝ)^r ≤ (N : ℝ) := by
    have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ (q : ℝ) by positivity) hhi r
    simpa only [BoseAsymptotic.scale_pow r N hr0] using hpow
  have hpow : q^r ≤ N := by exact_mod_cast hpowR
  have hsub : q^r - 1 ≤ N := by omega
  have hf : q ≤ Erdos241.f N r := BoseBound.bose_chowla_le_of_pow_le hq hr hsub
  exact hlo.trans (by exact_mod_cast hf)

/-- The requested normalized liminf follows from the explicitly stated
prime-power-gap condition; the latter is not established here. -/
theorem liminf_ratio_ge_one_of_prime_power_gaps (h : RelativePrimePowerGaps)
    {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hup := BoseCounting.eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hup.frequently
  by_contra hn
  have hL : L < 1 := lt_of_not_ge hn
  let ε := (1 - L) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he : ∀ᶠ N : ℕ in atTop,
      1 - ε ≤ (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N := by
    filter_upwards [eventually_lower_of_prime_power_gaps h hr ε hε,
      eventually_ge_atTop 1] with N hN hpos
    exact (le_div_iff₀ (BoseAsymptotic.scale_pos (r := r) (by omega))).2 hN
  have hb : 1 - ε ≤ L := le_liminf_of_le hco he
  dsimp [ε] at hb
  linarith

/-- The same explicitly conditional implication with the exact requested
triple normalization. -/
theorem triple_liminf_ge_one_of_prime_power_gaps (h : RelativePrimePowerGaps) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using
    (liminf_ratio_ge_one_of_prime_power_gaps h (r := 3) (by decide))

/-- What the available Chebyshev estimates actually give: every relative
interval whose left endpoint is below `5x/6` eventually contains a prime power.
This does NOT quantify over every positive relative width. -/
theorem eventually_prime_power_near (c : ℝ) (hc : 0 < c) (hc5 : c < 5/6) :
    ∀ᶠ x : ℝ in atTop,
      ∃ q : ℕ, IsPrimePow q ∧ c*x < (q : ℝ) ∧ (q : ℝ) ≤ x := by
  filter_upwards [BoseChebyshev.eventually_prime_near c hc hc5] with x hx
  obtain ⟨p, hp, hlo, hhi⟩ := hx
  exact ⟨p, hp.isPrimePow, hlo, hhi⟩

#print axioms of_relative_prime_gaps
#print axioms eventually_lower_of_prime_power_gaps
#print axioms liminf_ratio_ge_one_of_prime_power_gaps
#print axioms triple_liminf_ge_one_of_prime_power_gaps
#print axioms eventually_prime_power_near

end PrimePowerGap
