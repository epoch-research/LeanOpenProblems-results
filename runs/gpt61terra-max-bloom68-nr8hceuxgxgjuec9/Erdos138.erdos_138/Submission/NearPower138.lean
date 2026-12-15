import Submission.Product138Checked

/-!
# Normalized prime-length consequence of Berlekamp's construction

The ratio below uses an exponential, rather than a superexponential,
normalization.  The results in this file do not settle Erdős Problem 138.
-/

open Filter
open scoped BigOperators Topology

namespace NearPower138

/-- Compare the van der Waerden number with the `k · 2^k` scale. -/
noncomputable def normalized (k : ℕ) : ℝ :=
  (Erdos138.W k : ℝ) / (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1))

/-- The explicit prime construction, written in real normalized form. -/
theorem normalized_prime_bound {p : ℕ} (hp : p.Prime) :
    1 - (1 / 2 : ℝ) ^ p < normalized (p + 1) := by
  have hpow : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
  have hnat : (p : ℝ) * ((2 : ℝ) ^ p - 1) < (Erdos138.W (p + 1) : ℝ) := by
    have h := IndependentBerlekamp.berlekamp_prime_bound hp
    have h' : ((p * (2 ^ p - 1) : ℕ) : ℝ) < (Erdos138.W (p + 1) : ℝ) := by
      exact_mod_cast h
    simpa [Nat.cast_mul, Nat.cast_sub hpow] using h'
  have hinv : (1 / 2 : ℝ) ^ p * (2 : ℝ) ^ p = 1 := by
    rw [← mul_pow]
    norm_num
  have heq : (1 - (1 / 2 : ℝ) ^ p) * ((p : ℝ) * (2 : ℝ) ^ p) =
      (p : ℝ) * ((2 : ℝ) ^ p - 1) := by nlinarith
  have hden : (0 : ℝ) < (p : ℝ) * (2 : ℝ) ^ p := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  simp only [normalized, Nat.add_sub_cancel]
  apply (lt_div_iff₀ hden).2
  rw [heq]
  exact hnat

/-- Arbitrarily far out, the normalized ratio exceeds every `b < 1`. -/
theorem normalized_frequently_above {b : ℝ} (hb : b < 1) :
    ∃ᶠ k : ℕ in atTop, b < normalized k := by
  have ht : Tendsto (fun p : ℕ => (1 / 2 : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨p0, hp0⟩ := (ht.eventually_lt_const (sub_pos.mpr hb)).exists_forall_of_atTop
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p, hpg, hp⟩ := Nat.exists_infinite_primes (max N p0)
  have hple : p0 ≤ p := (le_max_right _ _).trans hpg
  have hNp : N ≤ p + 1 := by have hN := (le_max_left N p0).trans hpg; omega
  refine ⟨p + 1, hNp, ?_⟩
  have hb' : b < 1 - (1 / 2 : ℝ) ^ p := by linarith [hp0 p hple]
  exact hb'.trans (normalized_prime_bound hp)

/-- Arithmetic hypothesis sufficient for obtaining the normalized bound at
    every large length.  The primes in each representation are distinct. -/
def PrimeTailComplete : Prop :=
  ∀ lo : ℕ, ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    ∃ s : ℕ, s ≤ 2 ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ lo ≤ p) ∧ n = s + ∑ p ∈ P, p

/-- If the indicated distinct-prime tail sum property holds, the normalized
    ratio is eventually above every number smaller than one.  This conditional
    consequence is also strictly weaker than the requested root divergence. -/
theorem normalized_eventually_above_of_prime_tails
    (htail : PrimeTailComplete) {b : ℝ} (hb : b < 1) :
    ∀ᶠ k : ℕ in atTop, b < normalized k := by
  have hz : Tendsto (fun lo : ℕ => 2 * (1 / 2 : ℝ) ^ lo) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  obtain ⟨lo, hlo⟩ := (hz.eventually_lt_const (sub_pos.mpr hb)).exists_forall_of_atTop
  have hcoef : b < 1 - 2 * (1 / 2 : ℝ) ^ lo := by linarith [hlo lo (le_refl lo)]
  obtain ⟨n0, hn0⟩ := htail lo
  filter_upwards [eventually_ge_atTop (n0 + 2)] with k hk
  have hn : n0 ≤ k - 1 := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨s, hs, P, hP, hsum⟩ := hn0 (k - 1) hn
  have h := Product138Checked.prime_product_near_power P
    (fun p hp => (hP p hp).1) lo (fun p hp => (hP p hp).2) s hs
  have hlen : 1 + s + ∑ p ∈ P, p = k := by omega
  rw [hlen, ← hsum] at h
  have hden : (0 : ℝ) < (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1)) := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    positivity
  unfold normalized
  apply (lt_div_iff₀ hden).2
  have hc := mul_lt_mul_of_pos_right hcoef hden
  exact hc.trans (by simpa [mul_assoc] using h)

#print axioms normalized_prime_bound
#print axioms normalized_frequently_above
#print axioms normalized_eventually_above_of_prime_tails

end NearPower138
