import Submission.BoseBound

/-!
# Consequences of the Bose–Chowla lower bound

Unconditionally, Bertrand's theorem gives a global factor `1/2`, and infinitely
many inputs have normalized value strictly larger than `1`.  The final theorem
isolates the only extra number-theoretic ingredient needed for a lower limit of
`1`: primes in every sufficiently large relative interval.  It is a theorem
with an explicit hypothesis, not an axiom or an assertion that the hypothesis
has been formalized.
-/

open Filter Finset Topology

namespace BoseAsymptotic

/-- The real scaling appearing in the Erdős problem. -/
noncomputable def scale (r N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / (r : ℝ))

lemma scale_pow (r N : ℕ) (hr : r ≠ 0) : (scale r N)^r = (N : ℝ) := by
  simpa only [scale, one_div] using
    (Real.rpow_inv_natCast_pow (x := (N : ℝ)) (by positivity) hr)

lemma scale_tendsto (r : ℕ) (hr : 0 < r) :
    Tendsto (fun N : ℕ => scale r N) atTop atTop := by
  have hreal : (0 : ℝ) < (1 : ℝ) / (r : ℝ) := by positivity
  exact (tendsto_rpow_atTop hreal).comp tendsto_natCast_atTop_atTop

lemma scale_pos {r N : ℕ} (hN : 0 < N) : 0 < scale r N := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast hN

/-- The actual extremal function is monotone in the interval length. -/
theorem f_mono {N M r : ℕ} (hNM : N ≤ M) : Erdos241.f N r ≤ Erdos241.f M r := by
  classical
  unfold Erdos241.f
  apply Finset.sup_le
  intro A hA
  apply Finset.le_sup
  rcases Finset.mem_filter.mp hA with ⟨ha, hb⟩
  have ha' : A ⊆ Icc 1 M := by
    intro a haa
    have haan := Finset.mem_Icc.mp (Finset.mem_powerset.mp ha haa)
    exact Finset.mem_Icc.mpr ⟨haan.1, haan.2.trans hNM⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha', hb⟩

/-- At every Bose–Chowla prime-power index, `f` is strictly above the root. -/
theorem bose_strict_root {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    scale r (q^r - 1) < (Erdos241.f (q^r - 1) r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hpowpos : 0 < q^r := pow_pos hq.pos r
  have hlt : q^r - 1 < q^r := Nat.sub_lt hpowpos (by decide)
  have hltR : ((q^r - 1 : ℕ) : ℝ) < (q : ℝ)^r := by exact_mod_cast hlt
  have hexp : (0 : ℝ) < (1 : ℝ) / (r : ℝ) := by positivity
  have hroot : scale r (q^r - 1) < (q : ℝ) := by
    have h := Real.rpow_lt_rpow (show (0 : ℝ) ≤ ((q^r - 1 : ℕ) : ℝ) by positivity) hltR hexp
    have hrootpow : ((q : ℝ)^r)^((1 : ℝ) / (r : ℝ)) = (q : ℝ) := by
      simpa only [one_div] using
        (Real.pow_rpow_inv_natCast (x := (q : ℝ)) (by positivity) hr0)
    simpa only [scale, hrootpow] using h
  exact hroot.trans_le (by exact_mod_cast BoseBound.bose_chowla_lower_bound hq hr)

/-- Prime-power indices occur arbitrarily far out, giving a genuine lower
subsequence of normalized values exceeding 1. -/
theorem frequently_ratio_gt_one {r : ℕ} (hr : 2 ≤ r) :
    ∃ᶠ N : ℕ in atTop, (1 : ℝ) < (Erdos241.f N r : ℝ) / scale r N := by
  rw [Filter.frequently_atTop]
  intro B
  obtain ⟨p, hpbig, hp⟩ := Nat.exists_infinite_primes (max B 1 + 1)
  have hp_le_pow : p ≤ p^r := Nat.le_self_pow (by omega) p
  have hN : max B 1 ≤ p^r - 1 := by omega
  have hNpos : 0 < p^r - 1 := by omega
  refine ⟨p^r - 1, le_trans (le_max_left _ _) hN, ?_⟩
  apply (lt_div_iff₀ (scale_pos hNpos)).2
  simpa only [one_mul] using bose_strict_root hp.isPrimePow hr

/-- Bertrand's theorem gives a uniform lower bound on the integer root. -/
theorem floor_root_bertrand {N r : ℕ} (hr : 2 ≤ r) (hN : 2^r ≤ N) :
    Nat.nthRoot r N < 2 * Erdos241.f N r := by
  have hr0 : r ≠ 0 := by omega
  let t := Nat.nthRoot r N
  have ht : 2 ≤ t := (Nat.le_nthRoot_iff hr0).mpr hN
  have hd : t / 2 ≠ 0 := by omega
  obtain ⟨p, hp, htp, hpt⟩ := Nat.bertrand (t / 2) hd
  have hp_le_t : p ≤ t := hpt.trans (Nat.mul_div_le t 2)
  have hp_pow : p^r ≤ N := (Nat.le_nthRoot_iff hr0).mp hp_le_t
  have hsub : p^r - 1 ≤ N := by omega
  have hf : p ≤ Erdos241.f N r :=
    (BoseBound.bose_chowla_lower_bound hp.isPrimePow hr).trans (f_mono hsub)
  have hmod : t % 2 < 2 := Nat.mod_lt t (by decide)
  have hdiv := Nat.mod_add_div t 2
  omega

/-- A singleton is a cyclic B_r set for every modulus, including repeated
summands. -/
lemma singleton_cyclic (a M r : ℕ) : BoseLift.IsCyclicBr {a} M r := by
  intro m n hm hn hmem hnem _
  have hm' : m = Multiset.replicate r a := Multiset.eq_replicate.mpr ⟨hm, by
    intro x hx
    simpa using hmem x hx⟩
  have hn' : n = Multiset.replicate r a := Multiset.eq_replicate.mpr ⟨hn, by
    intro x hx
    simpa using hnem x hx⟩
  exact hm'.trans hn'.symm

lemma f_pos {N r : ℕ} (hN : 0 < N) : 1 ≤ Erdos241.f N r := by
  have hs : ({1} : Finset ℕ) ⊆ Icc 1 N := by
    intro x hx
    simp only [mem_singleton] at hx
    subst x
    exact mem_Icc.mpr ⟨le_rfl, hN⟩
  have h := BoseBound.cyclic_card_le_f hs (singleton_cyclic 1 1 r)
  simpa using h

/-- The Bertrand lower bound in exact integer form, valid for every positive N. -/
theorem lt_twice_f_pow {N r : ℕ} (hr : 2 ≤ r) (hN : 0 < N) :
    N < (2 * Erdos241.f N r)^r := by
  by_cases hlarge : 2^r ≤ N
  · exact (Nat.nthRoot_lt_iff (by omega)).mp (floor_root_bertrand hr hlarge)
  · have htwo : 2 ≤ 2 * Erdos241.f N r := by
      have := f_pos (r := r) hN
      omega
    exact (lt_of_not_ge hlarge).trans_le (Nat.pow_le_pow_left htwo r)

/-- A uniform, explicit, unconditional real lower bound. -/
theorem root_lt_twice_f {N r : ℕ} (hr : 2 ≤ r) (hN : 2^r ≤ N) :
    scale r N < 2 * (Erdos241.f N r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  let t := Nat.nthRoot r N
  have hNat : t + 1 ≤ 2 * Erdos241.f N r := by
    have h := floor_root_bertrand hr hN
    omega
  have hNatR : ((t + 1 : ℕ) : ℝ) ≤ 2 * (Erdos241.f N r : ℝ) := by exact_mod_cast hNat
  have hltNat : N < (t + 1)^r := Nat.lt_pow_nthRoot_add_one hr0 N
  have hltR : (N : ℝ) < (((t + 1 : ℕ) : ℝ))^r := by exact_mod_cast hltNat
  have hroot : scale r N < ((t + 1 : ℕ) : ℝ) := by
    have hexp : (0 : ℝ) < (1 : ℝ) / (r : ℝ) := by positivity
    have h := Real.rpow_lt_rpow (show (0 : ℝ) ≤ (N : ℝ) by positivity) hltR hexp
    have hpow : (((t + 1 : ℕ) : ℝ)^r)^((1 : ℝ) / (r : ℝ)) = ((t + 1 : ℕ) : ℝ) := by
      simpa only [one_div] using
        (Real.pow_rpow_inv_natCast (x := ((t + 1 : ℕ) : ℝ)) (by positivity) hr0)
    simpa only [scale, hpow] using h
  exact hroot.trans_le hNatR

/-- The real bound in fact holds for every positive `N`, not just for large
inputs. -/
theorem root_lt_twice_f_all {N r : ℕ} (hr : 2 ≤ r) (hN : 0 < N) :
    scale r N < 2 * (Erdos241.f N r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hNat := lt_twice_f_pow hr hN
  have hR : (N : ℝ) < (((2 * Erdos241.f N r : ℕ) : ℝ))^r := by exact_mod_cast hNat
  have hexp : (0 : ℝ) < (1 : ℝ) / (r : ℝ) := by positivity
  have hroot := Real.rpow_lt_rpow (show (0 : ℝ) ≤ (N : ℝ) by positivity) hR hexp
  have hpow : (((2 * Erdos241.f N r : ℕ) : ℝ)^r)^((1 : ℝ) / (r : ℝ)) =
      ((2 * Erdos241.f N r : ℕ) : ℝ) := by
    simpa only [one_div] using
      (Real.pow_rpow_inv_natCast (x := ((2 * Erdos241.f N r : ℕ) : ℝ)) (by positivity) hr0)
  rw [hpow] at hroot
  simpa only [scale, Nat.cast_mul, Nat.cast_ofNat] using hroot

/-- Consequently the normalized ratio is greater than 1/2 at every positive input. -/
theorem ratio_gt_half {N r : ℕ} (hr : 2 ≤ r) (hN : 0 < N) :
    (1 / 2 : ℝ) < (Erdos241.f N r : ℝ) / scale r N := by
  have hbound := root_lt_twice_f_all hr hN
  apply (lt_div_iff₀ (scale_pos (r := r) hN)).2
  linarith

/-- Consequently the normalized ratio is eventually strictly greater than 1/2. -/
theorem eventually_ratio_gt_half {r : ℕ} (hr : 2 ≤ r) :
    ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) < (Erdos241.f N r : ℝ) / scale r N := by
  filter_upwards [eventually_ge_atTop (2^r), eventually_ge_atTop 1] with N hN hNpos
  have hscale := scale_pos (r := r) (by omega : 0 < N)
  have hbound := root_lt_twice_f hr hN
  apply (lt_div_iff₀ hscale).2
  linarith

/-- The standard relative prime-gap assertion, written as a hypothesis rather
than postulated: every sufficiently large real `x` admits a prime in
`[(1-ε)x,x]`. -/
def RelativePrimeGaps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ p : ℕ, p.Prime ∧ (1 - ε) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x

/-- Conditional analytic bridge: *if* relative prime gaps are `o(x)`, then
the normalized Bose–Chowla lower limit is at least 1, for every `r ≥ 2`.
The theorem makes the prime-gap premise explicit and assumes no conjecture
about `Erdos241.f`. -/
theorem eventual_lower_one_of_prime_gaps (hgap : RelativePrimeGaps) {r : ℕ}
    (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * scale r N ≤ (Erdos241.f N r : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hroot := scale_tendsto r (by omega)
  filter_upwards [hroot.eventually (hgap ε hε)] with N hN
  obtain ⟨p, hp, hl, hu⟩ := hN
  have hp_powR : (p : ℝ)^r ≤ (N : ℝ) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (p : ℝ) by positivity) hu r
    simpa only [scale_pow r N hr0] using h
  have hp_pow : p^r ≤ N := by exact_mod_cast hp_powR
  have hp_sub : p^r - 1 ≤ N := by omega
  have hp_f : p ≤ Erdos241.f N r :=
    (BoseBound.bose_chowla_lower_bound hp.isPrimePow hr).trans (f_mono hp_sub)
  exact hl.trans (by exact_mod_cast hp_f)

/-- Ratio form of the conditional asymptotic lower bound. -/
theorem eventually_ratio_one_of_prime_gaps (hgap : RelativePrimeGaps) {r : ℕ}
    (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 - ε) ≤ (Erdos241.f N r : ℝ) / scale r N := by
  filter_upwards [eventual_lower_one_of_prime_gaps hgap hr ε hε, eventually_ge_atTop 1]
    with N hN hpos
  exact (le_div_iff₀ (scale_pos (r := r) (by omega))).2 hN

#print axioms scale_pow
#print axioms scale_tendsto
#print axioms f_mono
#print axioms bose_strict_root
#print axioms frequently_ratio_gt_one
#print axioms floor_root_bertrand
#print axioms f_pos
#print axioms lt_twice_f_pow
#print axioms root_lt_twice_f
#print axioms root_lt_twice_f_all
#print axioms ratio_gt_half
#print axioms eventually_ratio_gt_half
#print axioms eventual_lower_one_of_prime_gaps
#print axioms eventually_ratio_one_of_prime_gaps

end BoseAsymptotic
