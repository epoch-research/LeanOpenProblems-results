import Mathlib
import Submission.StrongBounds

/-!
# Westzynthius for the exact Erdős 5 specification

This project-compatible module combines the independently checked greedy,
medium-sieve, and final covering arguments. It uses the previously checked CRT
cover reduction and elementary Chebyshev bound from `Submission.StrongBounds`.
It imports the specification only for its definitions and does not use either
admitted target declaration. In particular, the result neither proves the
universal finite-limit conjecture nor establishes the limit point 0.

The complete standalone proof, with no `Submission` import, is
`/workspace/Erdos5_WestzynthiusStandalone.lean`. Internal namespaces here are
renamed so that the independent split modules and standalone bundle coexist.
-/

/-
# A finite greedy residue sieve

This independent file develops a finite combinatorial sieve and the fact that
its prime-density factor can be made arbitrarily small.  It imports no
`Submission` module and does not assume a prime-gap theorem.
-/

open Filter Finset Real Set
open scoped Topology BigOperators

namespace Erdos5ProjectGreedySieve

/-- For one modulus, one residue class captures at least the average number
of elements of an arbitrary finite set.  The surviving cardinality is at
most the natural density factor `(1-1/p)` times the original cardinality. -/
theorem one_residue_sieve (S : Finset ℕ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ R : Finset ℕ, R ⊆ S ∧ ∃ a : ℕ,
      (∀ i ∈ S, i ∈ R ∨ p ∣ a + i) ∧
      (R.card : ℝ) ≤ (S.card : ℝ) * (1 - 1 / (p : ℝ)) := by
  classical
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hmaps : ∀ i ∈ S, i % p ∈ Finset.range p := by
    intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp0)
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp0⟩
  have havg : (Finset.range p).card • ((S.card : ℝ) / p) ≤ (S.card : ℝ) := by
    simp only [Finset.card_range, nsmul_eq_mul]
    field_simp
    exact le_rfl
  obtain ⟨r, hr, hbucket⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (M := ℝ) (s := S) (t := Finset.range p) (f := fun i : ℕ => i % p)
      (b := (S.card : ℝ) / p) hmaps hne havg
  have hrp : r < p := Finset.mem_range.mp hr
  let R : Finset ℕ := S.filter (fun i => i % p ≠ r)
  let a : ℕ := (p - 1) * r
  have hdiv (i : ℕ) (hi : i % p = r) : p ∣ a + i := by
    have hmod : i ≡ r [MOD p] := by
      change i % p = r % p
      rw [Nat.mod_eq_of_lt hrp]
      exact hi
    have heq : (p - 1) * r + r = p * r := by
      calc
        _ = ((p - 1) + 1) * r := by simp [Nat.add_mul]
        _ = p * r := by rw [Nat.sub_add_cancel hp]
    have hbase : p ∣ a + r := by
      dsimp [a]
      rw [heq]
      exact dvd_mul_right p r
    exact Nat.modEq_zero_iff_dvd.1 ((hmod.add_left a).trans hbase.modEq_zero_nat)
  refine ⟨R, Finset.filter_subset _ _, a, ?_, ?_⟩
  · intro i hi
    by_cases hir : i % p = r
    · exact Or.inr (hdiv i hir)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hir⟩)
  · have hcard : ((S.filter (fun i => i % p = r)).card : ℝ) + (R.card : ℝ) = S.card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun i => i % p = r))
    have hR : (R.card : ℝ) ≤ (S.card : ℝ) - (S.card : ℝ) / p := by linarith
    calc
      _ ≤ (S.card : ℝ) - (S.card : ℝ) / p := hR
      _ = (S.card : ℝ) * (1 - 1 / (p : ℝ)) := by ring

/-- A finite greedy sieve: one class for each modulus leaves at most the
product of the individual density factors.  No distribution assumption on
`S` is needed. -/
theorem finite_greedy_sieve (S P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    ∃ R : Finset ℕ, R ⊆ S ∧ ∃ a : ℕ → ℕ,
      (∀ i ∈ S, i ∈ R ∨ ∃ p ∈ P, p ∣ a p + i) ∧
      (R.card : ℝ) ≤ (S.card : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
      refine ⟨S, Finset.Subset.rfl, (fun _ => 0), ?_, ?_⟩
      · intro i hi
        exact Or.inl hi
      · simp
  | @insert p P hp ih =>
      have hp1 : 1 ≤ p := hP p (Finset.mem_insert_self _ _)
      have hP' : ∀ q ∈ P, 1 ≤ q := by
        intro q hq
        exact hP q (Finset.mem_insert_of_mem hq)
      obtain ⟨S₁, hS₁, a, ha, hcard⟩ := ih S hP'
      obtain ⟨R, hR, b, hb, hcardb⟩ := one_residue_sieve S₁ p hp1
      let a' : ℕ → ℕ := Function.update a p b
      have hfactor : 0 ≤ 1 - 1 / (p : ℝ) := by
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
        have hp0 : (0 : ℝ) < p := by linarith
        have : (1 : ℝ) / p ≤ 1 := (div_le_one hp0).2 hpR
        linarith
      refine ⟨R, hR.trans hS₁, a', ?_, ?_⟩
      · intro i hi
        rcases ha i hi with hi₁ | ⟨q, hq, hd⟩
        · rcases hb i hi₁ with hiR | hd
          · exact Or.inl hiR
          · right
            refine ⟨p, Finset.mem_insert_self _ _, ?_⟩
            simpa [a'] using hd
        · right
          have hqp : q ≠ p := by
            intro h
            subst q
            exact hp hq
          refine ⟨q, Finset.mem_insert_of_mem hq, ?_⟩
          simpa [a', Function.update_of_ne hqp] using hd
      · calc
          (R.card : ℝ) ≤ (S₁.card : ℝ) * (1 - 1 / (p : ℝ)) := hcardb
          _ ≤ ((S.card : ℝ) * ∏ q ∈ P, (1 - 1 / (q : ℝ))) *
              (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hcard hfactor
          _ = (S.card : ℝ) * ∏ q ∈ insert p P, (1 - 1 / (q : ℝ)) := by
              rw [Finset.prod_insert hp]
              ring

/-- The product of the prime density factors can be made arbitrarily small.
Only divergence of the reciprocal-prime sum is needed, not Mertens' product
asymptotic. -/
theorem exists_small_prime_density (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℕ, ∏ p ∈ Nat.primesBelow z, (1 - 1 / (p : ℝ)) < ε := by
  classical
  let f : ℕ → ℝ := Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p)
  have hf (p : ℕ) : 0 ≤ f p := by
    dsimp [f]
    exact Set.indicator_nonneg (fun p _ => by positivity) p
  have hsum : Tendsto (fun n : ℕ => ∑ p ∈ Finset.range n, f p) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).1 not_summable_one_div_on_primes
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(∑ p ∈ Finset.range n, f p)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum)
  have hevent : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(∑ p ∈ Finset.range n, f p)) < ε :=
    hexp.eventually_lt_const hε
  obtain ⟨z, hz⟩ := hevent.exists
  have hsum' : (∑ p ∈ Finset.range z, f p) =
      ∑ p ∈ Nat.primesBelow z, (1 : ℝ) / p := by
    simp [f, Nat.primesBelow_eq_filter_range, Finset.sum_filter, Set.indicator_apply]
  have hprod : (∏ p ∈ Nat.primesBelow z, (1 - 1 / (p : ℝ))) ≤
      Real.exp (-(∑ p ∈ Nat.primesBelow z, (1 : ℝ) / p)) := by
    calc
      _ ≤ ∏ p ∈ Nat.primesBelow z, Real.exp (-(1 / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hprime := Nat.prime_of_mem_primesBelow hp
          have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
          have hp0 : (0 : ℝ) < p := by linarith
          have hh : (1 : ℝ) / p ≤ 1 := (div_le_one hp0).2 hpR
          linarith
        · intro p hp
          have hh := Real.add_one_le_exp (-(1 / (p : ℝ)))
          linarith
      _ = _ := by rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  rw [hsum'] at hz
  exact ⟨z, hprod.trans_lt hz⟩

#print axioms one_residue_sieve
#print axioms finite_greedy_sieve
#print axioms exists_small_prime_density

end Erdos5ProjectGreedySieve


/-
# An elementary medium-prime sieve estimate

After eliminating multiples of primes from `z` through `t`, each survivor
up to `H` is either `z`-smooth or is a multiple of a prime above `t` by a
small multiplier.  This module imports no specification or target result.
-/

open Filter Finset Real Set
open scoped Topology BigOperators Asymptotics

namespace Erdos5ProjectMediumSieve

/-- Points left after deleting the zero residue for primes `z ≤ p ≤ t`. -/
noncomputable def mediumSurvivors (z t H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 H).filter fun i =>
    ∀ p ∈ Nat.primesLE t \ Nat.primesBelow z, ¬ p ∣ i

/-- A medium-sieve survivor is either smooth, or has the form `m*p` with
`m ≤ L` and `p` prime, provided `H ≤ L*t`. -/
theorem medium_survivors_card_le (z t H L : ℕ) (ht : 0 < t) (hH : H ≤ L * t) :
    (mediumSurvivors z t H).card ≤
      2 ^ (Nat.primesBelow z).card * Nat.sqrt H + (L + 1) * Nat.primeCounting H := by
  classical
  let A : Finset ℕ := Nat.smoothNumbersUpTo H z
  let B : Finset ℕ := ((Finset.range (L + 1)) ×ˢ Nat.primesLE H).image
    (fun mp : ℕ × ℕ => mp.1 * mp.2)
  have hsub : mediumSurvivors z t H ⊆ A ∪ B := by
    intro i hi
    have hi' : i ∈ Finset.Icc 1 H ∧
        ∀ p ∈ Nat.primesLE t \ Nat.primesBelow z, ¬ p ∣ i := by
      simpa [mediumSurvivors] using hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi'.1).1
    have hiH : i ≤ H := (Finset.mem_Icc.mp hi'.1).2
    by_cases hex : ∃ p, p.Prime ∧ t < p ∧ p ∣ i
    · obtain ⟨p, hp, htp, hpi⟩ := hex
      have hpH : p ≤ H := (Nat.le_of_dvd (by omega) hpi).trans hiH
      obtain ⟨m, hm⟩ := hpi
      have hmL : m ≤ L := by
        by_contra hh
        have hLm : L + 1 ≤ m := by omega
        have htp' : t + 1 ≤ p := by omega
        have hmult := Nat.mul_le_mul hLm htp'
        have hlower : L * t < (L + 1) * (t + 1) := by nlinarith
        rw [hm] at hiH
        nlinarith [hH, hmult, hlower]
      apply Finset.mem_union_right A
      refine Finset.mem_image.mpr ⟨(m, p), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Nat.mem_primesLE.mpr ⟨hpH, hp⟩⟩
      · simpa [Nat.mul_comm] using hm.symm
    · apply Finset.mem_union_left B
      apply Nat.mem_smoothNumbersUpTo.mpr
      refine ⟨hiH, Nat.mem_smoothNumbers'.mpr ?_⟩
      intro p hp hpi
      by_contra hnot
      have hzp : z ≤ p := by omega
      have hpt : p ≤ t := by
        by_contra hnot'
        exact hex ⟨p, hp, by omega, hpi⟩
      have hpmed : p ∈ Nat.primesLE t \ Nat.primesBelow z := by
        apply Finset.mem_sdiff.mpr
        exact ⟨Nat.mem_primesLE.mpr ⟨hpt, hp⟩, by
          intro hmem
          have := Nat.lt_of_mem_primesBelow hmem
          omega⟩
      exact hi'.2 p hpmed hpi
  have hA : A.card ≤ 2 ^ (Nat.primesBelow z).card * Nat.sqrt H :=
    Nat.smoothNumbersUpTo_card_le H z
  have hB : B.card ≤ (L + 1) * Nat.primeCounting H := by
    calc
      _ ≤ ((Finset.range (L + 1)) ×ˢ Nat.primesLE H).card := Finset.card_image_le
      _ = _ := by simp [Nat.primesLE_card_eq_primeCounting]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB))

/-- The scale on which the elementary Chebyshev bounds count primes. -/
noncomputable def primeScale (n : ℕ) : ℝ := (n : ℝ) ^ 2 / Real.log n

/-- Chebyshev's elementary lower and upper bounds give a positive proportion
of `n²/log n` primes in the interval `(n²,16n²]`. -/
theorem eventually_many_reserved_primes :
    ∀ᶠ n : ℕ in atTop,
      (Real.log 2 / 2) * primeScale n ≤
        ((Nat.primesLE (16 * n ^ 2) \ Nat.primesLE (n ^ 2)).card : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  have hnT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsquareT : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
    simpa only [pow_two] using hnT.atTop_mul_atTop₀ hnT
  have hsquare16T : Tendsto (fun n : ℕ => 16 * (n : ℝ) ^ 2) atTop atTop :=
    hsquareT.const_mul_atTop (by norm_num)
  have hlow := hsquare16T.eventually Erdos5BoundsLogNorm.pi_lower
  have hupp := hsquareT.eventually (Chebyshev.eventually_primeCounting_le hlog2)
  filter_upwards [hlow, hupp, eventually_ge_atTop 4] with n hlow hupp hn
  let t : ℕ := n ^ 2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have htpos : (0 : ℝ) < t := by dsimp [t]; positivity
  have ht1 : (1 : ℝ) < t := by dsimp [t]; push_cast; nlinarith
  have hlogt : 0 < Real.log (t : ℝ) := Real.log_pos ht1
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have ht16 : (16 : ℝ) ≤ t := by dsimp [t]; push_cast; nlinarith
  have hlog16le : Real.log (16 : ℝ) ≤ Real.log (t : ℝ) :=
    Real.log_le_log (by norm_num) ht16
  have hlog16t : 0 < Real.log (16 * (t : ℝ)) := Real.log_pos (by nlinarith)
  have hlogbound : Real.log (16 * (t : ℝ)) ≤ 2 * Real.log (t : ℝ) := by
    rw [Real.log_mul (by norm_num) htpos.ne']
    linarith
  have heq16 : (16 : ℝ) * (n : ℝ) ^ 2 = ((16 * n ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have heqsq : (n : ℝ) ^ 2 = ((n ^ 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [heq16, Nat.floor_natCast] at hlow
  rw [heqsq, Nat.floor_natCast] at hupp
  have hπlow : (Real.log 2 / 2) * (16 * (t : ℝ)) /
      Real.log (16 * (t : ℝ)) ≤ (Nat.primeCounting (16 * t) : ℝ) := by
    simpa only [t, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hlow
  have hπupp : (Nat.primeCounting t : ℝ) ≤
      (3 * Real.log 2) * (t : ℝ) / Real.log (t : ℝ) := by
    have hh : (Nat.primeCounting t : ℝ) ≤
        (Real.log 4 + Real.log 2) * (t : ℝ) / Real.log (t : ℝ) := by
      simpa only [t, Nat.cast_pow] using hupp
    rw [hlog4] at hh
    convert hh using 1; ring
  have hmainlow : 4 * Real.log 2 * (t : ℝ) / Real.log (t : ℝ) ≤
      (Nat.primeCounting (16 * t) : ℝ) := by
    have hh := div_le_div_of_nonneg_left
      (show 0 ≤ 8 * Real.log 2 * (t : ℝ) by positivity) hlog16t hlogbound
    have heq : 8 * Real.log 2 * (t : ℝ) / (2 * Real.log (t : ℝ)) =
        4 * Real.log 2 * (t : ℝ) / Real.log (t : ℝ) := by ring
    rw [heq] at hh
    have heq' : 8 * Real.log 2 * (t : ℝ) / Real.log (16 * (t : ℝ)) =
        (Real.log 2 / 2) * (16 * (t : ℝ)) / Real.log (16 * (t : ℝ)) := by ring
    rw [heq'] at hh
    exact hh.trans hπlow
  have hsubset : Nat.primesLE t ⊆ Nat.primesLE (16 * t) :=
    Nat.primesLE_mono (by omega)
  have hcard : (((Nat.primesLE (16 * t) \ Nat.primesLE t).card : ℝ) +
      Nat.primeCounting t) = Nat.primeCounting (16 * t) := by
    have hh := Finset.card_sdiff_add_card (Nat.primesLE (16 * t)) (Nat.primesLE t)
    rw [Finset.union_eq_left.mpr hsubset, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting] at hh
    exact_mod_cast hh
  have hreserve : Real.log 2 * (t : ℝ) / Real.log (t : ℝ) ≤
      ((Nat.primesLE (16 * t) \ Nat.primesLE t).card : ℝ) := by
    have hl : 4 * (Real.log 2 * (t : ℝ) / Real.log (t : ℝ)) ≤
        (Nat.primeCounting (16 * t) : ℝ) := by
      convert hmainlow using 1; ring
    have hu : (Nat.primeCounting t : ℝ) ≤
        3 * (Real.log 2 * (t : ℝ) / Real.log (t : ℝ)) := by
      convert hπupp using 1; ring
    linarith only [hl, hu, hcard]
  have hlogt_eq : Real.log (t : ℝ) = 2 * Real.log (n : ℝ) := by
    dsimp [t]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  change (Real.log 2 / 2) * ((n : ℝ) ^ 2 / Real.log n) ≤
    ((Nat.primesLE (16 * t) \ Nat.primesLE t).card : ℝ)
  rw [hlogt_eq] at hreserve
  dsimp [t] at hreserve
  push_cast at hreserve
  have heq : Real.log 2 * (n : ℝ) ^ 2 / (2 * Real.log n) =
      (Real.log 2 / 2) * ((n : ℝ) ^ 2 / Real.log n) := by ring
  rw [heq] at hreserve
  exact hreserve

/-- A constant controlling the large-prime part of the medium-sieve count. -/
noncomputable def primeCoefficient (K : ℕ) : ℝ :=
  ((17 * K + 1 : ℕ) : ℝ) * (3 * Real.log 2 * ((17 * K : ℕ) : ℝ))

/-- A constant controlling the fixed-smooth-number part of the count. -/
noncomputable def smoothCoefficient (K z : ℕ) : ℝ :=
  (2 : ℝ) ^ (Nat.primesBelow z).card * ((17 * K : ℕ) : ℝ)

/-- With `K` and `z` fixed, the medium-sieve survivors have at most a
constant multiple of `n²/log n` elements, plus an `O(n)` smooth-number term. -/
theorem eventually_medium_survivors_le (K z : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      ((mediumSurvivors z (n ^ 2) (K * (16 * n ^ 2 + 1))).card : ℝ) ≤
        primeCoefficient K * primeScale n + smoothCoefficient K z * n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  let L : ℕ := 17 * K
  have hL : 0 < L := by dsimp [L]; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hnT : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsquareT : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
    simpa only [pow_two] using hnT.atTop_mul_atTop₀ hnT
  have hLT : Tendsto (fun n : ℕ => (L : ℝ) * (n : ℝ) ^ 2) atTop atTop :=
    hsquareT.const_mul_atTop hLR
  have hupp := hLT.eventually (Chebyshev.eventually_primeCounting_le hlog2)
  filter_upwards [hupp, eventually_ge_atTop 2] with n hupp hn
  let t : ℕ := n ^ 2
  let H : ℕ := K * (16 * t + 1)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := ht
  have hH : H ≤ L * t := by
    have hh : 16 * t + 1 ≤ 17 * t := by omega
    have hh' := Nat.mul_le_mul_left K hh
    dsimp [H, L]
    nlinarith
  have hHsqr : H ≤ (L * n) ^ 2 := by
    calc
      _ ≤ L * t := hH
      _ ≤ (L * L) * t := Nat.mul_le_mul_right t (Nat.le_mul_self L)
      _ = (L * n) ^ 2 := by dsimp [t]; ring
  have hsqrt : Nat.sqrt H ≤ L * n := by
    have hh := Nat.sqrt_le_sqrt hHsqr
    simpa only [Nat.sqrt_eq'] using hh
  have hnt : n ≤ t := by dsimp [t]; nlinarith
  have htLt : t ≤ L * t := Nat.le_mul_of_pos_left _ hL
  have hnLt : n ≤ L * t := hnt.trans htLt
  have hnLtR : (n : ℝ) ≤ ((L * t : ℕ) : ℝ) := by exact_mod_cast hnLt
  have hlogLt : Real.log (n : ℝ) ≤ Real.log ((L * t : ℕ) : ℝ) :=
    Real.log_le_log hnpos hnLtR
  have heqLt : (L : ℝ) * (n : ℝ) ^ 2 = ((L * t : ℕ) : ℝ) := by
    dsimp [t]
    push_cast
    ring
  rw [heqLt, Nat.floor_natCast] at hupp
  have hpi_raw : (Nat.primeCounting (L * t) : ℝ) ≤
      (3 * Real.log 2) * ((L * t : ℕ) : ℝ) / Real.log ((L * t : ℕ) : ℝ) := by
    rw [hlog4] at hupp
    convert hupp using 1; ring
  have hratio : ((L * t : ℕ) : ℝ) / Real.log ((L * t : ℕ) : ℝ) ≤
      ((L * t : ℕ) : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogn hlogLt
  have hpiH : (Nat.primeCounting H : ℝ) ≤
      (3 * Real.log 2 * (L : ℝ)) * primeScale n := by
    have hπmono : (Nat.primeCounting H : ℝ) ≤ Nat.primeCounting (L * t) := by
      exact_mod_cast Nat.monotone_primeCounting hH
    calc
      _ ≤ (Nat.primeCounting (L * t) : ℝ) := hπmono
      _ ≤ (3 * Real.log 2) * (((L * t : ℕ) : ℝ) /
          Real.log ((L * t : ℕ) : ℝ)) := by
        convert hpi_raw using 1; ring
      _ ≤ (3 * Real.log 2) * (((L * t : ℕ) : ℝ) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (3 * Real.log 2 * (L : ℝ)) * primeScale n := by
        dsimp [primeScale, t]
        push_cast
        ring
  have hf := medium_survivors_card_le z t H L ht hH
  have hfR : ((mediumSurvivors z t H).card : ℝ) ≤
      (2 : ℝ) ^ (Nat.primesBelow z).card * (Nat.sqrt H : ℝ) +
        ((L + 1 : ℕ) : ℝ) * (Nat.primeCounting H : ℝ) := by
    exact_mod_cast hf
  have hsqrtR : (Nat.sqrt H : ℝ) ≤ (L : ℝ) * (n : ℝ) := by exact_mod_cast hsqrt
  have hsm := mul_le_mul_of_nonneg_left hsqrtR
    (show 0 ≤ (2 : ℝ) ^ (Nat.primesBelow z).card by positivity)
  have hpr := mul_le_mul_of_nonneg_left hpiH (show 0 ≤ ((L + 1 : ℕ) : ℝ) by positivity)
  change ((mediumSurvivors z t H).card : ℝ) ≤
    primeCoefficient K * primeScale n + smoothCoefficient K z * n
  calc
    _ ≤ (2 : ℝ) ^ (Nat.primesBelow z).card * (Nat.sqrt H : ℝ) +
        ((L + 1 : ℕ) : ℝ) * (Nat.primeCounting H : ℝ) := hfR
    _ ≤ (2 : ℝ) ^ (Nat.primesBelow z).card * ((L : ℝ) * (n : ℝ)) +
        ((L + 1 : ℕ) : ℝ) * ((3 * Real.log 2 * (L : ℝ)) * primeScale n) :=
          add_le_add hsm hpr
    _ = _ := by dsimp [primeCoefficient, smoothCoefficient, L]; push_cast; ring

/-- The fixed smooth-number contribution is eventually smaller than half
of the reserve-prime lower bound. -/
theorem eventually_smooth_term_small (K z : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      smoothCoefficient K z * (n : ℝ) ≤ (Real.log 2 / 4) * primeScale n := by
  let C : ℝ := smoothCoefficient K z
  have hC : 0 ≤ C := by
    dsimp [C, smoothCoefficient]
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.log 2 / (8 * (C + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hceq : c * (8 * (C + 1)) = Real.log 2 := by dsimp [c]; field_simp
  have hcoef : C * c ≤ Real.log 2 / 4 := by
    nlinarith [mul_nonneg hC hc.le]
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤ c * ‖(n : ℝ)‖ :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (Real.isLittleO_log_id_atTop.bound hc)
  filter_upwards [hsmall, eventually_ge_atTop 2] with n hs hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogn.le, abs_of_nonneg hnpos.le] at hs
  have hscaled := mul_le_mul_of_nonneg_left hs hC
  have hcoefn := mul_le_mul_of_nonneg_right hcoef hnpos.le
  have hlogsmall : C * Real.log (n : ℝ) ≤ (Real.log 2 / 4) * (n : ℝ) := by
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hlogsmall hnpos.le
  have hgoal : C * (n : ℝ) ≤ ((Real.log 2 / 4) * (n : ℝ) ^ 2) / Real.log n := by
    apply (le_div_iff₀ hlogn).2
    nlinarith
  change C * (n : ℝ) ≤ (Real.log 2 / 4) * ((n : ℝ) ^ 2 / Real.log n)
  convert hgoal using 1; ring

#print axioms medium_survivors_card_le
#print axioms eventually_many_reserved_primes
#print axioms eventually_medium_survivors_le
#print axioms eventually_smooth_term_small

end Erdos5ProjectMediumSieve


/-
# An elementary sieve proof of Westzynthius' theorem

This file is independent of `Submission`.  It combines a finite greedy sieve,
an elementary smooth-number count, Chebyshev bounds for prime counts, and the
CRT reduction.  No prime number theorem or target theorem is assumed.
-/

open Filter Finset Real Set
open scoped Topology BigOperators

namespace Erdos5ProjectWestzynthius

open Erdos5ProjectCoverReduction Erdos5ProjectGreedySieve Erdos5ProjectMediumSieve

/-- The density factor for a finite set of primes is nonnegative. -/
theorem prime_density_nonneg (z : ℕ) :
    0 ≤ ∏ p ∈ Nat.primesBelow z, (1 - 1 / (p : ℝ)) := by
  apply Finset.prod_nonneg
  intro p hp
  have hprime := Nat.prime_of_mem_primesBelow hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
  have hppos : (0 : ℝ) < p := by linarith
  have hh : (1 : ℝ) / p ≤ 1 := (div_le_one hppos).2 hp1
  linarith

/-- For every fixed multiple, residue classes of primes up to arbitrarily
large cutoffs cover a whole interval of that length. -/
theorem superlinear_prime_covers : SuperlinearPrimeCovers := by
  classical
  intro K Y
  let K' : ℕ := K + 1
  have hK : 1 ≤ K' := by dsimp [K']; omega
  let A : ℝ := primeCoefficient K'
  have hA : 0 ≤ A := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [A, primeCoefficient]
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε : ℝ := min 1 (Real.log 2 / (4 * (A + 1)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨z, hz⟩ := exists_small_prime_density ε hε
  let δ : ℝ := ∏ p ∈ Nat.primesBelow z, (1 - 1 / (p : ℝ))
  have hδ : δ < ε := hz
  have hδ0 : 0 ≤ δ := prime_density_nonneg z
  have hδ1 : δ ≤ 1 := (le_of_lt hδ).trans (min_le_left _ _)
  have hδA : δ * A ≤ Real.log 2 / 4 := by
    have hδeps : δ ≤ Real.log 2 / (4 * (A + 1)) :=
      (le_of_lt hδ).trans (min_le_right _ _)
    have hden : 0 < 4 * (A + 1) := by positivity
    have hmain := (le_div_iff₀ hden).1 hδeps
    nlinarith
  have hgood : ∀ᶠ n : ℕ in atTop,
      (Real.log 2 / 2) * primeScale n ≤
          ((Nat.primesLE (16 * n ^ 2) \ Nat.primesLE (n ^ 2)).card : ℝ) ∧
      ((mediumSurvivors z (n ^ 2) (K' * (16 * n ^ 2 + 1))).card : ℝ) ≤
          A * primeScale n + smoothCoefficient K' z * n ∧
      smoothCoefficient K' z * (n : ℝ) ≤ (Real.log 2 / 4) * primeScale n ∧
      max (max Y z) 2 ≤ n := by
    filter_upwards [eventually_many_reserved_primes, eventually_medium_survivors_le K' z hK,
      eventually_smooth_term_small K' z, eventually_ge_atTop (max (max Y z) 2)]
      with n hreserve hmedium hsmooth hn
    exact ⟨hreserve, hmedium, hsmooth, hn⟩
  obtain ⟨n, hreserve, hmedium, hsmooth, hn⟩ := hgood.exists
  let t : ℕ := n ^ 2
  let y : ℕ := 16 * t
  let H : ℕ := K' * (y + 1)
  let S : Finset ℕ := mediumSurvivors z t H
  let T : Finset ℕ := Nat.primesLE y \ Nat.primesLE t
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnY : Y ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hnz : z ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hnt : n ≤ t := by dsimp [t]; nlinarith
  have hzt : z ≤ t := hnz.trans hnt
  have hty : t ≤ y := by dsimp [y]; omega
  have hYy : Y ≤ y := hnY.trans (hnt.trans hty)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < n by omega))
  have hscale : 0 ≤ primeScale n := by dsimp [primeScale]; positivity
  have hC : 0 ≤ smoothCoefficient K' z := by dsimp [smoothCoefficient]; positivity
  have hCn : 0 ≤ smoothCoefficient K' z * (n : ℝ) := by positivity
  change (Real.log 2 / 2) * primeScale n ≤ (T.card : ℝ) at hreserve
  change (S.card : ℝ) ≤ A * primeScale n + smoothCoefficient K' z * n at hmedium
  have hsmallprimes : ∀ p ∈ Nat.primesBelow z, 1 ≤ p := by
    intro p hp
    exact (Nat.prime_of_mem_primesBelow hp).one_le
  obtain ⟨R, hRS, a, ha, hRcard⟩ :=
    finite_greedy_sieve S (Nat.primesBelow z) hsmallprimes
  change (R.card : ℝ) ≤ (S.card : ℝ) * δ at hRcard
  have hRle : (R.card : ℝ) ≤ (Real.log 2 / 2) * primeScale n := by
    have hmul := mul_le_mul_of_nonneg_right hmedium hδ0
    have hprime := mul_le_mul_of_nonneg_right hδA hscale
    have hsmooth' := mul_le_mul_of_nonneg_right hδ1 hCn
    calc
      _ ≤ (S.card : ℝ) * δ := hRcard
      _ ≤ (A * primeScale n + smoothCoefficient K' z * n) * δ := hmul
      _ = (δ * A) * primeScale n + δ * (smoothCoefficient K' z * n) := by ring
      _ ≤ (Real.log 2 / 4) * primeScale n + smoothCoefficient K' z * n := by
        simpa using add_le_add hprime hsmooth'
      _ ≤ (Real.log 2 / 4) * primeScale n + (Real.log 2 / 4) * primeScale n := by
        simpa only [add_comm] using add_le_add_left hsmooth ((Real.log 2 / 4) * primeScale n)
      _ = (Real.log 2 / 2) * primeScale n := by ring
  have hcard : R.card ≤ T.card := by exact_mod_cast hRle.trans hreserve
  let b : ℕ → ℕ := fun p => if p ∈ Nat.primesBelow z then a p else 0
  have hT : ∀ p ∈ T, p.Prime ∧ p ≤ y := by
    intro p hp
    have hp' := (Finset.mem_sdiff.mp hp).1
    exact ⟨(Nat.mem_primesLE.mp hp').2, (Nat.mem_primesLE.mp hp').1⟩
  have hres : ∀ i : ℕ, 1 ≤ i → i ≤ H →
      i ∈ R ∨ ∃ p : ℕ, p.Prime ∧ p ≤ y ∧ p ∉ T ∧ p ∣ b p + i := by
    intro i hi hiH
    have hiIcc : i ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨hi, hiH⟩
    by_cases hiS : i ∈ S
    · rcases ha i hiS with hiR | ⟨p, hpP, hd⟩
      · exact Or.inl hiR
      · right
        have hpinfo := Nat.mem_primesBelow.mp hpP
        have hpt : p ≤ t := (le_of_lt hpinfo.1).trans hzt
        have hpnotT : p ∉ T := by
          intro hpT
          exact (Finset.mem_sdiff.mp hpT).2 (Nat.mem_primesLE.mpr ⟨hpt, hpinfo.2⟩)
        refine ⟨p, hpinfo.2, hpt.trans hty, hpnotT, ?_⟩
        simpa [b, hpP] using hd
    · have hnot : ¬ ∀ p ∈ Nat.primesLE t \ Nat.primesBelow z, ¬ p ∣ i := by
        intro hpass
        have hiS' : i ∈ S := by
          dsimp [S, mediumSurvivors]
          exact Finset.mem_filter.mpr ⟨hiIcc, hpass⟩
        exact hiS hiS'
      push Not at hnot
      obtain ⟨p, hpmed, hd⟩ := hnot
      have hpinfo := Finset.mem_sdiff.mp hpmed
      have hpt : p ≤ t := (Nat.mem_primesLE.mp hpinfo.1).1
      have hp : p.Prime := (Nat.mem_primesLE.mp hpinfo.1).2
      have hpnotT : p ∉ T := by
        intro hpT
        exact (Finset.mem_sdiff.mp hpT).2 hpinfo.1
      right
      refine ⟨p, hp, hpt.trans hty, hpnotT, ?_⟩
      simpa [b, hpinfo.2] using hd
  have hcover : PrimeCover y H := finish_cover_by_unused_primes y H b R T hT hres hcard
  have hlen : K * (y + 1) ≤ H := by
    dsimp [H, K']
    exact Nat.mul_le_mul_right _ (Nat.le_succ K)
  exact ⟨y, hYy, primeCover_mono le_rfl hlen hcover⟩

/-- Westzynthius: normalized gaps between consecutive primes exceed any real
bound arbitrarily far out, using `log n` normalization. -/
theorem normalized_gaps_cofinally_unbounded :
    ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      B < (primeGap n : ℝ) / Real.log (n : ℝ) :=
  superlinear_covers_imply_unbounded superlinear_prime_covers

/-- The extended-real limsup of the normalized gaps is positive infinity. -/
theorem normalized_gaps_limsup_eq_top :
    Filter.limsup (fun n : ℕ =>
      (((primeGap n : ℝ) / Real.log (n : ℝ)) : EReal)) atTop = ⊤ := by
  let u : ℕ → EReal := fun n => (((primeGap n : ℝ) / Real.log (n : ℝ)) : EReal)
  have hall (B : ℝ) : (B : EReal) ≤ Filter.limsup u atTop := by
    apply Filter.le_limsup_of_frequently_le
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hgap⟩ := normalized_gaps_cofinally_unbounded B N
      exact ⟨n, hn, EReal.coe_le_coe_iff.2 hgap.le⟩
    · exact ⟨⊤, Filter.Eventually.of_forall (fun _ => le_top)⟩
  change Filter.limsup u atTop = ⊤
  by_contra htop
  have hbottom : Filter.limsup u atTop ≠ ⊥ := by
    intro hbot
    have h := hall 0
    rw [hbot] at h
    exact (not_le_of_gt (EReal.bot_lt_coe 0)) h
  have heq := EReal.coe_toReal htop hbottom
  have h := hall ((Filter.limsup u atTop).toReal + 1)
  have h' := h.trans_eq heq.symm
  have hr := EReal.coe_le_coe_iff.1 h'
  linarith

/-- A chosen witness to a normalized gap exceeding a prescribed bound. -/
noncomputable def choose_large_gap (B : ℝ) (N : ℕ) : ℕ :=
  Classical.choose (normalized_gaps_cofinally_unbounded B N)

theorem choose_large_gap_spec (B : ℝ) (N : ℕ) :
    N ≤ choose_large_gap B N ∧
      B < (primeGap (choose_large_gap B N) : ℝ) / Real.log (choose_large_gap B N : ℝ) :=
  Classical.choose_spec (normalized_gaps_cofinally_unbounded B N)

/-- Indices chosen recursively to be strictly increasing and to make the
normalized gaps exceed their position in the subsequence. -/
noncomputable def large_gap_indices : ℕ → ℕ
  | 0 => choose_large_gap 0 0
  | k + 1 => choose_large_gap (k + 1 : ℕ) (large_gap_indices k + 1)

theorem large_gap_indices_strictMono : StrictMono large_gap_indices := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (choose_large_gap_spec (k + 1 : ℕ) (large_gap_indices k + 1)).1
  change large_gap_indices k + 1 ≤ large_gap_indices (k + 1) at h
  omega

theorem large_gap_indices_large (k : ℕ) :
    (k : ℝ) < (primeGap (large_gap_indices k) : ℝ) / Real.log (large_gap_indices k : ℝ) := by
  cases k with
  | zero => simpa [large_gap_indices] using (choose_large_gap_spec 0 0).2
  | succ k =>
      simpa [large_gap_indices] using
        (choose_large_gap_spec (k + 1 : ℕ) (large_gap_indices k + 1)).2

/-- The normalized gaps tend to `+∞` along a strictly increasing sequence
of indices.  This is an explicit subsequential form of the limsup result. -/
theorem normalized_gaps_tendsto_atTop_along_subsequence :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun k => (primeGap (s k) : ℝ) / Real.log (s k : ℝ)) atTop atTop := by
  refine ⟨large_gap_indices, large_gap_indices_strictMono, ?_⟩
  exact tendsto_atTop_mono (fun k => (large_gap_indices_large k).le) tendsto_natCast_atTop_atTop

#print axioms prime_density_nonneg
#print axioms superlinear_prime_covers
#print axioms normalized_gaps_cofinally_unbounded
#print axioms normalized_gaps_limsup_eq_top
#print axioms large_gap_indices_strictMono
#print axioms large_gap_indices_large
#print axioms normalized_gaps_tendsto_atTop_along_subsequence

end Erdos5ProjectWestzynthius

open Filter
open scoped Topology

namespace Erdos5

/-- Westzynthius in the exact specification's `log n` normalization. -/
theorem normalizedGap_cofinally_unbounded :
    ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < Erdos5.normalizedGap n :=
  Erdos5ProjectWestzynthius.normalized_gaps_cofinally_unbounded

/-- The extended-real limsup of the exact normalized gaps is `+∞`. -/
theorem normalizedGap_limsup_eq_top :
    Filter.limsup (fun n : ℕ => (Erdos5.normalizedGap n : EReal)) atTop = ⊤ :=
  Erdos5ProjectWestzynthius.normalized_gaps_limsup_eq_top

/-- The exact normalized gaps tend to `+∞` along strictly increasing indices. -/
theorem normalizedGap_tendsto_atTop_along_subsequence :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => Erdos5.normalizedGap (s i)) atTop atTop :=
  Erdos5ProjectWestzynthius.normalized_gaps_tendsto_atTop_along_subsequence

/-- The previously isolated superlinear-cover input is now proved. -/
theorem superlinear_prime_covers : Erdos5ProjectCoverReduction.SuperlinearPrimeCovers :=
  Erdos5ProjectWestzynthius.superlinear_prime_covers

#print axioms normalizedGap_cofinally_unbounded
#print axioms normalizedGap_limsup_eq_top
#print axioms normalizedGap_tendsto_atTop_along_subsequence
#print axioms superlinear_prime_covers

end Erdos5
