import Submission.Erdos975FiniteDivisor975
import Submission.Erdos975DyadicPigeonhole975
import Submission.Erdos975PrimeResidual975
import Submission.Erdos975PrimeIntervals975

/-!
# Smooth divisors, dyadic bands and coprime residuals

The parameters `N` and `r` are integral, while `L > 0` is a real upper bound
for the number of distinct prime factors.  This permits `L = (log log N)^2`
without changing the source cutoff `N^(1/(8L))` by rounding.
-/

open Finset
namespace Erdos975SmoothPrimeBand975

open Erdos975FiniteDivisor975 Erdos975DyadicPigeonhole975
  Erdos975PrimeResidual975 Erdos975PrimeIntervals975

/-- The source cutoff for the large-prime-power exceptional set. -/
noncomputable def primePowerThreshold (N : ℕ) (L : ℝ) : ℝ :=
  (N : ℝ) ^ (1 / (8 * L))

/-- There is no prime power `p^k`, `k ≥ 2`, above the cutoff, for any prime
`p` up to the square root of `N`. -/
def PowerRegular (N : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → p ^ 2 ≤ N → 2 ≤ k → p ^ k ∣ n →
    ((p ^ k : ℕ) : ℝ) < primePowerThreshold N L

/-- Distinct prime factors at or above the source cutoff. -/
noncomputable def largePrimeFactors (N : ℕ) (L : ℝ) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p ↦ primePowerThreshold N L ≤ (p : ℝ))

/-- The power-regularity condition is inherited by divisors. -/
theorem powerRegular_of_dvd {N n d : ℕ} {L : ℝ}
    (hn : PowerRegular N L n) (hd : d ∣ n) : PowerRegular N L d := by
  intro p k hp hpN hk hpd
  exact hn p k hp hpN hk (hpd.trans hd)

/-- Every large prime factor of a regular `N^(1/r)`-smooth number, `r ≥ 2`,
appears to exponent exactly one.  This is the key to the coprime residual. -/
theorem large_prime_factorization_eq_one (N r n : ℕ) (L : ℝ)
    (hr : 2 ≤ r) (hn : n ≠ 0) (hregular : PowerRegular N L n)
    (hsmooth : ∀ p ∈ n.primeFactors, p ^ r ≤ N)
    {p : ℕ} (hp : p ∈ largePrimeFactors N L n) : n.factorization p = 1 := by
  have hp' := Finset.mem_filter.mp hp
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp'.1).1
  have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp'.1).2.1
  have hepos : 0 < n.factorization p := hpprime.factorization_pos_of_dvd hn hpdvd
  have hp2 : p ^ 2 ≤ N :=
    (Nat.pow_le_pow_right hpprime.pos hr).trans (hsmooth p hp'.1)
  by_contra hne
  have he2 : 2 ≤ n.factorization p := by omega
  have hdvd : p ^ 2 ∣ n := (hpprime.pow_dvd_iff_le_factorization hn).mpr he2
  have hbound := hregular p 2 hpprime hp2 (by omega) hdvd
  have hpow : (p : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
    have hnat : p ≤ p ^ 2 := by nlinarith [hpprime.two_le]
    exact_mod_cast hnat
  linarith [hp'.2]

/-- The prime-power contribution of the small primes is at most one eighth of
`log N`.  Since the number is at least `N^(1/4)`, its large simple prime
factors contribute at least one eighth of `log N`. -/
theorem large_prime_log_mass (N r n : ℕ) (L : ℝ) (hN : 2 ≤ N)
    (hr : 2 ≤ r) (hL : 0 < L) (hn : n ≠ 0)
    (hquarter : N ≤ n ^ 4) (hfew : (n.primeFactors.card : ℝ) ≤ L)
    (hregular : PowerRegular N L n)
    (hsmooth : ∀ p ∈ n.primeFactors, p ^ r ≤ N) :
    Real.log (N : ℝ) / 8 ≤ ∑ p ∈ largePrimeFactors N L n, Real.log (p : ℝ) := by
  classical
  let cut := primePowerThreshold N L
  let small := n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < cut)
  let large := largePrimeFactors N L n
  let contribution : ℕ → ℝ := fun p ↦ (n.factorization p : ℝ) * Real.log (p : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hcutlog : Real.log cut = Real.log (N : ℝ) / (8 * L) := by
    dsimp [cut, primePowerThreshold]
    rw [Real.log_rpow hNpos]
    ring
  have hsmallpoint : ∀ p ∈ small, contribution p ≤ Real.log cut := by
    intro p hp
    obtain ⟨hp, hpsmall⟩ := Finset.mem_filter.mp hp
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
    have hepos : 0 < n.factorization p := hpprime.factorization_pos_of_dvd hn hpdvd
    have hp2 : p ^ 2 ≤ N :=
      (Nat.pow_le_pow_right hpprime.pos hr).trans (hsmooth p hp)
    have hpow : ((p ^ n.factorization p : ℕ) : ℝ) < cut := by
      by_cases he : n.factorization p = 1
      · simpa [he] using hpsmall
      · have he2 : 2 ≤ n.factorization p := by omega
        have hdvd : p ^ n.factorization p ∣ n :=
          (hpprime.pow_dvd_iff_le_factorization hn).mpr le_rfl
        exact hregular p (n.factorization p) hpprime hp2 he2 hdvd
    have hpowpos : (0 : ℝ) < ((p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_pos hpprime.pos)
    have hlog := Real.log_le_log hpowpos hpow.le
    rw [Nat.cast_pow, Real.log_pow] at hlog
    exact hlog
  have hsmallcard : (small.card : ℝ) ≤ L := by
    have hc : small.card ≤ n.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
    exact (by exact_mod_cast hc : (small.card : ℝ) ≤ n.primeFactors.card) |>.trans hfew
  have hsmall_sum : (∑ p ∈ small, contribution p) ≤ Real.log (N : ℝ) / 8 := by
    calc
      (∑ p ∈ small, contribution p) ≤ (small.card : ℝ) * Real.log cut := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul small contribution (Real.log cut) hsmallpoint
      _ ≤ L * Real.log cut := by
        apply mul_le_mul_of_nonneg_right hsmallcard
        rw [hcutlog]
        positivity
      _ = Real.log (N : ℝ) / 8 := by
        rw [hcutlog]
        field_simp
  have hpart : (∑ p ∈ small, contribution p) + (∑ p ∈ large, contribution p) =
      ∑ p ∈ n.primeFactors, contribution p := by
    dsimp [small, large, largePrimeFactors, cut]
    simpa only [not_lt] using
      (Finset.sum_filter_add_sum_filter_not n.primeFactors
        (fun p : ℕ ↦ (p : ℝ) < primePowerThreshold N L) contribution)
  have htotal : (∑ p ∈ n.primeFactors, contribution p) = Real.log (n : ℝ) := by
    simpa only [Finsupp.sum, Nat.support_factorization, contribution] using
      (Real.log_nat_eq_sum_factorization n).symm
  have hlarge_eq : (∑ p ∈ large, contribution p) =
      ∑ p ∈ large, Real.log (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [contribution]
    rw [large_prime_factorization_eq_one N r n L hr hn hregular hsmooth hp]
    norm_num
  have hnlog : Real.log (N : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hqreal : (N : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hquarter
    have hlog := Real.log_le_log hNpos hqreal
    rw [Real.log_pow] at hlog
    norm_num at hlog ⊢
    exact hlog
  rw [htotal, hlarge_eq] at hpart
  change Real.log (N : ℝ) / 8 ≤ ∑ p ∈ large, Real.log (p : ℝ)
  linarith


/-- Lower endpoint of the `t`th dyadic logarithmic band. -/
noncomputable def bandBase (N r t : ℕ) : ℝ :=
  (N : ℝ) ^ (1 / ((r : ℝ) * (2 : ℝ) ^ t))

lemma bandBase_gt_one (N r t : ℕ) (hN : 2 ≤ N) (hr : 0 < r) :
    1 < bandBase N r t := by
  unfold bandBase
  apply Real.one_lt_rpow
  · exact_mod_cast hN
  · positivity

lemma log_bandBase (N r t : ℕ) (hN : 0 < N) :
    Real.log (bandBase N r t) = Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ t) := by
  unfold bandBase
  rw [Real.log_rpow (by exact_mod_cast hN : (0 : ℝ) < N)]
  ring

/-- The upper endpoint is exactly the square of the lower endpoint. -/
lemma log_bandBase_sq (N r j : ℕ) (hN : 0 < N) :
    Real.log ((bandBase N r (j + 1)) ^ 2) =
      Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ j) := by
  rw [Real.log_pow, log_bandBase N r (j + 1) hN, pow_succ]
  push_cast
  ring


/-- The exact dyadic upper endpoint, with no rounding of real roots. -/
theorem bandBase_sq_eq_dyadic_upper (N r j : ℕ) (hN : 0 < N) :
    (bandBase N r (j + 1)) ^ 2 =
      (N : ℝ) ^ (1 / ((r : ℝ) * (2 : ℝ) ^ j)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hypos : 0 < bandBase N r (j + 1) := by
    unfold bandBase
    exact Real.rpow_pos_of_pos hNpos _
  have hupperpos : 0 < (N : ℝ) ^ (1 / ((r : ℝ) * (2 : ℝ) ^ j)) :=
    Real.rpow_pos_of_pos hNpos _
  apply Real.log_injOn_pos (show (bandBase N r (j + 1)) ^ 2 ∈ Set.Ioi 0 from pow_pos hypos 2)
    (show (N : ℝ) ^ (1 / ((r : ℝ) * (2 : ℝ) ^ j)) ∈ Set.Ioi 0 from hupperpos)
  rw [log_bandBase_sq N r j hN, Real.log_rpow hNpos]
  ring

/-- Every prime whose `r`th power is at most `N` lies in one of the dyadic
bands of an `N^(1/r)`-smooth number, with a strict lower endpoint. -/
theorem prime_in_some_log_band (N r p : ℕ) (hN : 2 ≤ N) (hr : 0 < r)
    (hp : p.Prime) (hpsmooth : p ^ r ≤ N) :
    ∃ j : ℕ,
      Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (j + 1)) < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ j) := by
  let Q := Real.log (N : ℝ)
  let R := (r : ℝ)
  let w := Real.log (p : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQ : 0 < Q := Real.log_pos hNr
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hr
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hw : 0 < w := Real.log_pos hpR
  have hRq : R * w ≤ Q := by
    have hpr : (p : ℝ) ^ r ≤ (N : ℝ) := by exact_mod_cast hpsmooth
    have hlog := Real.log_le_log (by positivity : 0 < (p : ℝ) ^ r) hpr
    rw [Real.log_pow] at hlog
    exact hlog
  have hxpos : 0 < R * w / Q := div_pos (mul_pos hR hw) hQ
  have hxle : R * w / Q ≤ 1 := (div_le_one hQ).mpr hRq
  obtain ⟨j, hjlo, hjhi⟩ := exists_dyadic_interval (R * w / Q) hxpos hxle
  have hlo : Q / (R * (2 : ℝ) ^ (j + 1)) < w := by
    have hpow : 0 < (2 : ℝ) ^ (j + 1) := by positivity
    have hm : (1 / (2 : ℝ) ^ (j + 1)) * Q < R * w :=
      (lt_div_iff₀ hQ).mp hjlo
    apply (div_lt_iff₀ (mul_pos hR hpow)).mpr
    calc
      Q = ((1 / (2 : ℝ) ^ (j + 1)) * Q) * (2 : ℝ) ^ (j + 1) := by field_simp
      _ < (R * w) * (2 : ℝ) ^ (j + 1) := mul_lt_mul_of_pos_right hm hpow
      _ = w * (R * (2 : ℝ) ^ (j + 1)) := by ring
  have hhi : w ≤ Q / (R * (2 : ℝ) ^ j) := by
    have hpow : 0 < (2 : ℝ) ^ j := by positivity
    have hm : R * w ≤ (1 / (2 : ℝ) ^ j) * Q := (div_le_iff₀ hQ).mp hjhi
    apply (le_div_iff₀ (mul_pos hR hpow)).mpr
    calc
      w * (R * (2 : ℝ) ^ j) = (R * w) * (2 : ℝ) ^ j := by ring
      _ ≤ ((1 / (2 : ℝ) ^ j) * Q) * (2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right hm hpow.le
      _ = Q := by field_simp
  exact ⟨j, hlo, hhi⟩


/-- The finite smooth-number band extraction.  The chosen band is
`(N^(1/(r*2^t)), N^(1/(r*2^(t-1)))]`; the factorization is coprime, and
`r*2^(t-1) ≤ 8L` gives the required finite range of indices.  The selected
number of primes is exactly `⌊r*t/100⌋`. -/
theorem smooth_number_has_prime_band (N r n : ℕ) (L : ℝ)
    (hN : 2 ≤ N) (hr : 2 ≤ r) (hL : 0 < L) (hn : n ≠ 0) (hnN : n ≤ N)
    (hquarter : N ≤ n ^ 4) (hfew : (n.primeFactors.card : ℝ) ≤ L)
    (hregular : PowerRegular N L n)
    (hsmooth : ∀ p ∈ n.primeFactors, p ^ r ≤ N) :
    ∃ t : ℕ, 1 ≤ t ∧ (r : ℝ) * (2 : ℝ) ^ (t - 1) ≤ 8 * L ∧
      ∃ T ∈ (primeInterval (bandBase N r t) ((bandBase N r t) ^ 2)).powersetCard
          ((r * t) / 100),
        (∀ p ∈ T, bandBase N r t < (p : ℝ)) ∧
        ∃ u ∈ Ioc 0 N, (∏ p ∈ T, p).Coprime u ∧ n = (∏ p ∈ T, p) * u := by
  classical
  let G := largePrimeFactors N L n
  have hex (p : ℕ) : ∃ j : ℕ, p ∈ G →
      Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (j + 1)) < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ j) := by
    by_cases hp : p ∈ G
    · have hp' := Finset.mem_filter.mp hp
      have hpprime := (Nat.mem_primeFactors.mp hp'.1).1
      obtain ⟨j, hj⟩ := prime_in_some_log_band N r p hN (by omega) hpprime (hsmooth p hp'.1)
      exact ⟨j, fun _ ↦ hj⟩
    · exact ⟨0, fun hh ↦ (hp hh).elim⟩
  let index : ℕ → ℕ := fun p ↦ Classical.choose (hex p)
  have hindex (p : ℕ) (hp : p ∈ G) :
      Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (index p + 1)) < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ index p) :=
    Classical.choose_spec (hex p) hp
  have hQ : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hmass : Real.log (N : ℝ) / 8 ≤ ∑ p ∈ G, Real.log (p : ℝ) :=
    large_prime_log_mass N r n L hN hr hL hn hquarter hfew hregular hsmooth
  obtain ⟨j, hlarge⟩ := exists_large_geometric_fiber G index (fun p ↦ Real.log (p : ℝ))
    (r : ℝ) (Real.log (N : ℝ)) hR hQ (fun p hp ↦ (hindex p hp).2) hmass
  let fiber := G.filter (fun p ↦ index p = j)
  have hlarge' : (r : ℝ) * ((j : ℝ) + 1) / 100 < (fiber.card : ℝ) := hlarge
  have hfiberpos : 0 < fiber.card := by
    by_contra hh
    have hz : fiber.card = 0 := by omega
    simp [hz] at hlarge'
    have hnonneg : 0 ≤ (r : ℝ) * ((j : ℝ) + 1) / 100 := by positivity
    linarith
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hfiberpos
  have hp₀G : p₀ ∈ G := (Finset.mem_filter.mp hp₀).1
  have hp₀idx : index p₀ = j := (Finset.mem_filter.mp hp₀).2
  have hp₀large : primePowerThreshold N L ≤ (p₀ : ℝ) :=
    (Finset.mem_filter.mp hp₀G).2
  have hcutpos : 0 < primePowerThreshold N L := by
    unfold primePowerThreshold
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hcutlog : Real.log (primePowerThreshold N L) = Real.log (N : ℝ) / (8 * L) := by
    unfold primePowerThreshold
    rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < N))]
    ring
  have hp₀log : Real.log (N : ℝ) / (8 * L) ≤ Real.log (p₀ : ℝ) := by
    rw [← hcutlog]
    exact Real.log_le_log hcutpos hp₀large
  have hp₀upper : Real.log (p₀ : ℝ) ≤
      Real.log (N : ℝ) / ((r : ℝ) * (2 : ℝ) ^ j) := by
    simpa only [hp₀idx] using (hindex p₀ hp₀G).2
  have hjbound : (r : ℝ) * (2 : ℝ) ^ j ≤ 8 * L := by
    have hquot := hp₀log.trans hp₀upper
    have hmul := (div_le_div_iff₀ (show 0 < 8 * L by positivity)
      (show 0 < (r : ℝ) * (2 : ℝ) ^ j by positivity)).mp hquot
    exact le_of_mul_le_mul_left hmul hQ
  have hkreal : (((r * (j + 1)) / 100 : ℕ) : ℝ) ≤
      (r : ℝ) * ((j : ℝ) + 1) / 100 := by
    have hh := (Nat.cast_div_le (α := ℝ) (m := r * (j + 1)) (n := 100))
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hh
  have hk : (r * (j + 1)) / 100 ≤ fiber.card := by
    exact_mod_cast hkreal.trans hlarge'.le
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hk
  have hTlarge : T ⊆ G := hTsub.trans (Finset.filter_subset _ _)
  have hTprimeFactors : T ⊆ n.primeFactors := hTlarge.trans (Finset.filter_subset _ _)
  have hsimple : ∀ p ∈ T, n.factorization p = 1 := by
    intro p hp
    exact large_prime_factorization_eq_one N r n L hr hn hregular hsmooth (hTlarge hp)
  have hTband : T ⊆ primeInterval (bandBase N r (j + 1))
      ((bandBase N r (j + 1)) ^ 2) ∧
      ∀ p ∈ T, bandBase N r (j + 1) < (p : ℝ) := by
    have hy1 := bandBase_gt_one N r (j + 1) hN (by omega)
    have hypos : 0 < bandBase N r (j + 1) := by linarith
    constructor
    · intro p hp
      have hpF := hTsub hp
      have hpG : p ∈ G := (Finset.mem_filter.mp hpF).1
      have hpidx : index p = j := (Finset.mem_filter.mp hpF).2
      have hpprime : p.Prime := (Nat.mem_primeFactors.mp (hTprimeFactors hp)).1
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      have hloglo : Real.log (bandBase N r (j + 1)) < Real.log (p : ℝ) := by
        rw [log_bandBase N r (j + 1) (by omega)]
        simpa only [hpidx] using (hindex p hpG).1
      have hloghi : Real.log (p : ℝ) ≤ Real.log ((bandBase N r (j + 1)) ^ 2) := by
        rw [log_bandBase_sq N r j (by omega)]
        simpa only [hpidx] using (hindex p hpG).2
      have hlow : bandBase N r (j + 1) < (p : ℝ) :=
        (Real.log_lt_log_iff hypos hppos).mp hloglo
      have hupp : (p : ℝ) ≤ (bandBase N r (j + 1)) ^ 2 :=
        (Real.log_le_log_iff hppos (by positivity)).mp hloghi
      unfold primeInterval
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff (sq_nonneg _)).mpr hupp, hpprime⟩, hlow.le⟩
    · intro p hp
      have hpF := hTsub hp
      have hpG : p ∈ G := (Finset.mem_filter.mp hpF).1
      have hpidx : index p = j := (Finset.mem_filter.mp hpF).2
      have hpprime : p.Prime := (Nat.mem_primeFactors.mp (hTprimeFactors hp)).1
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      apply (Real.log_lt_log_iff hypos hppos).mp
      rw [log_bandBase N r (j + 1) (by omega)]
      simpa only [hpidx] using (hindex p hpG).1
  obtain ⟨u, hu, hcop, heq⟩ := coprime_residual_of_simple_primes n hn T hTprimeFactors hsimple
  have huN : u ∈ Ioc 0 N := Finset.mem_Ioc.mpr
    ⟨(Finset.mem_Ioc.mp hu).1, (Finset.mem_Ioc.mp hu).2.trans hnN⟩
  refine ⟨j + 1, by omega, ?_, T, ?_, hTband.2, u, huN, hcop, heq⟩
  · simpa using hjbound
  · exact Finset.mem_powersetCard.mpr ⟨hTband.1, hTcard⟩


/-- A sieve-compatible coprime factorization in one fixed dyadic prime band.
The extra strict lower bound records the half-open convention used in the
pigeonhole step; the sieve uses the enclosing closed band. -/
noncomputable def BandWitness (N r t n : ℕ) : Prop :=
  ∃ T ∈ (primeInterval (bandBase N r t) ((bandBase N r t) ^ 2)).powersetCard
      ((r * t) / 100),
    (∀ p ∈ T, bandBase N r t < (p : ℝ)) ∧
    ∃ u ∈ Ioc 0 N, (∏ p ∈ T, p).Coprime u ∧ n = (∏ p ∈ T, p) * u


/-- Unpack a witness as actual distinct primes in the half-open interval,
with exactly the floor number of selected primes and the required residual. -/
theorem bandWitness_exact_interval {N r t n : ℕ} (h : BandWitness N r t n) :
    ∃ T : Finset ℕ, T.card = (r * t) / 100 ∧
      (∀ p ∈ T, p.Prime ∧ bandBase N r t < (p : ℝ) ∧
        (p : ℝ) ≤ (bandBase N r t) ^ 2) ∧
      ∃ u ∈ Ioc 0 N, (∏ p ∈ T, p).Coprime u ∧ n = (∏ p ∈ T, p) * u := by
  obtain ⟨T, hT, hstrict, u, hu, hcop, heq⟩ := h
  refine ⟨T, (Finset.mem_powersetCard.mp hT).2, ?_, u, hu, hcop, heq⟩
  intro p hp
  have hpband := (Finset.mem_powersetCard.mp hT).1 hp
  have hpprime := Nat.mem_primesLE.mp (Finset.mem_filter.mp hpband).1
  refine ⟨hpprime.2, hstrict p hp, ?_⟩
  exact (Nat.le_floor_iff (sq_nonneg _)).mp hpprime.1

/-- The subfamily that has a coprime factorization in a fixed band. -/
noncomputable def bandedSmoothFamily (N r t : ℕ) : Finset ℕ := by
  classical
  exact (smoothFamily N r).filter (BandWitness N r t)

lemma mem_bandedSmoothFamily {N r t n : ℕ} :
    n ∈ bandedSmoothFamily N r t ↔ n ∈ smoothFamily N r ∧ BandWitness N r t n := by
  classical
  exact Finset.mem_filter

/-- Every smooth divisor of a regular number with few distinct prime factors
has an explicitly bounded band index and a coprime residual. -/
theorem smooth_divisor_has_prime_band (N r m d : ℕ) (L : ℝ)
    (hN : 2 ≤ N) (hr : 2 ≤ r) (hL : 0 < L) (hm : m ≠ 0)
    (hfew : (m.primeFactors.card : ℝ) ≤ L) (hregular : PowerRegular N L m)
    (hd : d ∈ smoothDivisors N r m) :
    ∃ t : ℕ, 1 ≤ t ∧ (r : ℝ) * (2 : ℝ) ^ (t - 1) ≤ 8 * L ∧
      BandWitness N r t d := by
  have hd' := Finset.mem_filter.mp hd
  have hdvd : d ∣ m := hd'.2
  have hfamily := Finset.mem_filter.mp hd'.1
  have hdI := Finset.mem_Ioc.mp hfamily.1
  have hd0 : d ≠ 0 := Nat.ne_of_gt hdI.1
  have hfewd : (d.primeFactors.card : ℝ) ≤ L := by
    have hc : d.primeFactors.card ≤ m.primeFactors.card :=
      Finset.card_le_card (Nat.primeFactors_mono hdvd hm)
    exact (by exact_mod_cast hc : (d.primeFactors.card : ℝ) ≤ m.primeFactors.card) |>.trans hfew
  have hdreg : PowerRegular N L d := powerRegular_of_dvd hregular hdvd
  simpa only [BandWitness] using
    smooth_number_has_prime_band N r d L hN hr hL hd0 hdI.2 hfamily.2.1 hfewd hdreg hfamily.2.2

/-- The entire finite Erdős alternative, with every divisor in the chosen
smooth family equipped with a coprime band factorization.  In the second
case the rank also satisfies `r ≤ 8L`. -/
theorem regular_divisor_smooth_alternative (N D m : ℕ) (L : ℝ)
    (hN : 2 ≤ N) (hL : 0 < L) (hm : m ≠ 0) (hsize : m ≤ N ^ D)
    (hfew : (m.primeFactors.card : ℝ) ≤ L) (hregular : PowerRegular N L m) :
    Erdos975Landreau975.tau m ≤ divisorConstant D * (smallDivisors N m).card ∨
      ∃ r : ℕ, 2 ≤ r ∧ (r : ℝ) ≤ 8 * L ∧
        (smoothDivisors N r m).Nonempty ∧
        Erdos975Landreau975.tau m ≤ (divisorConstant D) ^ r * (smoothDivisors N r m).card ∧
        ∀ d ∈ smoothDivisors N r m, ∃ t : ℕ, 1 ≤ t ∧
          (r : ℝ) * (2 : ℝ) ^ (t - 1) ≤ 8 * L ∧ BandWitness N r t d := by
  rcases divisor_smooth_alternative N D m hN hm hsize with hsmall | ⟨r, hr, hne, hlarge⟩
  · exact Or.inl hsmall
  · have hall : ∀ d ∈ smoothDivisors N r m, ∃ t : ℕ, 1 ≤ t ∧
        (r : ℝ) * (2 : ℝ) ^ (t - 1) ≤ 8 * L ∧ BandWitness N r t d := by
      intro d hd
      exact smooth_divisor_has_prime_band N r m d L hN hr hL hm hfew hregular hd
    obtain ⟨d, hd⟩ := hne
    obtain ⟨t, ht, hbound, _⟩ := hall d hd
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (t - 1) := one_le_pow₀ (by norm_num)
    have hrnonneg : (0 : ℝ) ≤ r := by positivity
    have hrbound : (r : ℝ) ≤ 8 * L := by nlinarith
    exact Or.inr ⟨r, hr, hrbound, ⟨d, hd⟩, hlarge, hall⟩

#print axioms powerRegular_of_dvd
#print axioms large_prime_factorization_eq_one
#print axioms large_prime_log_mass
#print axioms bandBase_gt_one
#print axioms log_bandBase
#print axioms log_bandBase_sq
#print axioms bandBase_sq_eq_dyadic_upper
#print axioms prime_in_some_log_band
#print axioms smooth_number_has_prime_band
#print axioms bandWitness_exact_interval
#print axioms mem_bandedSmoothFamily
#print axioms smooth_divisor_has_prime_band
#print axioms regular_divisor_smooth_alternative

end Erdos975SmoothPrimeBand975
