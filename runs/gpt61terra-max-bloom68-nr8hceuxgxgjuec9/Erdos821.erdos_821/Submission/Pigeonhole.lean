import Mathlib

/-!
# Finite shifted-prime product pigeonhole for Erdős 821

For a finite set `P` of odd primes, the `k`-subsets give distinct squarefree
products. Each such product and its double have the same totient, and the two
families are disjoint. We first pigeonhole these `2 * P.card.choose k` inputs
against their *actual* set of shifted-prime products. We then bound the number
of outputs using a common divisor and, in the smooth case, using a separate
base-`q` logarithm for every prime `q ≤ Y`.

The final implication is conditional on the explicitly stated proposition
`SmoothWitnessHypothesis`. No proof of that quantitative input is asserted.
The fiber count here is the transparent cardinality of the totient fiber.
-/

namespace Erdos821.Pigeonhole

open Finset

/-- Number of natural preimages of `n` under Euler's totient. -/
noncomputable def fiberCount (n : ℕ) : ℕ :=
  {m : ℕ | Nat.totient m = n}.ncard

/-- A uniform finite bound for all members of a totient fiber. -/
theorem fiber_bound (n m : ℕ) (h : Nat.totient m = n) :
    m ≤ n * primorial (n + 1) := by
  by_cases hn : n = 0
  · have hm : m = 0 := Nat.totient_eq_zero.mp (h.trans hn)
    simp [hm, hn]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let rad : ℕ := ∏ p ∈ m.primeFactors, p
  have hrm : rad ∣ m := Nat.prod_primeFactors_dvd m
  have hqn : m / rad ∣ n := by
    rw [← h, Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_right _ _
  have hs : m.primeFactors ⊆ (n + 1).primesLE := by
    intro p hp
    have hppr := Nat.prime_of_mem_primeFactors hp
    have hdp := Nat.dvd_of_mem_primeFactors hp
    have hdn : p - 1 ∣ n := by
      simpa [Nat.totient_prime hppr, h] using Nat.totient_dvd_of_dvd hdp
    have hle : p - 1 ≤ n := Nat.le_of_dvd hnpos hdn
    rw [Nat.mem_primesLE]
    exact ⟨by omega, hppr⟩
  have hrr : rad ∣ primorial (n + 1) := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs
  have hmn : m ∣ n * primorial (n + 1) := by
    calc
      m = (m / rad) * rad := (Nat.div_mul_cancel hrm).symm
      _ ∣ n * primorial (n + 1) := Nat.mul_dvd_mul hqn hrr
  exact Nat.le_of_dvd (mul_pos hnpos (primorial_pos _)) hmn

/-- `ncard` is meaningful here even at `n = 0`: every totient fiber is finite. -/
theorem fiber_finite (n : ℕ) : {m : ℕ | Nat.totient m = n}.Finite := by
  apply (Set.finite_Iic (n * primorial (n + 1))).subset
  intro m hm
  exact fiber_bound n m hm

/-- Products of the `k`-element subsets of `P`. -/
noncomputable def primeProducts (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image (fun s => s.prod id)

/-- The products and their doubles; for odd primes these two parts are disjoint. -/
noncomputable def doubledPrimeProducts (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  primeProducts P k ∪ (primeProducts P k).image (fun m => 2 * m)

/-- The actual possible values of the products of the shifted primes. -/
noncomputable def shiftedOutputs (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image (fun s => s.prod (fun p => p - 1))

/-- Unique factorization makes squarefree prime-subset products injective. -/
lemma prime_products_injOn {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun s : Finset ℕ => s.prod id) ↑(P.powersetCard k) := by
  intro s hs t ht h
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => hP p ((Finset.mem_powersetCard.mp hs).1 hp)
  have htp : ∀ p ∈ t, p.Prime := fun p hp => hP p ((Finset.mem_powersetCard.mp ht).1 hp)
  calc
    s = (s.prod id).primeFactors := (Nat.primeFactors_prod hsp).symm
    _ = (t.prod id).primeFactors := congrArg Nat.primeFactors h
    _ = t := Nat.primeFactors_prod htp

lemma primeProducts_card {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    (primeProducts P k).card = P.card.choose k := by
  rw [primeProducts, Finset.card_image_of_injOn (prime_products_injOn hP),
    Finset.card_powersetCard]

lemma totient_prime_product {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Nat.totient (s.prod id) = s.prod (fun p => p - 1) := by
  have hp : 0 < s.prod id := by
    apply Finset.prod_pos
    intro p hp
    exact (hs p hp).pos
  have hfp : (s.prod id).primeFactors = s := Nat.primeFactors_prod hs
  rw [Nat.totient_eq_div_primeFactors_mul, hfp]
  change (s.prod id / s.prod id) * s.prod (fun p => p - 1) = _
  rw [Nat.div_self hp, one_mul]

lemma primeProducts_odd {P : Finset ℕ} {k m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) (hm : m ∈ primeProducts P k) : Odd m := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
  have hsub := (Finset.mem_powersetCard.mp hs).1
  exact Finset.prod_induction id Odd (fun _ _ ha hb => ha.mul hb) (by norm_num)
    (fun p hp => ((hP p (hsub hp)).1.odd_iff).mpr (hP p (hsub hp)).2)

lemma doubledPrimeProducts_card {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    (doubledPrimeProducts P k).card = 2 * P.card.choose k := by
  have hdisj : Disjoint (primeProducts P k) ((primeProducts P k).image (fun m => 2 * m)) := by
    apply Finset.disjoint_left.mpr
    intro m hm hm'
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm'
    exact (primeProducts_odd hP hm).not_two_dvd_nat (dvd_mul_right 2 a)
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
    intro a b h
    exact Nat.mul_left_cancel (by decide) h
  rw [doubledPrimeProducts, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, primeProducts_card (fun p hp => (hP p hp).1)]
  omega

lemma primeProducts_totient_mem_outputs {P : Finset ℕ} {k m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hm : m ∈ primeProducts P k) :
    m.totient ∈ shiftedOutputs P k := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
  have hsub := (Finset.mem_powersetCard.mp hs).1
  have hsprime : ∀ p ∈ s, p.Prime := fun p hp => hP p (hsub hp)
  exact Finset.mem_image.mpr ⟨s, hs, (totient_prime_product hsprime).symm⟩

lemma doubledPrimeProducts_totient_mem_outputs {P : Finset ℕ} {k m : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) (hm : m ∈ doubledPrimeProducts P k) :
    m.totient ∈ shiftedOutputs P k := by
  rcases Finset.mem_union.mp hm with hm | hm
  · exact primeProducts_totient_mem_outputs (fun p hp => (hP p hp).1) hm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    rw [Nat.totient_two_mul_of_odd (primeProducts_odd hP ha)]
    exact primeProducts_totient_mem_outputs (fun p hp => (hP p hp).1) ha

/--
The exact-output finite pigeonhole. The strict inequality counts **both** a
squarefree product of odd primes and twice that product. Membership in
`shiftedOutputs P k` also records that the output really is a product of `k`
shifts, not just an arbitrary integer in a bounding interval.
-/
theorem finite_prime_product_pigeonhole (P : Finset ℕ) (k B : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    (hcard : (shiftedOutputs P k).card * B < 2 * P.card.choose k) :
    ∃ n ∈ shiftedOutputs P k, B < fiberCount n := by
  classical
  have hcard' : (shiftedOutputs P k).card * B < (doubledPrimeProducts P k).card := by
    rwa [doubledPrimeProducts_card hP]
  obtain ⟨n, hn, hfiber⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := doubledPrimeProducts P k) (t := shiftedOutputs P k) (f := Nat.totient)
      (fun m hm => doubledPrimeProducts_totient_mem_outputs hP hm) hcard'
  refine ⟨n, hn, ?_⟩
  have hsub : ↑((doubledPrimeProducts P k).filter (fun m => Nat.totient m = n)) ⊆
      {m : ℕ | Nat.totient m = n} := by
    intro m hm
    exact (Finset.mem_filter.mp hm).2
  have hle := Set.ncard_le_ncard hsub (fiber_finite n)
  rw [Set.ncard_coe_finset] at hle
  exact hfiber.trans_le hle

/--
An assumption-free average form (apart from the existence of a `k`-subset):
one actual output has fiber size at least the average of the `2 * choose`
inputs over the distinct output values. The multiplication form avoids any
rounding or division by the number of outputs.
-/
theorem finite_prime_product_average (P : Finset ℕ) (k : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) (hk : k ≤ P.card) :
    ∃ n ∈ shiftedOutputs P k,
      2 * P.card.choose k ≤ (shiftedOutputs P k).card * fiberCount n := by
  classical
  have hpos : 0 < (P.powersetCard k).card := by
    simpa only [Finset.card_powersetCard] using Nat.choose_pos hk
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  have hnonempty : (shiftedOutputs P k).Nonempty :=
    ⟨s.prod (fun p => p - 1), Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (shiftedOutputs P k) fiberCount hnonempty
  refine ⟨n, hn, ?_⟩
  by_contra hnot
  have hcard : (shiftedOutputs P k).card * fiberCount n < 2 * P.card.choose k :=
    Nat.lt_of_not_ge hnot
  obtain ⟨n', hn', hgt⟩ := finite_prime_product_pigeonhole P k (fiberCount n) hP hcard
  exact (Nat.not_lt_of_ge (hmax n' hn')) hgt

/-- Every output is in the sharp interval and is divisible by `2^k`. -/
theorem shiftedOutputs_bounds (P : Finset ℕ) (k X n : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X)
    (hn : n ∈ shiftedOutputs P k) :
    2 ^ k ∣ n ∧ 2 ^ k ≤ n ∧ n ≤ (X - 1) ^ k := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hsub, hscard⟩ := Finset.mem_powersetCard.mp hs
  have heven : ∀ p ∈ s, 2 ∣ p - 1 := by
    intro p hp
    have h := hP p (hsub hp)
    exact (h.1.even_sub_one (by omega)).two_dvd
  constructor
  · have hd := Finset.prod_dvd_prod_of_dvd (s := s) (fun _ => 2) (fun p => p - 1) heven
    simpa [hscard] using hd
  constructor
  · have hlo : (s.prod (fun _ => 2)) ≤ s.prod (fun p => p - 1) := by
      apply Finset.prod_le_prod
      · simp
      · intro p hp
        have h := (hP p (hsub hp)).2.1
        omega
    simpa [hscard] using hlo
  · have hhi : s.prod (fun p => p - 1) ≤ s.prod (fun _ => X - 1) := by
      apply Finset.prod_le_prod
      · simp
      · intro p hp
        exact Nat.sub_le_sub_right (hP p (hsub hp)).2.2 1
    simpa [hscard] using hhi

/-- Every shifted output factors as `d^k` times a divisor of `D^k`, whenever
`d` divides each shift and every resulting quotient divides `D`. -/
lemma shiftedOutputs_decomposition (P : Finset ℕ) (k d D n : ℕ)
    (hdiv : ∀ p ∈ P, d ∣ p - 1 ∧ (p - 1) / d ∣ D)
    (hn : n ∈ shiftedOutputs P k) :
    ∃ a : ℕ, a ∣ D ^ k ∧ n = d ^ k * a := by
  classical
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hsP, hscard⟩ := Finset.mem_powersetCard.mp hs
  refine ⟨s.prod (fun p => (p - 1) / d), ?_, ?_⟩
  · have hd := Finset.prod_dvd_prod_of_dvd (s := s)
      (fun p => (p - 1) / d) (fun _ => D) (fun p hp => (hdiv p (hsP hp)).2)
    simpa [hscard] using hd
  · calc
      s.prod (fun p => p - 1) = s.prod (fun p => d * ((p - 1) / d)) := by
        apply Finset.prod_congr rfl
        intro p hp
        exact (Nat.mul_div_cancel' (hdiv p (hsP hp)).1).symm
      _ = d ^ k * s.prod (fun p => (p - 1) / d) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hscard]

/-- An arbitrary common factor `d` and common quotient divisor `D` bound the
number of shifted products by the number of divisors of `D^k`. -/
theorem shiftedOutputs_card_le_divisors (P : Finset ℕ) (k d D : ℕ)
    (hD : D ≠ 0)
    (hdiv : ∀ p ∈ P, d ∣ p - 1 ∧ (p - 1) / d ∣ D) :
    (shiftedOutputs P k).card ≤ (D ^ k).divisors.card := by
  classical
  have hsub : shiftedOutputs P k ⊆ (D ^ k).divisors.image (fun a => d ^ k * a) := by
    intro n hn
    obtain ⟨a, ha, heq⟩ := shiftedOutputs_decomposition P k d D n hdiv hn
    exact Finset.mem_image.mpr ⟨a, Nat.mem_divisors.mpr ⟨ha, pow_ne_zero k hD⟩, heq.symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Common-factor version, including the factorization of the chosen output. -/
theorem common_factor_pigeonhole (P : Finset ℕ) (X k B d D : ℕ)
    (hD : D ≠ 0)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X)
    (hdiv : ∀ p ∈ P, d ∣ p - 1 ∧ (p - 1) / d ∣ D)
    (hcard : (D ^ k).divisors.card * B < 2 * P.card.choose k) :
    ∃ n ∈ shiftedOutputs P k,
      (∃ a : ℕ, a ∣ D ^ k ∧ n = d ^ k * a) ∧
      2 ^ k ∣ n ∧ 2 ^ k ≤ n ∧ n ≤ (X - 1) ^ k ∧ B < fiberCount n := by
  have hQ := shiftedOutputs_card_le_divisors P k d D hD hdiv
  have hcard' : (shiftedOutputs P k).card * B < 2 * P.card.choose k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right B hQ) hcard
  obtain ⟨n, hn, hf⟩ := finite_prime_product_pigeonhole P k B
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hcard'
  obtain ⟨hdvd, hlo, hhi⟩ := shiftedOutputs_bounds P k X n hP hn
  exact ⟨n, hn, shiftedOutputs_decomposition P k d D n hdiv hn, hdvd, hlo, hhi, hf⟩

/-- The least universal prime-power container obtained from the individual
bounds `m ≤ U` and `q ≤ Y`: the exponent of `q` is `⌊log_q U⌋`. -/
def smoothModulus (Y U : ℕ) : ℕ :=
  ∏ q ∈ Y.primesLE, q ^ Nat.log q U

/-- Number of divisors of `(smoothModulus Y U)^k`. -/
def smoothCapacity (Y U k : ℕ) : ℕ :=
  ∏ q ∈ Y.primesLE, (k * Nat.log q U + 1)

lemma smoothModulus_ne_zero (Y U : ℕ) : smoothModulus Y U ≠ 0 := by
  unfold smoothModulus
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  exact pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero

/-- The prime-power container has precisely the advertised exponents. -/
lemma smoothModulus_factorization (Y U q : ℕ) :
    (smoothModulus Y U).factorization q =
      if q ∈ Y.primesLE then Nat.log q U else 0 := by
  classical
  unfold smoothModulus
  rw [Nat.factorization_prod_apply (fun r hr =>
    pow_ne_zero _ (Nat.prime_of_mem_primesLE hr).ne_zero)]
  calc
    (∑ r ∈ Y.primesLE, (r ^ Nat.log r U).factorization q) =
        ∑ r ∈ Y.primesLE, (if r = q then Nat.log r U else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(Nat.prime_of_mem_primesLE hr).factorization_pow, Finsupp.single_apply]
    _ = if q ∈ Y.primesLE then Nat.log q U else 0 := by
      by_cases hq : q ∈ Y.primesLE
      · rw [if_pos hq, Finset.sum_eq_single q]
        · simp
        · intro r hr hrq
          simp [hrq]
        · intro hnot
          exact (hnot hq).elim
      · rw [if_neg hq]
        apply Finset.sum_eq_zero
        intro r hr
        have hrq : r ≠ q := by
          intro heq
          subst r
          exact hq hr
        simp [hrq]

/-- Every nonzero `Y`-smooth natural at most `U` divides the container. -/
lemma smooth_dvd_smoothModulus {Y U m : ℕ}
    (hm : m ∈ (Y + 1).smoothNumbers) (hmU : m ≤ U) :
    m ∣ smoothModulus Y U := by
  have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hm
  apply (Nat.factorization_le_iff_dvd hm0 (smoothModulus_ne_zero Y U)).mp
  rw [Finsupp.le_def]
  intro q
  rw [smoothModulus_factorization]
  by_cases hq : q ∈ Y.primesLE
  · rw [if_pos hq]
    have hqp := Nat.prime_of_mem_primesLE hq
    exact Nat.le_log_of_pow_le hqp.one_lt ((Nat.ordProj_le q hm0).trans hmU)
  · rw [if_neg hq]
    have hzero : m.factorization q = 0 := by
      by_contra hne
      have hqmf : q ∈ m.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hne
      have hqY : q ∈ Y.primesLE :=
        (Nat.mem_smoothNumbers_iff_primeFactors_subset.mp hm).2 hqmf
      exact hq hqY
    simp [hzero]

lemma card_divisors_smoothModulus_pow (Y U k : ℕ) :
    ((smoothModulus Y U) ^ k).divisors.card = smoothCapacity Y U k := by
  classical
  let D := smoothModulus Y U
  have hpow0 : D ^ k ≠ 0 := pow_ne_zero k (smoothModulus_ne_zero Y U)
  have hsub : (D ^ k).primeFactors ⊆ Y.primesLE := by
    intro q hq
    by_contra hnot
    have hne : (D ^ k).factorization q ≠ 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
      exact hq
    have hzero : (D ^ k).factorization q = 0 := by
      simp [D, Nat.factorization_pow, smoothModulus_factorization, hnot]
    exact hne hzero
  rw [Nat.card_divisors hpow0]
  calc
    (∏ q ∈ (D ^ k).primeFactors, ((D ^ k).factorization q + 1)) =
        ∏ q ∈ Y.primesLE, ((D ^ k).factorization q + 1) := by
      apply Finset.prod_subset hsub
      intro q hq hnot
      have hzero : (D ^ k).factorization q = 0 := by
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot
        exact hnot
      rw [hzero, zero_add]
    _ = smoothCapacity Y U k := by
      unfold smoothCapacity
      apply Finset.prod_congr rfl
      intro q hq
      simp [D, Nat.factorization_pow, Finsupp.smul_apply,
        smoothModulus_factorization, hq]

/-- A product of smooth shifts is smooth, including the empty product. -/
lemma shiftedOutputs_smooth (P : Finset ℕ) (k Y n : ℕ)
    (hsmooth : ∀ p ∈ P, p - 1 ∈ (Y + 1).smoothNumbers)
    (hn : n ∈ shiftedOutputs P k) : n ∈ (Y + 1).smoothNumbers := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
  have hsub := (Finset.mem_powersetCard.mp hs).1
  apply Finset.prod_induction (fun p => p - 1) (fun m => m ∈ (Y + 1).smoothNumbers)
  · intro a b ha hb
    exact Nat.mul_mem_smoothNumbers ha hb
  · simp [Nat.mem_smoothNumbers]
  · intro p hp
    exact hsmooth p (hsub hp)

/-- Factoring a `2` out of each shift, and bounding the remaining prime
exponents individually, gives this explicit upper bound for the output set. -/
theorem smoothOutputs_card_le (P : Finset ℕ) (X Y k : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X)
    (hsmooth : ∀ p ∈ P, p - 1 ∈ (Y + 1).smoothNumbers) :
    (shiftedOutputs P k).card ≤ smoothCapacity Y ((X - 1) / 2) k := by
  let D := smoothModulus Y ((X - 1) / 2)
  have hD : D ≠ 0 := smoothModulus_ne_zero _ _
  have hdiv : ∀ p ∈ P, 2 ∣ p - 1 ∧ (p - 1) / 2 ∣ D := by
    intro p hp
    have hpinfo := hP p hp
    have heven : 2 ∣ p - 1 := (hpinfo.1.even_sub_one (by omega)).two_dvd
    have hquot : (p - 1) / 2 ∈ (Y + 1).smoothNumbers :=
      Nat.mem_smoothNumbers_of_dvd (hsmooth p hp) (Nat.div_dvd_of_dvd heven)
    have hbound : (p - 1) / 2 ≤ (X - 1) / 2 :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hpinfo.2.2 1)
    exact ⟨heven, smooth_dvd_smoothModulus hquot hbound⟩
  have hb := shiftedOutputs_card_le_divisors P k 2 D hD hdiv
  simpa [D, card_divisors_smoothModulus_pow] using hb

/--
Finite smooth-shifted-prime pigeonhole. The output is itself `Y`-smooth,
comes from an actual `k`-subset, is divisible by `2^k`, and has a fiber
strictly larger than `B`.

The factor `2` in the pigeon count comes from counting both each odd prime
product and its double. Factoring `2` from every shift lets us use the smaller
bound `U = (X - 1) / 2`. Finally, the divisor count is the product of the
individual factors `k * Nat.log q U + 1`, one for each prime `q ≤ Y`.
-/
theorem smooth_prime_product_pigeonhole (P : Finset ℕ) (X Y k B : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X)
    (hsmooth : ∀ p ∈ P, p - 1 ∈ (Y + 1).smoothNumbers)
    (hcard : smoothCapacity Y ((X - 1) / 2) k * B < 2 * P.card.choose k) :
    ∃ n ∈ shiftedOutputs P k,
      n ∈ (Y + 1).smoothNumbers ∧
      2 ^ k ∣ n ∧ 2 ^ k ≤ n ∧ n ≤ (X - 1) ^ k ∧ B < fiberCount n := by
  have hQ := smoothOutputs_card_le P X Y k hP hsmooth
  have hcard' : (shiftedOutputs P k).card * B < 2 * P.card.choose k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right B hQ) hcard
  obtain ⟨n, hn, hfiber⟩ := finite_prime_product_pigeonhole P k B
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hcard'
  obtain ⟨hdvd, hlo, hhi⟩ := shiftedOutputs_bounds P k X n hP hn
  exact ⟨n, hn, shiftedOutputs_smooth P k Y n hsmooth hn, hdvd, hlo, hhi, hfiber⟩

/-- The same smooth theorem without an externally chosen threshold `B`. -/
theorem smooth_prime_product_average (P : Finset ℕ) (X Y k : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X)
    (hsmooth : ∀ p ∈ P, p - 1 ∈ (Y + 1).smoothNumbers)
    (hk : k ≤ P.card) :
    ∃ n ∈ shiftedOutputs P k,
      n ∈ (Y + 1).smoothNumbers ∧
      2 ^ k ∣ n ∧ 2 ^ k ≤ n ∧ n ≤ (X - 1) ^ k ∧
      2 * P.card.choose k ≤ smoothCapacity Y ((X - 1) / 2) k * fiberCount n := by
  obtain ⟨n, hn, haverage⟩ := finite_prime_product_average P k
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hk
  have hcap := smoothOutputs_card_le P X Y k hP hsmooth
  obtain ⟨hdvd, hlo, hhi⟩ := shiftedOutputs_bounds P k X n hP hn
  exact ⟨n, hn, shiftedOutputs_smooth P k Y n hsmooth hn, hdvd, hlo, hhi,
    haverage.trans (Nat.mul_le_mul_right (fiberCount n) hcap)⟩

set_option maxRecDepth 2048 in
/-- A concrete nonvacuous instance: a `3`-smooth totient value has at least
19 preimages. All finite primality and divisibility checks are kernel-checked. -/
theorem concrete_smooth_output :
    ∃ n : ℕ, n ∈ (4 : ℕ).smoothNumbers ∧ 128 ∣ n ∧ 128 ≤ n ∧
      n ≤ 768 ^ 7 ∧ 18 < fiberCount n := by
  let P : Finset ℕ :=
    {3, 5, 7, 13, 17, 19, 37, 73, 97, 109, 163, 193, 257, 433, 487, 577, 769}
  have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ 769 := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcontainer : (2 ^ 8 * 3 ^ 5 : ℕ) ∈ (4 : ℕ).smoothNumbers := by
    rw [Nat.mem_smoothNumbers']
    intro q hq hd
    rcases hq.dvd_mul.mp hd with h | h
    · have heq : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h
      omega
    · have heq : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) h
      omega
  have hdiv : ∀ p ∈ P, (p - 1) ∣ (2 ^ 8 * 3 ^ 5 : ℕ) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsmooth : ∀ p ∈ P, p - 1 ∈ (3 + 1 : ℕ).smoothNumbers := by
    intro p hp
    exact Nat.mem_smoothNumbers_of_dvd hcontainer (hdiv p hp)
  have hcapacity : smoothCapacity 3 ((769 - 1) / 2) 7 = 2052 := by decide
  have hcardP : P.card = 17 := by decide
  have hcriterion : smoothCapacity 3 ((769 - 1) / 2) 7 * 18 < 2 * P.card.choose 7 := by
    rw [hcapacity, hcardP]
    decide
  obtain ⟨n, _, hs, hd, hlo, hhi, hf⟩ :=
    smooth_prime_product_pigeonhole P 769 3 7 18 hP hsmooth hcriterion
  exact ⟨n, hs, hd, hlo, hhi, hf⟩

/--
A quantitative input about actual shifted-product sets. It is a hypothesis,
not a theorem: for every small `δ > 0` and every `N`, it asks for a pool of
odd primes and parameters satisfying the displayed strict pigeonhole and
size inequalities.
-/
def ExactOutputWitnessHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ N : ℕ,
    ∃ (P : Finset ℕ) (X k B : ℕ),
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X) ∧
      (shiftedOutputs P k).card * B < 2 * P.card.choose k ∧
      N < 2 ^ k ∧ (((X - 1) ^ k : ℕ) : ℝ) ^ (1 - δ) ≤ (B : ℝ)

/--
An explicit sufficient hypothesis using smooth shifted primes and the
prime-by-prime divisor capacity. This quantitative supply of witnesses is
not established here.
-/
def SmoothWitnessHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ N : ℕ,
    ∃ (P : Finset ℕ) (X Y k B : ℕ),
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ X) ∧
      (∀ p ∈ P, p - 1 ∈ (Y + 1).smoothNumbers) ∧
      smoothCapacity Y ((X - 1) / 2) k * B < 2 * P.card.choose k ∧
      N < 2 ^ k ∧ (((X - 1) ^ k : ℕ) : ℝ) ^ (1 - δ) ≤ (B : ℝ)

/-- The explicit smooth witness input implies the weaker exact-output input. -/
theorem exact_output_witnesses_of_smooth (H : SmoothWitnessHypothesis) :
    ExactOutputWitnessHypothesis := by
  intro δ hδpos hδhalf N
  obtain ⟨P, X, Y, k, B, hP, hsmooth, hcard, hN, hB⟩ := H δ hδpos hδhalf N
  have hcap := smoothOutputs_card_le P X Y k hP hsmooth
  refine ⟨P, X, k, B, hP, ?_, hN, hB⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right B hcap) hcard

/--
Conditional reduction to the full infinitude assertion, stated with the
same transparent totient-fiber count. The sole extra input is
`ExactOutputWitnessHypothesis`; it is not derived by this theorem.
-/
theorem erdos_821_of_exact_output_witnesses (H : ExactOutputWitnessHypothesis) :
    ∀ ε > (0 : ℝ),
      {n : ℕ | (fiberCount n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  intro ε hε
  let δ : ℝ := min ε (1 / 2)
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨P, X, k, B, hP, hcard, hN, hB⟩ := H δ hδpos hδhalf N
  obtain ⟨n, hn, hgt⟩ := finite_prime_product_pigeonhole P k B
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hcard
  obtain ⟨_, hnlo, hnhi⟩ := shiftedOutputs_bounds P k X n hP hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.le_trans Nat.one_le_two_pow hnlo
  have hnle : (n : ℝ) ≤ (((X - 1) ^ k : ℕ) : ℝ) := by exact_mod_cast hnhi
  have hδεxp : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hbound : (n : ℝ) ^ (1 - δ) ≤ (((X - 1) ^ k : ℕ) : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow (by positivity) hnle (by linarith)
  have hgt' : (B : ℝ) < (fiberCount n : ℝ) := by exact_mod_cast hgt
  exact ⟨n, lt_of_le_of_lt (hδεxp.trans (hbound.trans hB)) hgt', hN.trans_le hnlo⟩

/-- The full infinitude assertion follows from the explicit smooth-witness
hypothesis above; the hypothesis remains an additional quantitative input. -/
theorem erdos_821_of_smooth_witnesses (H : SmoothWitnessHypothesis) :
    ∀ ε > (0 : ℝ),
      {n : ℕ | (fiberCount n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite :=
  erdos_821_of_exact_output_witnesses (exact_output_witnesses_of_smooth H)

end Erdos821.Pigeonhole

#print axioms Erdos821.Pigeonhole.fiber_finite
#print axioms Erdos821.Pigeonhole.finite_prime_product_pigeonhole
#print axioms Erdos821.Pigeonhole.finite_prime_product_average
#print axioms Erdos821.Pigeonhole.common_factor_pigeonhole
#print axioms Erdos821.Pigeonhole.smoothOutputs_card_le
#print axioms Erdos821.Pigeonhole.smooth_prime_product_pigeonhole
#print axioms Erdos821.Pigeonhole.smooth_prime_product_average
#print axioms Erdos821.Pigeonhole.concrete_smooth_output
#print axioms Erdos821.Pigeonhole.exact_output_witnesses_of_smooth
#print axioms Erdos821.Pigeonhole.erdos_821_of_exact_output_witnesses
#print axioms Erdos821.Pigeonhole.erdos_821_of_smooth_witnesses
