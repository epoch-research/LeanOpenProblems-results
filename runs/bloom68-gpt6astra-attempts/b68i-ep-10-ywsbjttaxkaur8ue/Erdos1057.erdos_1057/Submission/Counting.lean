import Submission.Carmichael

/-!
# Exact finite counting reductions for Carmichael numbers

This module defines the counting function independently of `Submission.Spec`.
It proves elementary counting bounds and reduces the logarithmic asymptotic to
finite families of arithmetic certificates. It does **not** assert that suitably
large families exist, or that the counting asymptotic holds.

A single common modulus is a useful sufficient certificate for a whole family.
For an exact converse, the modulus is allowed to depend on the family member:
the full prime-factor sets of the counted numbers then give an exact family.
-/

namespace CarmichaelCounting

open Filter
open scoped BigOperators Topology

/-- The bounded set whose cardinality is the Carmichael counting function. -/
def counted (x : ℝ) : Set ℕ := {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}

/-- The counting function, with precisely the predicate and cutoff of the target. -/
noncomputable def count (x : ℝ) : ℝ := ((counted x).ncard : ℝ)

/-- Boundedness makes the counted set finite, even when `x` is negative. -/
theorem finite_counted (x : ℝ) : (counted x).Finite := by
  refine (Set.finite_Iic ⌊x⌋₊).subset ?_
  intro n hn
  exact Nat.le_floor hn.2

/-- Neither zero nor one is counted; in particular there are at most `⌊x⌋₊` terms. -/
theorem ncard_counted_le_floor (x : ℝ) : (counted x).ncard ≤ ⌊x⌋₊ := by
  have hsub : counted x ⊆ Set.Icc 1 ⌊x⌋₊ := by
    intro n hn
    exact ⟨(CarmichaelCertificates.gt_one hn.1).le, Nat.le_floor hn.2⟩
  simpa using Set.ncard_le_ncard hsub (Set.finite_Icc 1 ⌊x⌋₊)

/-- The count is nonnegative at every real cutoff. -/
theorem count_nonneg (x : ℝ) : 0 ≤ count x := by
  unfold count
  positivity

/-- The elementary upper bound needed for the logarithmic reduction. -/
theorem count_le_self {x : ℝ} (hx : 0 ≤ x) : count x ≤ x :=
  (Nat.cast_le.mpr (ncard_counted_le_floor x)).trans (Nat.floor_le hx)

/-- Enlarging the cutoff cannot decrease the count. -/
theorem count_monotone : Monotone count := by
  intro x y hxy
  apply Nat.cast_le.mpr
  exact Set.ncard_le_ncard (fun n hn => ⟨hn.1, hn.2.trans hxy⟩) (finite_counted y)

/-- A general analytic implication, independent of any number theory. -/
theorem log_ratio_tendsto_of_power_lower {C : ℝ → ℝ}
    (hup : ∀ᶠ x in atTop, C x ≤ x)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x ^ (1 - ε) ≤ C x) :
    Tendsto (fun x => Real.log (C x) / Real.log x) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    let ε : ℝ := (1 - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [hlow ε hε, eventually_gt_atTop (1 : ℝ)] with x hx hxx
    have xpos : 0 < x := lt_trans zero_lt_one hxx
    have hlog : (1 - ε) * Real.log x ≤ Real.log (C x) := by
      simpa only [Real.log_rpow xpos] using
        Real.log_le_log (Real.rpow_pos_of_pos xpos (1 - ε)) hx
    have hr : 1 - ε ≤ Real.log (C x) / Real.log x :=
      (le_div_iff₀ (Real.log_pos hxx)).2 hlog
    have har : a < 1 - ε := by dsimp [ε]; linarith
    exact har.trans_le hr
  · intro b hb
    filter_upwards [hup, hlow 1 zero_lt_one, eventually_gt_atTop (1 : ℝ)]
      with x hu hl hxx
    have hcone : (1 : ℝ) ≤ C x := by simpa using hl
    have hcpos : 0 < C x := zero_lt_one.trans_le hcone
    have hlog := Real.log_le_log hcpos hu
    have hr : Real.log (C x) / Real.log x ≤ 1 := by
      apply (div_le_iff₀ (Real.log_pos hxx)).2
      simpa using hlog
    exact hr.trans_lt hb

/-- Eventual nonnegativity removes the absolute-value ambiguity of the real log. -/
theorem power_lower_of_log_ratio_tendsto {C : ℝ → ℝ}
    (hnonneg : ∀ᶠ x in atTop, 0 ≤ C x)
    (h : Tendsto (fun x => Real.log (C x) / Real.log x) atTop (𝓝 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x ^ (1 - ε) ≤ C x := by
  intro ε hε
  have hpositive := (tendsto_order.mp h).1 0 zero_lt_one
  have hratio := (tendsto_order.mp h).1 (1 - ε) (by linarith)
  filter_upwards [hnonneg, hpositive, hratio, eventually_gt_atTop (1 : ℝ)]
    with x hnn hpos hr hx
  have hcne : C x ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hcpos : 0 < C x := lt_of_le_of_ne hnn hcne.symm
  have xpos : 0 < x := zero_lt_one.trans hx
  have hl : (1 - ε) * Real.log x < Real.log (C x) :=
    (lt_div_iff₀ (Real.log_pos hx)).1 hr
  have hlog : Real.log (x ^ (1 - ε)) < Real.log (C x) := by
    simpa only [Real.log_rpow xpos] using hl
  exact ((Real.log_lt_log_iff (Real.rpow_pos_of_pos xpos _) hcpos).1 hlog).le

/-- Exact analytic equivalence for an eventually nonnegative, linearly bounded function. -/
theorem log_ratio_tendsto_iff_power_lower {C : ℝ → ℝ}
    (hnonneg : ∀ᶠ x in atTop, 0 ≤ C x)
    (hup : ∀ᶠ x in atTop, C x ≤ x) :
    Tendsto (fun x => Real.log (C x) / Real.log x) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x ^ (1 - ε) ≤ C x :=
  ⟨power_lower_of_log_ratio_tendsto hnonneg, log_ratio_tendsto_of_power_lower hup⟩

/-- The exact target limit is equivalent to all eventual power lower bounds.
This is an equivalence, not a proof of either side. -/
theorem count_limit_iff_power_lower :
    Tendsto (fun x : ℝ => Real.log (count x) / Real.log x) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, x ^ (1 - ε) ≤ count x := by
  apply log_ratio_tendsto_iff_power_lower
  · exact Filter.Eventually.of_forall count_nonneg
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun _ hx => count_le_self hx

/-- Unique factorization for products of finite sets of primes. The proof uses
`Nat.primeFactors_prod`, so no multiplicity or ordering assumptions are hidden. -/
theorem prime_prod_eq_iff {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ S, p) = (∏ p ∈ T, p) ↔ S = T := by
  constructor
  · intro h
    have heq := congrArg Nat.primeFactors h
    simpa only [Nat.primeFactors_prod hS, Nat.primeFactors_prod hT] using heq
  · rintro rfl
    rfl

/-- Products are injective on all subsets of a finite prime pool. -/
theorem prime_pool_prod_injOn {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) {S | S ⊆ P} := by
  intro S hS T hT hprod
  exact (prime_prod_eq_iff (fun p hp => hP p (hS hp))
    (fun p hp => hP p (hT hp))).mp hprod

/-- The same injection, expressed on the finset powerset. -/
theorem prime_pool_powerset_prod_injOn {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
      (↑P.powerset : Set (Finset ℕ)) := by
  intro S hS T hT hprod
  exact prime_pool_prod_injOn hP (Finset.mem_powerset.mp hS)
    (Finset.mem_powerset.mp hT) hprod

/-- An injective family of prime products that are Carmichael and have bounded
height contributes its full cardinality to the count (natural-number form). -/
theorem prime_family_card_le_ncard {x : ℝ} {F : Finset (Finset ℕ)}
    (hprime : ∀ S ∈ F, ∀ p ∈ S, p.Prime)
    (hcarm : ∀ S ∈ F, IsCarmichael (∏ p ∈ S, p))
    (hheight : ∀ S ∈ F, ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x) :
    F.card ≤ (counted x).ncard := by
  have hmap : ∀ S ∈ (↑F : Set (Finset ℕ)), (∏ p ∈ S, p) ∈ counted x := by
    intro S hS
    exact ⟨hcarm S hS, hheight S hS⟩
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
      (↑F : Set (Finset ℕ)) := by
    intro S hS T hT hprod
    exact (prime_prod_eq_iff (hprime S hS) (hprime T hT)).mp hprod
  simpa only [Set.ncard_coe_finset] using
    Set.ncard_le_ncard_of_injOn (fun S : Finset ℕ => ∏ p ∈ S, p)
      hmap hinj (finite_counted x)

/-- Real-valued form of the injective-family lower bound. -/
theorem prime_family_card_le_count {x : ℝ} {F : Finset (Finset ℕ)}
    (hprime : ∀ S ∈ F, ∀ p ∈ S, p.Prime)
    (hcarm : ∀ S ∈ F, IsCarmichael (∏ p ∈ S, p))
    (hheight : ∀ S ∈ F, ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x) :
    (F.card : ℝ) ≤ count x :=
  Nat.cast_le.mpr (prime_family_card_le_ncard hprime hcarm hheight)

/-- General common-modulus counting bound. All assumptions are finite arithmetic:
subsets of a prime pool, at least two factors, predecessor divisibility, residue
one, and the height bound. No positivity assumption on `x` or `M` is needed. -/
theorem family_card_le_count {x : ℝ} {P : Finset ℕ} {M : ℕ}
    {F : Finset (Finset ℕ)}
    (hprime : ∀ p ∈ P, p.Prime)
    (hsub : ∀ S ∈ F, S ⊆ P)
    (hcard : ∀ S ∈ F, 2 ≤ S.card)
    (hshift : ∀ p ∈ P, p - 1 ∣ M)
    (hres : ∀ S ∈ F, (∏ p ∈ S, p) ≡ 1 [MOD M])
    (hheight : ∀ S ∈ F, ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x) :
    (F.card : ℝ) ≤ count x := by
  apply prime_family_card_le_count (fun S hS p hp => hprime p (hsub S hS hp))
    _ hheight
  intro S hS
  exact CarmichaelCertificates.isCarmichael_finset_prod_modEq (hcard S hS)
    (fun p hp => hprime p (hsub S hS hp))
    (fun p hp => hshift p (hsub S hS hp)) (hres S hS)

/-- A product of at most `t` natural factors bounded by `z` is at most `z ^ t`,
provided `1 ≤ z`. This height estimate does not require primality. -/
theorem prod_le_pow_of_card_le {S : Finset ℕ} {z t : ℕ}
    (hz : 1 ≤ z) (hbound : ∀ p ∈ S, p ≤ z) (hcard : S.card ≤ t) :
    (∏ p ∈ S, p) ≤ z ^ t := by
  calc
    (∏ p ∈ S, p) ≤ ∏ _p ∈ S, z := Finset.prod_le_prod' hbound
    _ = z ^ S.card := by simp
    _ ≤ z ^ t := pow_le_pow_right' hz hcard

/-- Bounded-prime specialization: the height hypothesis is replaced by `p ≤ z`
for the pool and `S.card ≤ t` for every member of the family. -/
theorem family_card_le_count_pow {P : Finset ℕ} {M z t : ℕ}
    {F : Finset (Finset ℕ)}
    (hz : 1 ≤ z)
    (hprime : ∀ p ∈ P, p.Prime)
    (hbound : ∀ p ∈ P, p ≤ z)
    (hsub : ∀ S ∈ F, S ⊆ P)
    (hcard : ∀ S ∈ F, 2 ≤ S.card)
    (hcard_upper : ∀ S ∈ F, S.card ≤ t)
    (hshift : ∀ p ∈ P, p - 1 ∣ M)
    (hres : ∀ S ∈ F, (∏ p ∈ S, p) ≡ 1 [MOD M]) :
    (F.card : ℝ) ≤ count ((z ^ t : ℕ) : ℝ) := by
  apply family_card_le_count hprime hsub hcard hshift hres
  intro S hS
  exact Nat.cast_le.mpr (prod_le_pow_of_card_le hz
    (fun p hp => hbound p (hsub S hS hp)) (hcard_upper S hS))

/-- A finite family with one modulus for the whole prime pool. This packages
exactly the hypotheses of `family_card_le_count`. -/
structure CommonModulusFamily (x : ℝ) (P : Finset ℕ) (M : ℕ)
    (F : Finset (Finset ℕ)) : Prop where
  prime : ∀ p ∈ P, p.Prime
  subset : ∀ S ∈ F, S ⊆ P
  min_card : ∀ S ∈ F, 2 ≤ S.card
  shift : ∀ p ∈ P, p - 1 ∣ M
  residue : ∀ S ∈ F, (∏ p ∈ S, p) ≡ 1 [MOD M]
  height : ∀ S ∈ F, ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x

/-- A packaged common-modulus family contributes all of its members. -/
theorem CommonModulusFamily.card_le_count {x : ℝ} {P : Finset ℕ} {M : ℕ}
    {F : Finset (Finset ℕ)} (h : CommonModulusFamily x P M F) :
    (F.card : ℝ) ≤ count x :=
  family_card_le_count h.prime h.subset h.min_card h.shift h.residue h.height

/-- An arithmetic certificate family with a modulus for each member. Allowing
this dependence is important for the exact converse: different counted numbers
need not satisfy a single common-modulus certificate. -/
structure CertificateFamily (x : ℝ) (P : Finset ℕ)
    (F : Finset (Finset ℕ)) : Prop where
  prime : ∀ p ∈ P, p.Prime
  subset : ∀ S ∈ F, S ⊆ P
  min_card : ∀ S ∈ F, 2 ≤ S.card
  moduli : ∀ S ∈ F, ∃ M : ℕ,
    (∀ p ∈ S, p - 1 ∣ M) ∧ (∏ p ∈ S, p) ≡ 1 [MOD M]
  height : ∀ S ∈ F, ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x

/-- A common modulus is a special case of member-dependent moduli. -/
theorem CommonModulusFamily.toCertificateFamily {x : ℝ} {P : Finset ℕ} {M : ℕ}
    {F : Finset (Finset ℕ)} (h : CommonModulusFamily x P M F) :
    CertificateFamily x P F := by
  refine ⟨h.prime, h.subset, h.min_card, ?_, h.height⟩
  intro S hS
  exact ⟨M, fun p hp => h.shift p (h.subset S hS hp), h.residue S hS⟩

/-- Every arithmetic certificate family gives a lower bound for the count. -/
theorem CertificateFamily.card_le_count {x : ℝ} {P : Finset ℕ}
    {F : Finset (Finset ℕ)} (h : CertificateFamily x P F) :
    (F.card : ℝ) ≤ count x := by
  apply prime_family_card_le_count (fun S hS p hp => h.prime p (h.subset S hS hp))
    _ h.height
  intro S hS
  obtain ⟨M, hshift, hres⟩ := h.moduli S hS
  exact CarmichaelCertificates.isCarmichael_finset_prod_modEq (h.min_card S hS)
    (fun p hp => h.prime p (h.subset S hS hp)) hshift hres

/-- The prime-factor set reconstructs a Carmichael number, by squarefreeness. -/
theorem prod_primeFactors_of_isCarmichael {n : ℕ} (h : IsCarmichael n) :
    (∏ p ∈ n.primeFactors, p) = n :=
  Nat.prod_primeFactors_of_squarefree ((CarmichaelCertificates.iff_korselt n).mp h).2.2.1

/-- A Carmichael number has at least two distinct prime factors. -/
theorem two_le_card_primeFactors {n : ℕ} (h : IsCarmichael n) :
    2 ≤ n.primeFactors.card := by
  have hprod := prod_primeFactors_of_isCarmichael h
  have hgt := CarmichaelCertificates.gt_one h
  by_contra hcard
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hzero | hone
  · have hempty := Finset.card_eq_zero.mp hzero
    rw [hempty, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (n := n) (by rw [hp]; simp)
    rw [hp, Finset.prod_singleton] at hprod
    exact CarmichaelCertificates.not_prime h (hprod ▸ hprime)

/-- Prime-factor sets distinguish Carmichael numbers. -/
theorem primeFactors_injOn_carmichael :
    Set.InjOn Nat.primeFactors {n : ℕ | IsCarmichael n} := by
  intro n hn m hm hnm
  calc
    n = ∏ p ∈ n.primeFactors, p := (prod_primeFactors_of_isCarmichael hn).symm
    _ = ∏ p ∈ m.primeFactors, p := by rw [hnm]
    _ = m := prod_primeFactors_of_isCarmichael hm

/-- The finite set of all numbers counted at a cutoff. -/
noncomputable def countedFinset (x : ℝ) : Finset ℕ := (finite_counted x).toFinset

@[simp]
theorem mem_countedFinset {x : ℝ} {n : ℕ} :
    n ∈ countedFinset x ↔ IsCarmichael n ∧ (n : ℝ) ≤ x := by
  simp [countedFinset, counted]

/-- Cardinality of the finset presentation of the count. -/
theorem card_countedFinset (x : ℝ) : (countedFinset x).card = (counted x).ncard :=
  (Set.ncard_eq_toFinset_card (counted x) (finite_counted x)).symm

/-- The family of full prime-factor sets, with no choices of factorizations. -/
noncomputable def factorFamily (x : ℝ) : Finset (Finset ℕ) :=
  (countedFinset x).image Nat.primeFactors

/-- The finite prime pool used by the full prime-factor family. -/
noncomputable def factorPool (x : ℝ) : Finset ℕ := (factorFamily x).biUnion id

/-- Exact natural cardinality: no two counted numbers have the same factor set. -/
theorem card_factorFamily (x : ℝ) : (factorFamily x).card = (counted x).ncard := by
  unfold factorFamily
  rw [Finset.card_image_of_injOn, card_countedFinset]
  intro n hn m hm hnm
  exact primeFactors_injOn_carmichael (mem_countedFinset.mp hn).1
    (mem_countedFinset.mp hm).1 hnm

/-- Exact real cardinality of the full factor family. -/
theorem cast_card_factorFamily (x : ℝ) : ((factorFamily x).card : ℝ) = count x := by
  rw [card_factorFamily]
  rfl

/-- Taking products of the full factor family recovers exactly the counted finset. -/
theorem image_prod_factorFamily (x : ℝ) :
    (factorFamily x).image (fun S => ∏ p ∈ S, p) = countedFinset x := by
  ext n
  constructor
  · intro hn
    obtain ⟨S, hS, hSn⟩ := Finset.mem_image.mp hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hS
    rw [prod_primeFactors_of_isCarmichael (mem_countedFinset.mp hm).1] at hSn
    exact hSn ▸ hm
  · intro hn
    refine Finset.mem_image.mpr ⟨n.primeFactors, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
    · exact prod_primeFactors_of_isCarmichael (mem_countedFinset.mp hn).1

/-- The full factor family is certified. For the member corresponding to `n`,
choose modulus `n - 1`; Korselt supplies every predecessor divisibility. -/
theorem factorFamily_certificate (x : ℝ) :
    CertificateFamily x (factorPool x) (factorFamily x) := by
  constructor
  · intro p hp
    obtain ⟨S, hS, hpS⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨n, _hn, rfl⟩ := Finset.mem_image.mp hS
    exact Nat.prime_of_mem_primeFactors hpS
  · intro S hS p hp
    exact Finset.mem_biUnion.mpr ⟨S, hS, hp⟩
  · intro S hS
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hS
    exact two_le_card_primeFactors (mem_countedFinset.mp hn).1
  · intro S hS
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hS
    have hc := (mem_countedFinset.mp hn).1
    refine ⟨n - 1, ?_, ?_⟩
    · intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      exact ((CarmichaelCertificates.iff_korselt n).mp hc).2.2.2 p hp'.1 hp'.2.1
    · rw [prod_primeFactors_of_isCarmichael hc]
      exact ((Nat.modEq_iff_dvd' (CarmichaelCertificates.gt_one hc).le).mpr
        (dvd_refl (n - 1))).symm
  · intro S hS
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hS
    have hn' := mem_countedFinset.mp hn
    rw [prod_primeFactors_of_isCarmichael hn'.1]
    exact hn'.2

/-- An exact certificate family exists at every cutoff, including cutoffs where
the counted set is empty. This asserts no lower bound on its size. -/
theorem exists_certificate_family_card_eq_count (x : ℝ) :
    ∃ (P : Finset ℕ) (F : Finset (Finset ℕ)),
      CertificateFamily x P F ∧ (F.card : ℝ) = count x :=
  ⟨factorPool x, factorFamily x, factorFamily_certificate x, cast_card_factorFamily x⟩

/-- Exact finite counting reduction: a real lower bound for the count is
equivalent to a finite family of at least that size with arithmetic certificates.
The modulus may depend on the member; there are no Carmichael predicates in the
certificate-family hypotheses. -/
theorem le_count_iff_exists_certificate_family (x y : ℝ) :
    y ≤ count x ↔ ∃ (P : Finset ℕ) (F : Finset (Finset ℕ)),
      CertificateFamily x P F ∧ y ≤ (F.card : ℝ) := by
  constructor
  · intro h
    exact ⟨factorPool x, factorFamily x, factorFamily_certificate x,
      (cast_card_factorFamily x).symm ▸ h⟩
  · rintro ⟨P, F, hcert, hsize⟩
    exact hsize.trans hcert.card_le_count

/-- Exact necessary-and-sufficient asymptotic reduction to finite arithmetic
families. It does not assert either side. Member-dependent moduli make the
converse exact, witnessed by the full prime-factor family at every cutoff. -/
theorem count_limit_iff_certificate_families :
    Tendsto (fun x : ℝ => Real.log (count x) / Real.log x) atTop (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        ∃ (P : Finset ℕ) (F : Finset (Finset ℕ)),
          CertificateFamily x P F ∧ x ^ (1 - ε) ≤ (F.card : ℝ) := by
  rw [count_limit_iff_power_lower]
  constructor
  · intro h ε hε
    exact (h ε hε).mono fun x hx =>
      (le_count_iff_exists_certificate_family x (x ^ (1 - ε))).mp hx
  · intro h ε hε
    exact (h ε hε).mono fun x hx =>
      (le_count_iff_exists_certificate_family x (x ^ (1 - ε))).mpr hx

/-- The stronger common-modulus construction is sufficient for the target
limit, if such large families exist eventually for every positive `ε`.
Existence of these large families is an explicit hypothesis, not a theorem. -/
theorem count_limit_of_common_modulus_families
    (hfamily : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      ∃ (P : Finset ℕ) (M : ℕ) (F : Finset (Finset ℕ)),
        CommonModulusFamily x P M F ∧ x ^ (1 - ε) ≤ (F.card : ℝ)) :
    Tendsto (fun x : ℝ => Real.log (count x) / Real.log x) atTop (𝓝 1) := by
  apply count_limit_iff_power_lower.mpr
  intro ε hε
  filter_upwards [hfamily ε hε] with x hx
  obtain ⟨P, M, F, hcert, hsize⟩ := hx
  exact hsize.trans hcert.card_le_count

end CarmichaelCounting
