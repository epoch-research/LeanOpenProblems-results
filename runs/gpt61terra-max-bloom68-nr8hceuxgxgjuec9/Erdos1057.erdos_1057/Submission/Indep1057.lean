import Submission.Audit

/-!
Independent supporting lemmas for the AGP subset-product approach.
No lemma below uses either admitted assertion in Spec.
-/

open Nat Real Filter Set
open scoped Topology BigOperators

namespace Erdos1057Indep

/-- Products of finite sets of primes are squarefree. -/
theorem squarefree_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hne)
  · intro p hp
    exact (hs p hp).squarefree

/-- Unique factorization gives injectivity for products of sets of primes. -/
theorem prime_product_injective (s t : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (heq : (∏ p ∈ s, p) = ∏ p ∈ t, p) : s = t := by
  calc
    s = (∏ p ∈ s, p).primeFactors := (Nat.primeFactors_prod hs).symm
    _ = (∏ p ∈ t, p).primeFactors := by rw [heq]
    _ = t := Nat.primeFactors_prod ht

/-- Construct a modulus with small Carmichael exponent: if all prime divisors `q` of
`L = ∏ q` have `q - 1 ∣ K`, then `λ(L) ∣ K`. -/
theorem squarefree_modulus_lambda_dvd (Q : Finset ℕ) (K : ℕ)
    (hprime : ∀ q ∈ Q, q.Prime) (hdiv : ∀ q ∈ Q, q - 1 ∣ K) :
    ArithmeticFunction.carmichael (∏ q ∈ Q, q) ∣ K := by
  have hpair : Set.Pairwise (↑Q) (Nat.Coprime.onFun id) := by
    intro a ha b hb hne
    exact (Nat.coprime_primes (hprime a ha) (hprime b hb)).mpr hne
  change ArithmeticFunction.carmichael (Q.prod id) ∣ K
  rw [ArithmeticFunction.carmichael_finsetProd (s := Q) (f := id) hpair]
  apply Finset.lcm_dvd
  intro q hq
  change ArithmeticFunction.carmichael q ∣ K
  rw [Erdos1057Audit.lambda_prime (hprime q hq)]
  exact hdiv q hq

#print axioms squarefree_modulus_lambda_dvd

/-- The algebraic heart of AGP: product-one subsets of primes give Carmichael numbers. -/
theorem prime_product_carmichael (s : Finset ℕ) (L : ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hcard : 2 ≤ s.card)
    (hdiv : ∀ p ∈ s, p - 1 ∣ L)
    (hmod : (∏ p ∈ s, p) ≡ 1 [MOD L]) :
    IsCarmichael (∏ p ∈ s, p) := by
  have hnonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  have hn : 1 < ∏ p ∈ s, p := by
    apply (Finset.one_lt_prod_iff_of_one_le (fun p hp ↦ (hs p hp).one_le)).mpr
    obtain ⟨p, hp⟩ := hnonempty
    exact ⟨p, hp, (hs p hp).one_lt⟩
  have hprimeFactors : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hs
  have hcomp : ¬ (∏ p ∈ s, p).Prime := by
    intro hp
    have hpf := hprimeFactors
    rw [Nat.Prime.primeFactors hp] at hpf
    have hcard' : s.card = 1 := by rw [← hpf]; simp
    omega
  have hL : L ∣ (∏ p ∈ s, p) - 1 :=
    (Nat.modEq_iff_dvd' hn.le).mp hmod.symm
  apply (Erdos1057Audit.carmichael_iff_korselt _).mpr
  refine ⟨hn, hcomp, squarefree_prime_product s hs, ?_⟩
  intro p hp hpn
  have hmem : p ∈ s := by
    have ht : p ∈ (∏ p ∈ s, p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
    rwa [hprimeFactors] at ht
  exact (hdiv p hmem).trans hL

noncomputable def goodSubsets (L t : ℕ) (P : Finset ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun s ↦ 2 ≤ s.card ∧ s.card ≤ t ∧ (∏ p ∈ s, p) ≡ 1 [MOD L])

theorem good_subsets_count_le (L t B : ℕ) (P : Finset ℕ)
    (hB : 1 ≤ B) (hprime : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, p - 1 ∣ L) (hbound : ∀ p ∈ P, p ≤ B) :
    ((goodSubsets L t P).card : ℝ) ≤ Erdos1057.carmichaelCounting ((B : ℝ) ^ t) := by
  let K := {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (B : ℝ) ^ t}
  have hfin : K.Finite := Erdos1057Audit.counting_set_finite ((B : ℝ) ^ t)
  have hcard : (goodSubsets L t P).card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun s : Finset ℕ ↦ ∏ p ∈ s, p)
    · intro s hs
      have hs' : s ⊆ P ∧ 2 ≤ s.card ∧ s.card ≤ t ∧ (∏ p ∈ s, p) ≡ 1 [MOD L] := by
        simpa [goodSubsets] using hs
      have hpr : ∀ p ∈ s, p.Prime := fun p hp ↦ hprime p (hs'.1 hp)
      have hd : ∀ p ∈ s, p - 1 ∣ L := fun p hp ↦ hdiv p (hs'.1 hp)
      have hpbd : (∏ p ∈ s, p) ≤ B ^ s.card := by
        calc
          (∏ p ∈ s, p) ≤ ∏ _p ∈ s, B := Finset.prod_le_prod' (fun p hp ↦ hbound p (hs'.1 hp))
          _ = B ^ s.card := by simp
      have hnt : (∏ p ∈ s, p) ≤ B ^ t :=
        hpbd.trans (Nat.pow_le_pow_right hB hs'.2.2.1)
      apply hfin.mem_toFinset.mpr
      refine ⟨prime_product_carmichael s L hpr hs'.2.1 hd hs'.2.2.2, ?_⟩
      exact_mod_cast hnt
    · intro s hs u hu heq
      have hss : s ⊆ P := by simpa [goodSubsets] using (Finset.mem_powerset.mp ((Finset.mem_filter.mp hs).1))
      have huu : u ⊆ P := by simpa [goodSubsets] using (Finset.mem_powerset.mp ((Finset.mem_filter.mp hu).1))
      exact prime_product_injective s u (fun p hp ↦ hprime p (hss hp))
        (fun p hp ↦ hprime p (huu hp)) heq
  change ((goodSubsets L t P).card : ℝ) ≤ (K.ncard : ℝ)
  have : (goodSubsets L t P).card ≤ K.ncard := by
    rw [Set.ncard_eq_toFinset_card K hfin]
    exact hcard
  exact_mod_cast this

/-- Greedy deletion in any commutative monoid: a maximal product-one subset leaves fewer
than `D` elements whenever every `D`-element subset contains a nonempty product-one subset. -/
theorem exists_large_product_one_subset {α M : Type*} [DecidableEq α] [CommMonoid M]
    (s : Finset α) (f : α → M) (D : ℕ)
    (hD : ∀ u ⊆ s, D ≤ u.card → ∃ v ⊆ u, v.Nonempty ∧ ∏ x ∈ v, f x = 1) :
    ∃ t ⊆ s, (∏ x ∈ t, f x) = 1 ∧ (s \ t).card < D := by
  classical
  let K : Finset (Finset α) := s.powerset.filter (fun t ↦ ∏ x ∈ t, f x = 1)
  have hK : K.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [K]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image K Finset.card hK
  have ht' : t ⊆ s ∧ (∏ x ∈ t, f x) = 1 := by simpa [K] using ht
  refine ⟨t, ht'.1, ht'.2, ?_⟩
  by_contra hlarge
  have hlarge' : D ≤ (s \ t).card := Nat.le_of_not_gt hlarge
  obtain ⟨v, hvs, hvnonempty, hvprod⟩ := hD (s \ t) Finset.sdiff_subset hlarge'
  have hdis : Disjoint t v := by
    apply Finset.disjoint_left.mpr
    intro a hat hav
    exact (Finset.mem_sdiff.mp (hvs hav)).2 hat
  have hvsub : v ⊆ s := hvs.trans Finset.sdiff_subset
  have htvK : t ∪ v ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset ht'.1 hvsub, ?_⟩
    rw [Finset.prod_union hdis, ht'.2, hvprod, one_mul]
  have hm := hmax (t ∪ v) htvK
  rw [Finset.card_union_of_disjoint hdis] at hm
  have hvc := Finset.card_pos.mpr hvnonempty
  omega

noncomputable def productOneSubsets {α M : Type*} [DecidableEq α] [CommMonoid M]
    (P : Finset α) (f : α → M) (t : ℕ) : Finset (Finset α) := by
  classical
  exact P.powerset.filter (fun s ↦ 2 ≤ s.card ∧ s.card ≤ t ∧ (∏ x ∈ s, f x) = 1)

noncomputable def smallSubsets {α : Type*} [DecidableEq α] (P : Finset α) (D : ℕ) :
    Finset (Finset α) := P.powerset.filter (fun s ↦ s.card < D)

/-- The counting version of greedy deletion.  No cancellation assumption on the monoid is
needed here; a separate theorem must supply the product-one hypothesis. -/
theorem choose_le_product_one_times_small {α M : Type*} [DecidableEq α] [CommMonoid M]
    (P : Finset α) (f : α → M) (D t : ℕ) (ht : D + 1 ≤ t)
    (hD : ∀ u ⊆ P, D ≤ u.card → ∃ v ⊆ u, v.Nonempty ∧ ∏ x ∈ v, f x = 1) :
    P.card.choose t ≤ (productOneSubsets P f t).card * (smallSubsets P D).card := by
  classical
  have hsurj : Set.SurjOn (fun z : Finset α × Finset α ↦ z.1 ∪ z.2)
      (↑((productOneSubsets P f t) ×ˢ (smallSubsets P D))) (↑(P.powersetCard t)) := by
    intro s hs
    have hs' := Finset.mem_powersetCard.mp hs
    have hDs : ∀ u ⊆ s, D ≤ u.card → ∃ v ⊆ u, v.Nonempty ∧ ∏ x ∈ v, f x = 1 := by
      intro u hu hd
      exact hD u (hu.trans hs'.1) hd
    obtain ⟨v, hvs, hvprod, hvsmall⟩ := exists_large_product_one_subset s f D hDs
    have hvP : v ⊆ P := hvs.trans hs'.1
    have hvle : v.card ≤ t := hs'.2 ▸ Finset.card_le_card hvs
    have hcard := Finset.card_sdiff_add_card_eq_card hvs
    have hvge : 2 ≤ v.card := by omega
    have hvmem : v ∈ productOneSubsets P f t := by
      simp only [productOneSubsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hvP, hvge, hvle, hvprod⟩
    have hsmallmem : s \ v ∈ smallSubsets P D := by
      simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.sdiff_subset.trans hs'.1, hvsmall⟩
    refine ⟨(v, s \ v), Finset.mem_product.mpr ⟨hvmem, hsmallmem⟩, ?_⟩
    simpa only [Finset.union_comm] using Finset.sdiff_union_of_subset hvs
  have hc := Finset.card_le_card_of_surjOn (fun z : Finset α × Finset α ↦ z.1 ∪ z.2) hsurj
  simpa only [Finset.card_product, Finset.card_powersetCard] using hc

/-- The small remainder family has the usual binomial-sum cardinality. -/
theorem smallSubsets_card {α : Type*} [DecidableEq α] (P : Finset α) (D : ℕ) :
    (smallSubsets P D).card = ∑ j ∈ Finset.range D, P.card.choose j := by
  classical
  calc
    (smallSubsets P D).card =
        ∑ j ∈ Finset.range D, (P.powersetCard j).card := by
      symm
      simpa only [smallSubsets, Finset.powersetCard_eq_filter, Finset.mem_range] using
        (Finset.sum_card_fiberwise_eq_card_filter P.powerset (Finset.range D) Finset.card)
    _ = ∑ j ∈ Finset.range D, P.card.choose j := by simp only [Finset.card_powersetCard]

/-- Quantitative algebraic reduction: with a bound `D` for product-one subsets, one gets
at least `choose(|P|,t) / sum_{j<D} choose(|P|,j)` Carmichael numbers below `B^t`.
Supplying a strong enough value of `D` and enough eligible primes is the hard input. -/
theorem combinatorial_lower_bound (L t B D : ℕ) (P : Finset ℕ)
    (ht : D + 1 ≤ t) (hB : 1 ≤ B)
    (hprime : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, p - 1 ∣ L)
    (hbound : ∀ p ∈ P, p ≤ B)
    (hD : ∀ u ⊆ P, D ≤ u.card →
      ∃ v ⊆ u, v.Nonempty ∧ (∏ p ∈ v, p) ≡ 1 [MOD L]) :
    (P.card.choose t : ℝ) ≤ Erdos1057.carmichaelCounting ((B : ℝ) ^ t) *
      ((∑ j ∈ Finset.range D, P.card.choose j : ℕ) : ℝ) := by
  classical
  let f : ℕ → ZMod L := fun p ↦ (p : ZMod L)
  have hequiv (v : Finset ℕ) : (∏ p ∈ v, f p) = 1 ↔
      (∏ p ∈ v, p) ≡ 1 [MOD L] := by
    dsimp only [f]
    rw [← Nat.cast_prod, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have hD' : ∀ u ⊆ P, D ≤ u.card →
      ∃ v ⊆ u, v.Nonempty ∧ (∏ p ∈ v, f p) = 1 := by
    intro u hu hd
    obtain ⟨v, hvu, hvne, hv⟩ := hD u hu hd
    exact ⟨v, hvu, hvne, (hequiv v).mpr hv⟩
  have hgood : productOneSubsets P f t = goodSubsets L t P := by
    ext v
    simp only [productOneSubsets, goodSubsets, Finset.mem_filter, Finset.mem_powerset, hequiv]
  have hc := choose_le_product_one_times_small P f D t ht hD'
  rw [hgood, smallSubsets_card] at hc
  have hgoodle := good_subsets_count_le L t B P hB hprime hdiv hbound
  have hc' : (P.card.choose t : ℝ) ≤
      ((goodSubsets L t P).card : ℝ) * ((∑ j ∈ Finset.range D, P.card.choose j : ℕ) : ℝ) := by
    exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_right hgoodle (Nat.cast_nonneg _))

#print axioms smallSubsets_card
#print axioms combinatorial_lower_bound

#print axioms exists_large_product_one_subset
#print axioms choose_le_product_one_times_small

#print axioms squarefree_prime_product
#print axioms prime_product_injective
#print axioms prime_product_carmichael
#print axioms good_subsets_count_le

end Erdos1057Indep
