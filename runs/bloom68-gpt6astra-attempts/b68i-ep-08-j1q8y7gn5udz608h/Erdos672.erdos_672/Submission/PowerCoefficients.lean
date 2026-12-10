import Submission.ValuationStructure

/-!
# Coefficients of a hypothetical perfect-power arithmetic-progression product

This file proves a conditional reduction, not the unresolved Erdos 672
conjecture.  At each prime we choose a term of maximal valuation.  All of that
prime's contribution to the root and to the denominator budget is assigned to
that term; the other terms retain their prime factors in their numerators.

The construction uses natural numbers and its term equations are division-free.
-/

set_option autoImplicit false

namespace Erdos672Valuation

open Finset

namespace PowerCoefficients

/-- The part of `a` supported on primes satisfying `s`. -/
noncomputable def primePart (a : ℕ) (s : ℕ → Prop) [DecidablePred s] : ℕ :=
  (a.factorization.filter s).prod (· ^ ·)

lemma filter_factorization_le (a : ℕ) (s : ℕ → Prop) [DecidablePred s] :
    a.factorization.filter s ≤ a.factorization := by
  intro p
  simp only [Finsupp.filter_apply]
  split_ifs <;> omega

lemma primePart_pos (a : ℕ) (s : ℕ → Prop) [DecidablePred s] : 0 < primePart a s := by
  classical
  apply Nat.pos_of_ne_zero
  unfold primePart
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  have hp' : p ∈ a.primeFactors := (Finset.mem_filter.mp hp).1
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp').ne_zero

lemma factorization_primePart (a : ℕ) (s : ℕ → Prop) [DecidablePred s] (p : ℕ) :
    (primePart a s).factorization p = if s p then a.factorization p else 0 := by
  classical
  unfold primePart
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization
    (filter_factorization_le a s), Finsupp.filter_apply]

lemma primePart_dvd (a : ℕ) (s : ℕ → Prop) [DecidablePred s] : primePart a s ∣ a := by
  classical
  exact Nat.prod_pow_dvd_of_le_factorization (filter_factorization_le a s)

/-- Disjoint prime support implies coprimality, with nonzero hypotheses explicit. -/
lemma coprime_of_factorization_disjoint {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, a.factorization p = 0 ∨ b.factorization p = 0) : Nat.Coprime a b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hapos := hp.factorization_pos_of_dvd ha hpa
  have hbpos := hp.factorization_pos_of_dvd hb hpb
  rcases h p with h | h <;> omega

/-- Assigning each prime to one index partitions the original integer. -/
lemma prod_primePart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℕ) (ha : a ≠ 0) (m : ℕ → ι) :
    (∏ i, primePart a (fun p => m p = i)) = a := by
  classical
  apply Nat.eq_of_factorization_eq
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (primePart_pos a _).ne')) ha
  intro p
  rw [Nat.factorization_prod_apply (fun i _ => (primePart_pos a _).ne')]
  simp_rw [factorization_primePart]
  simp

lemma pairwise_coprime_primePart {ι : Type*} [DecidableEq ι] (a : ℕ) (m : ℕ → ι) :
    Pairwise (fun i j => Nat.Coprime (primePart a (fun p => m p = i))
      (primePart a (fun p => m p = j))) := by
  classical
  intro i j hij
  apply coprime_of_factorization_disjoint (primePart_pos a _).ne'
    (primePart_pos a _).ne'
  intro p
  by_cases h : m p = i
  · right
    rw [factorization_primePart, if_neg (by intro h'; exact hij (h.symm.trans h'))]
  · left
    rw [factorization_primePart, if_neg h]

/-- A choice of a maximal-valuation index, including harmless choices at nonprimes. -/
noncomputable def anchor (n d k : ℕ) (hk : 1 ≤ k) (p : ℕ) : Fin k :=
  ⟨Classical.choose (exists_max_factorization (n := n) (d := d) (p := p) hk),
    (Classical.choose_spec (exists_max_factorization (n := n) (d := d) (p := p) hk)).1⟩

lemma anchor_max (n d k : ℕ) (hk : 1 ≤ k) (p : ℕ) (i : Fin k) :
    (n + i.val * d).factorization p ≤ (n + (anchor n d k hk p).val * d).factorization p :=
  (Classical.choose_spec (exists_max_factorization (n := n) (d := d) (p := p) hk)).2
    i.val i.isLt

/-- The common numerator and denominator budget. -/
def budget (n d k : ℕ) : ℕ := apProd n d k / apLCM n d k

lemma budget_pos {n d k : ℕ} (hn : 0 < n) : 0 < budget n d k :=
  Nat.div_pos (Nat.le_of_dvd (apProd_pos hn) (apLCM_dvd_apProd n d k)) (apLCM_pos hn)

lemma budget_mul_lcm (n d k : ℕ) : budget n d k * apLCM n d k = apProd n d k :=
  Nat.div_mul_cancel (apLCM_dvd_apProd n d k)

/-- Unassigned prime factors of the term. -/
noncomputable def numerator {k : ℕ} (n d : ℕ) (m : ℕ → Fin k) (i : Fin k) : ℕ :=
  primePart (n + i.val * d) (fun p => m p ≠ i)

/-- The assigned part of the budget. -/
noncomputable def denominator {k : ℕ} (n d : ℕ) (m : ℕ → Fin k) (i : Fin k) : ℕ :=
  primePart (budget n d k) (fun p => m p = i)

/-- The assigned part of the hypothetical root. -/
noncomputable def root {k : ℕ} (q : ℕ) (m : ℕ → Fin k) (i : Fin k) : ℕ :=
  primePart q (fun p => m p = i)

lemma numerator_pos {k : ℕ} (n d : ℕ) (m : ℕ → Fin k) (i : Fin k) :
    0 < numerator n d m i := primePart_pos _ _

lemma denominator_pos {k : ℕ} (n d : ℕ) (m : ℕ → Fin k) (i : Fin k) :
    0 < denominator n d m i := primePart_pos _ _

lemma root_pos {k : ℕ} (q : ℕ) (m : ℕ → Fin k) (i : Fin k) :
    0 < root q m i := primePart_pos _ _

lemma factorization_numerator {k : ℕ} (n d : ℕ) (m : ℕ → Fin k) (i : Fin k) (p : ℕ) :
    (numerator n d m i).factorization p =
      if m p = i then 0 else (n + i.val * d).factorization p := by
  classical
  rw [numerator, factorization_primePart]
  split_ifs <;> simp_all

lemma factorization_denominator {k : ℕ} (n d : ℕ) (m : ℕ → Fin k) (i : Fin k) (p : ℕ) :
    (denominator n d m i).factorization p =
      if m p = i then (budget n d k).factorization p else 0 :=
  factorization_primePart _ _ _

lemma factorization_root {k : ℕ} (q : ℕ) (m : ℕ → Fin k) (i : Fin k) (p : ℕ) :
    (root q m i).factorization p = if m p = i then q.factorization p else 0 :=
  factorization_primePart _ _ _

lemma coprime_numerator_denominator {k : ℕ} (n d : ℕ) (m : ℕ → Fin k) (i : Fin k) :
    Nat.Coprime (numerator n d m i) (denominator n d m i) := by
  classical
  apply coprime_of_factorization_disjoint (numerator_pos n d m i).ne'
    (denominator_pos n d m i).ne'
  intro p
  by_cases h : m p = i
  · left; simp [factorization_numerator, h]
  · right; simp [factorization_denominator, h]

lemma pairwise_coprime_root {k : ℕ} (q : ℕ) (m : ℕ → Fin k) :
    Pairwise (fun i j => Nat.Coprime (root q m i) (root q m j)) :=
  pairwise_coprime_primePart q m

lemma prod_root {k : ℕ} {q : ℕ} (hq : q ≠ 0) (m : ℕ → Fin k) :
    (∏ i, root q m i) = q := prod_primePart q hq m

lemma prod_denominator {n d k : ℕ} (hn : 0 < n) (m : ℕ → Fin k) :
    (∏ i, denominator n d m i) = budget n d k :=
  prod_primePart _ (budget_pos hn).ne' m

/-- The maximal term valuation plus the budget valuation is the total valuation. -/
lemma max_add_budget {n d k : ℕ} (hn : 0 < n) (m : ℕ → Fin k)
    (hmax : ∀ p (i : Fin k), (n + i.val * d).factorization p ≤
      (n + (m p).val * d).factorization p) (p : ℕ) :
    (n + (m p).val * d).factorization p + (budget n d k).factorization p =
      (apProd n d k).factorization p := by
  have hL := factorization_apLCM_eq_max hn (m p).isLt
    (fun i hi => hmax p ⟨i, hi⟩)
  rw [← hL, ← Finsupp.add_apply,
    ← Nat.factorization_mul (apLCM_pos hn).ne' (budget_pos hn).ne']
  rw [Nat.mul_comm (apLCM n d k), budget_mul_lcm]

lemma term_equation {n d k q ell : ℕ} (hn : 0 < n)
    (hpower : apProd n d k = q ^ ell) (m : ℕ → Fin k)
    (hmax : ∀ p (i : Fin k), (n + i.val * d).factorization p ≤
      (n + (m p).val * d).factorization p) (i : Fin k) :
    (n + i.val * d) * denominator n d m i = numerator n d m i * (root q m i) ^ ell := by
  classical
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (term_pos hn i.val).ne' (denominator_pos n d m i).ne')
    (mul_ne_zero (numerator_pos n d m i).ne' (pow_ne_zero _ (root_pos q m i).ne'))
  intro p
  simp only [Nat.factorization_mul (term_pos hn i.val).ne' (denominator_pos n d m i).ne',
    Nat.factorization_mul (numerator_pos n d m i).ne'
      (pow_ne_zero ell (root_pos q m i).ne'),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_numerator, factorization_denominator, factorization_root]
  by_cases h : m p = i
  · simp only [h, if_true, zero_add]
    have he := max_add_budget hn m hmax p
    rw [h, hpower, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he
    exact he
  · simp [h]

lemma prod_numerator {n d k q ell : ℕ} (hn : 0 < n) (hq : q ≠ 0)
    (hpower : apProd n d k = q ^ ell) (m : ℕ → Fin k)
    (hmax : ∀ p (i : Fin k), (n + i.val * d).factorization p ≤
      (n + (m p).val * d).factorization p) :
    (∏ i, numerator n d m i) = budget n d k := by
  have he : (∏ i : Fin k, (n + i.val * d) * denominator n d m i) =
      ∏ i : Fin k, numerator n d m i * (root q m i) ^ ell :=
    Finset.prod_congr rfl (fun i _ => term_equation hn hpower m hmax i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
    prod_root hq m, prod_denominator hn m,
    Fin.prod_univ_eq_prod_range (fun i => n + i * d) k,
    ← apProd, hpower] at he
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hq) ell)
    (he.trans (Nat.mul_comm _ _))).symm

/-- Primes dividing the step contribute nothing to the budget. -/
lemma factorization_budget_eq_zero_of_dvd_step {n d k p : ℕ} (hn : 0 < n)
    (hnd : Nat.Coprime n d) (hp : p.Prime) (hpd : p ∣ d) :
    (budget n d k).factorization p = 0 := by
  have hP : (apProd n d k).factorization p = 0 := by
    rw [apProd, Nat.factorization_prod_apply (fun i _ => (term_pos hn i).ne')]
    exact Finset.sum_eq_zero (fun i _ => factorization_term_eq_zero_of_dvd_step hnd hp hpd i)
  rw [budget, Nat.factorization_div (apLCM_dvd_apProd n d k), Finsupp.tsub_apply,
    hP, Nat.zero_sub]

/-- Each denominator has the local, two-sided factorial bound. -/
lemma denominator_dvd_factorials {n d k : ℕ} (hn : 0 < n) (hnd : Nat.Coprime n d)
    (m : ℕ → Fin k)
    (hmax : ∀ p (i : Fin k), (n + i.val * d).factorization p ≤
      (n + (m p).val * d).factorization p) (i : Fin k) :
    denominator n d m i ∣ i.val.factorial * (k - 1 - i.val).factorial := by
  classical
  apply (Nat.factorization_prime_le_iff_dvd (denominator_pos n d m i).ne'
    (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))).mp
  intro p hp
  rw [factorization_denominator]
  by_cases h : m p = i
  · rw [if_pos h]
    by_cases hpd : p ∣ d
    · rw [factorization_budget_eq_zero_of_dvd_step hn hnd hp hpd]
      exact Nat.zero_le _
    · rw [budget, factorization_apProd_div_apLCM hn hp hpd (m p).isLt
        (fun j hj => hmax p ⟨j, hj⟩), h]
  · rw [if_neg h]
    exact Nat.zero_le _

/-- `lcm(1, ..., k - 1)`, with the empty LCM equal to `1`. -/
def smallLCM (k : ℕ) : ℕ := (Ico 1 k).lcm id

lemma smallLCM_pos (k : ℕ) : 0 < smallLCM k := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i hi => by
    have := (Finset.mem_Ico.mp hi).1
    dsimp
    omega)

/-- An unanchored prime power is the corresponding prime power in a nonzero
index-distance, and hence is contained in `lcm(1, ..., k - 1)`. -/
lemma numerator_dvd_smallLCM {n d k : ℕ} (hn : 0 < n) (hnd : Nat.Coprime n d)
    (m : ℕ → Fin k)
    (hmax : ∀ p (i : Fin k), (n + i.val * d).factorization p ≤
      (n + (m p).val * d).factorization p) (i : Fin k) :
    numerator n d m i ∣ smallLCM k := by
  classical
  apply (Nat.factorization_prime_le_iff_dvd (numerator_pos n d m i).ne'
    (smallLCM_pos k).ne').mp
  intro p hp
  rw [factorization_numerator]
  by_cases h : m p = i
  · rw [if_pos h]
    exact Nat.zero_le _
  · rw [if_neg h]
    by_cases hpd : p ∣ d
    · rw [factorization_term_eq_zero_of_dvd_step hnd hp hpd i.val]
      exact Nat.zero_le _
    · have him : i.val ≠ (m p).val := fun he => h (Fin.ext he).symm
      have hdpos := Nat.dist_pos_of_ne him
      have hdlt : Nat.dist i.val (m p).val < k := by
        have hi := i.isLt
        have hm := (m p).isLt
        unfold Nat.dist
        omega
      have hdvd : Nat.dist i.val (m p).val ∣ smallLCM k :=
        Finset.dvd_lcm (f := id) (Finset.mem_Ico.mpr ⟨hdpos, hdlt⟩)
      rw [factorization_eq_dist_of_max hn hp hpd (m p).isLt
        (fun j hj => hmax p ⟨j, hj⟩) i.isLt him]
      exact (Nat.factorization_le_iff_dvd hdpos.ne' (smallLCM_pos k).ne').mpr hdvd p

end PowerCoefficients

/-- **Prime-assigned coefficient reduction, with exact valuations.**

The hypothesis is that the entire AP product is a power.  No assertion is made
that such a power exists or is impossible.  In particular, this theorem does
not resolve the original conjecture.

The prime assignment `m` is maximal at every prime (indeed at every natural
number).  The last three clauses specify the complete factorizations of the
coefficients and roots.  All requested bounds hold simultaneously, including
the individual `lcm(1, ..., k - 1)` numerator bound.
-/
theorem exists_power_coefficients_with_factorization {n d k q ell : ℕ}
    (hn : 0 < n) (hnd : Nat.Coprime n d) (hk : 1 ≤ k) (hell : 0 < ell)
    (hpower : apProd n d k = q ^ ell) :
    ∃ (m : ℕ → Fin k) (U V Z : Fin k → ℕ),
      (∀ p (i : Fin k), (n + i.val * d).factorization p ≤
        (n + (m p).val * d).factorization p) ∧
      (∀ i, 0 < U i ∧ 0 < V i ∧ 0 < Z i) ∧
      Pairwise (fun i j => Nat.Coprime (Z i) (Z j)) ∧
      (∀ i, Nat.Coprime (U i) (V i)) ∧
      (∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) ∧
      (∏ i, Z i) = q ∧
      (∏ i, U i) = apProd n d k / apLCM n d k ∧
      (∏ i, V i) = apProd n d k / apLCM n d k ∧
      (∏ i, U i) * apLCM n d k = apProd n d k ∧
      (∏ i, U i) ∣ (k - 1).factorial ∧
      (∀ i, V i ∣ i.val.factorial * (k - 1 - i.val).factorial) ∧
      (∀ i, U i ∣ (Ico 1 k).lcm id) ∧
      (∀ i p, (U i).factorization p =
        if m p = i then 0 else (n + i.val * d).factorization p) ∧
      (∀ i p, (V i).factorization p =
        if m p = i then (apProd n d k / apLCM n d k).factorization p else 0) ∧
      (∀ i p, (Z i).factorization p = if m p = i then q.factorization p else 0) := by
  classical
  have hq : q ≠ 0 := by
    intro hq
    rw [hq, zero_pow hell.ne'] at hpower
    exact (apProd_pos hn).ne' hpower
  let m := PowerCoefficients.anchor n d k hk
  have hmax := PowerCoefficients.anchor_max n d k hk
  have hU := PowerCoefficients.prod_numerator hn hq hpower m hmax
  have hV := PowerCoefficients.prod_denominator (d := d) hn m
  refine ⟨m, PowerCoefficients.numerator n d m, PowerCoefficients.denominator n d m,
    PowerCoefficients.root q m, hmax,
    (fun i => ⟨PowerCoefficients.numerator_pos n d m i,
      PowerCoefficients.denominator_pos n d m i, PowerCoefficients.root_pos q m i⟩),
    PowerCoefficients.pairwise_coprime_root q m,
    PowerCoefficients.coprime_numerator_denominator n d m,
    PowerCoefficients.term_equation hn hpower m hmax,
    PowerCoefficients.prod_root hq m, hU, hV, ?_, ?_,
    PowerCoefficients.denominator_dvd_factorials hn hnd m hmax,
    PowerCoefficients.numerator_dvd_smallLCM hn hnd m hmax,
    PowerCoefficients.factorization_numerator n d m,
    PowerCoefficients.factorization_denominator n d m,
    PowerCoefficients.factorization_root q m⟩
  · rw [hU]
    exact PowerCoefficients.budget_mul_lcm n d k
  · rw [hU]
    exact apProd_div_apLCM_dvd_factorial hn hnd hk

/-- The coefficient reduction without the auxiliary prime assignment.
Both the term identities and the budget identity are division-free; the
quotient equality is also recorded for convenience. -/
theorem exists_power_coefficients {n d k q ell : ℕ}
    (hn : 0 < n) (hnd : Nat.Coprime n d) (hk : 1 ≤ k) (hell : 0 < ell)
    (hpower : apProd n d k = q ^ ell) :
    ∃ U V Z : Fin k → ℕ,
      (∀ i, 0 < U i ∧ 0 < V i ∧ 0 < Z i) ∧
      Pairwise (fun i j => Nat.Coprime (Z i) (Z j)) ∧
      (∀ i, Nat.Coprime (U i) (V i)) ∧
      (∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) ∧
      (∏ i, Z i) = q ∧
      (∏ i, U i) = (∏ i, V i) ∧
      (∏ i, U i) = apProd n d k / apLCM n d k ∧
      (∏ i, U i) * apLCM n d k = apProd n d k ∧
      (∏ i, U i) ∣ (k - 1).factorial ∧
      (∀ i, V i ∣ i.val.factorial * (k - 1 - i.val).factorial) ∧
      (∀ i, U i ∣ (Ico 1 k).lcm id) := by
  obtain ⟨m, U, V, Z, _, hpos, hpair, hcop, hterm, hZ, hU, hV,
    hbudget, hfac, hVfac, hUlcm, _⟩ :=
    exists_power_coefficients_with_factorization hn hnd hk hell hpower
  exact ⟨U, V, Z, hpos, hpair, hcop, hterm, hZ, hU.trans hV.symm, hU,
    hbudget, hfac, hVfac, hUlcm⟩

end Erdos672Valuation
