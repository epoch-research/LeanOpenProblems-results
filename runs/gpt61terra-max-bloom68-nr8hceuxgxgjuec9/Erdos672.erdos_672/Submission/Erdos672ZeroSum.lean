import Submission.Erdos672PrimeRows
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.NumberTheory.PrimeCounting

/-!
# Valuation-class zero sums for Erdős 672

This file proves an exact small-subproduct consequence of a hypothetical
perfect-power AP product.  The selected indices need not form an arithmetic
progression; the result is not a proof of the unrestricted conjecture.
-/

set_option maxHeartbeats 0

open scoped BigOperators
open Finset MvPolynomial

namespace Erdos672ZeroSum

/-- A Chevalley--Warning zero-sum lemma for vectors over `ZMod p`.  The
indices are a set, so repeated vectors at different indices are allowed. -/
theorem vector_zero_sum {ι τ : Type*} [DecidableEq ι] [Fintype τ]
    (p : ℕ) [Fact p.Prime] (s : Finset ι) (v : ι → τ → ZMod p)
    (hsize : Fintype.card τ * (p-1) < s.card) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ j : τ, ∑ i ∈ t, v i j = 0 := by
  classical
  let f : τ → MvPolynomial s (ZMod p) := fun j =>
    ∑ i : s, v i j • (MvPolynomial.X i)^(p-1)
  have hdeg (j : τ) : (f j).totalDegree ≤ p-1 := by
    dsimp [f]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      (MvPolynomial.totalDegree_X_pow i (p-1)).le
  have hsum : (∑ j, (f j).totalDegree) < Fintype.card s := by
    calc
      _ ≤ ∑ _j : τ, (p-1) := Finset.sum_le_sum (fun j _ => hdeg j)
      _ = Fintype.card τ * (p-1) := by simp
      _ < Fintype.card s := by simpa using hsize
  let Sol := {x : s → ZMod p // ∀ j : τ, MvPolynomial.eval x (f j) = 0}
  have hp1 : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  let z : Sol := ⟨0, by intro j; simp [f, hp1.ne']⟩
  have hdiv : p ∣ Fintype.card Sol :=
    char_dvd_card_solutions_of_fintype_sum_lt p hsum
  have hpos : 0 < Fintype.card Sol := Fintype.card_pos_iff.mpr ⟨z⟩
  have hone : 1 < Fintype.card Sol :=
    (Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd hpos hdiv)
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hone z
  have hx' : x.val ≠ 0 := by
    intro heq
    apply hx
    apply Subtype.ext
    exact heq
  let u : Finset s := Finset.univ.filter (fun i => x.val i ≠ 0)
  let t : Finset ι := u.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    exact j.property
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx'
    refine ⟨i.val, ?_⟩
    apply Finset.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    simp [u] at *
    exact hi
  · intro j
    dsimp only [t]
    rw [Finset.sum_map]
    dsimp only [u]
    rw [Finset.sum_filter]
    have hj := x.property j
    simpa [f, ZMod.pow_card_sub_one, mul_comm] using hj

/-- A nonempty zero-sum set of at most `r(p-1)+1` indices. -/
theorem bounded_vector_zero_sum {ι τ : Type*} [DecidableEq ι] [Fintype τ]
    (p : ℕ) [Fact p.Prime] (s : Finset ι) (v : ι → τ → ZMod p)
    (hsize : Fintype.card τ * (p-1) + 1 ≤ s.card) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ Fintype.card τ * (p-1) + 1 ∧
      ∀ j : τ, ∑ i ∈ t, v i j = 0 := by
  obtain ⟨u, hus, huc⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨t, htu, htne, hsum⟩ := vector_zero_sum p u v (by omega)
  exact ⟨t, htu.trans hus, htne, by simpa [huc] using Finset.card_le_card htu, hsum⟩

/-- Every finite zero-sum vector sequence can be partitioned into nonempty
zero-sum blocks of size at most `r(p-1)+1`.  This uses no geometric assertion
about the indices. -/
theorem partition_vector_zero_sums {ι τ : Type*} [DecidableEq ι] [Fintype τ]
    (p : ℕ) [Fact p.Prime] (v : ι → τ → ZMod p) (s : Finset ι)
    (hsum : ∀ j : τ, ∑ i ∈ s, v i j = 0) :
    ∃ blocks : Finset (Finset ι),
      blocks.biUnion id = s ∧
      (blocks : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ t ∈ blocks, t.Nonempty ∧ t.card ≤ Fintype.card τ * (p-1)+1 ∧
        ∀ j : τ, ∑ i ∈ t, v i j = 0 := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h N ih =>
    by_cases hs : s = ∅
    · subst s
      refine ⟨∅, by simp, ?_, ?_⟩
      · simp
      · simp
    · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      by_cases hsmall : s.card ≤ Fintype.card τ*(p-1)+1
      · refine ⟨{s}, by simp, ?_, ?_⟩
        · simp
        · intro t ht
          have ht' : t=s := by simpa using ht
          subst t
          exact ⟨hsne,hsmall,hsum⟩
      · have hbound : Fintype.card τ*(p-1)+1 ≤ s.card := by omega
        obtain ⟨t,hts,htne,htcard,htsum⟩ := bounded_vector_zero_sum p s v hbound
        have hlt : (s \ t).card < N := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hts htne)
        have hsum' : ∀ j : τ, ∑ i ∈ s \ t, v i j = 0 := by
          intro j
          have hh := Finset.sum_sdiff (f := fun i => v i j) hts
          simpa [htsum j, hsum j] using hh
        obtain ⟨blocks,hunion,hpair,hblocks⟩ :=
          ih (s \ t).card hlt (s \ t) hsum' rfl
        have hsub (u : Finset ι) (hu : u ∈ blocks) : u ⊆ s \ t := by
          calc
            u ⊆ blocks.biUnion id := Finset.subset_biUnion_of_mem id hu
            _ = s \ t := hunion
        refine ⟨insert t blocks, ?_, ?_, ?_⟩
        · rw [Finset.biUnion_insert, hunion]
          exact Finset.union_sdiff_of_subset hts
        · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨hpair, ?_⟩
          intro u hu hne
          exact (Finset.disjoint_sdiff : Disjoint t (s \ t)).mono_right (hsub u hu)
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact ⟨htne,htcard,htsum⟩
          · exact hblocks u hu

/-- A nonzero natural number with all prime valuations divisible by `l` is
an exact natural `l`th power. -/
theorem power_of_valuation_congruences {l n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p.Prime → (padicValNat p n : ZMod l) = 0) :
    ∃ z : ℕ, n=z^l := by
  let z := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / l)
  refine ⟨z, ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / l))^l := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hd : l ∣ n.factorization p := by
        rw [Nat.factorization_def _ hprime]
        exact (ZMod.natCast_eq_zero_iff _ l).mp (h p hprime)
      rw [← pow_mul, Nat.mul_comm, Nat.mul_div_cancel' hd]
    _ = z^l := by simp only [z, Finset.prod_pow]

/-- If every small-prime row sums to zero on a set, then that subproduct is a
power: primes at least `k` have zero individual rows in a putative witness. -/
theorem subproduct_power_of_small_row_sums {k n d l q : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^l)
    (s : Finset ℕ) (hs : s ⊆ Finset.range k)
    (hsmall : ∀ p ∈ Nat.primesBelow k,
      ∑ i ∈ s, (padicValNat p (n+i*d) : ZMod l) = 0) :
    ∃ r : ℕ, (∏ i ∈ s, (n+i*d)) = r^l := by
  have hterm : ∀ i ∈ s, n+i*d ≠ 0 := by intro i hi; omega
  have hnonzero : (∏ i ∈ s, (n+i*d)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hterm
  apply power_of_valuation_congruences hnonzero
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have hv := Nat.factorization_prod_apply (p := p) hterm
  simp only [Nat.factorization_def _ hp] at hv
  have hv' := congrArg (fun x : ℕ => (x : ZMod l)) hv
  simp only [Nat.cast_sum] at hv'
  rw [hv']
  by_cases hpk : p < k
  · exact hsmall p (Nat.mem_primesBelow.mpr ⟨hpk,hp⟩)
  · apply Finset.sum_eq_zero
    intro i hi
    exact Erdos672PrimeRows.large_prime_row_eq_zero_of_power hn hk hcop hp
      (by omega) hprod i (Finset.mem_range.mp (hs hi))

/-- The indices of any hypothetical primitive prime-power AP product split
into disjoint nonempty blocks, each with prime-power product and at most
`1+(p-1)π(k-1)` indices.  The cardinal inequality gives a lower bound on
how many blocks occur.  These blocks are not asserted to be progressions. -/
theorem hypothetical_power_partition {k n d p q : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^p) :
    ∃ blocks : Finset (Finset ℕ),
      blocks.biUnion id = Finset.range k ∧
      (blocks : Set (Finset ℕ)).PairwiseDisjoint id ∧
      k ≤ blocks.card * ((Nat.primesBelow k).card*(p-1)+1) ∧
      ∀ s ∈ blocks, s.Nonempty ∧
        s.card ≤ (Nat.primesBelow k).card*(p-1)+1 ∧
        ∃ r, (∏ i ∈ s, (n+i*d))=r^p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let v : ℕ → Nat.primesBelow k → ZMod p :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod p)
  have hsum : ∀ j : Nat.primesBelow k, ∑ i ∈ Finset.range k, v i j = 0 := by
    intro j
    have hj : j.val.Prime := (Nat.mem_primesBelow.mp j.property).2
    simpa [v, Erdos672PrimeRows.valuationRow] using
      Erdos672PrimeRows.sum_valuationRow_eq_zero_of_power hn hj hprod
  obtain ⟨blocks,hunion,hpair,hblocks⟩ :=
    partition_vector_zero_sums p v (Finset.range k) hsum
  refine ⟨blocks,hunion,hpair,?_,?_⟩
  · have hc := Finset.card_biUnion_le_card_mul blocks id
      ((Nat.primesBelow k).card*(p-1)+1) (by
        intro s hs
        simpa using (hblocks s hs).2.1)
    simpa [hunion] using hc
  · intro s hs
    obtain ⟨hsne,hscard,hssum⟩ := hblocks s hs
    have hsub : s ⊆ Finset.range k := by
      calc
        s ⊆ blocks.biUnion id := Finset.subset_biUnion_of_mem id hs
        _ = Finset.range k := hunion
    have hsmall : ∀ r ∈ Nat.primesBelow k,
        ∑ i ∈ s, (padicValNat r (n+i*d) : ZMod p) = 0 := by
      intro r hr
      simpa [v] using hssum ⟨r,hr⟩
    refine ⟨hsne,by simpa using hscard,?_⟩
    exact subproduct_power_of_small_row_sums hn hk hcop hprod s hsub hsmall

/-- An `l`th-power factor of an `l`th-power product has an `l`th-power
complement.  This uses actual divisibility, not a squareclass cancellation
assertion with a missing nonzero hypothesis. -/
theorem complement_power {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (f : ι → ℕ) (l q r : ℕ) (hl : 0 < l) (hts : t ⊆ s)
    (hf : ∀ i ∈ t, f i ≠ 0)
    (hprod : (∏ i ∈ s, f i)=q^l) (hsub : (∏ i ∈ t, f i)=r^l) :
    ∃ z : ℕ, (∏ i ∈ s \ t, f i)=z^l := by
  have hrpow : r^l ≠ 0 := by
    rw [← hsub]
    exact Finset.prod_ne_zero_iff.mpr hf
  have hr : r ≠ 0 := by
    intro h0
    subst r
    simp [hl.ne'] at hrpow
  have hsplit : (∏ i ∈ s \ t, f i) * r^l = q^l := by
    simpa [hsub] using (Finset.prod_sdiff (f := f) hts).trans hprod
  have hdiv : r^l ∣ q^l := ⟨∏ i ∈ s \ t, f i, by simpa [Nat.mul_comm] using hsplit.symm⟩
  obtain ⟨z,hq⟩ := (Nat.pow_dvd_pow_iff hl.ne').mp hdiv
  refine ⟨z, ?_⟩
  have hh : r^l * (∏ i ∈ s \ t, f i) = r^l * z^l := by
    rw [Nat.mul_comm, hsplit, hq, mul_pow]
  exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hrpow) hh

/-- A hypothetical primitive perfect-prime-power AP of length larger than
`1+(p-1)π(k-1)` has two nonempty complementary `p`th-power subproducts.  The
first uses at most that many terms.  Neither index set is claimed to be an AP. -/
theorem hypothetical_power_splits {k n d p q : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hk : 0 < k) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^p)
    (hbound : (Nat.primesBelow k).card*(p-1)+1 < k) :
    ∃ s ⊆ Finset.range k, s.Nonempty ∧
      (Finset.range k \ s).Nonempty ∧
      s.card ≤ (Nat.primesBelow k).card*(p-1)+1 ∧
      (∃ r, (∏ i ∈ s, (n+i*d))=r^p) ∧
      (∃ z, (∏ i ∈ Finset.range k \ s, (n+i*d))=z^p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let v : ℕ → Nat.primesBelow k → ZMod p :=
    fun i r => (padicValNat r.val (n+i*d) : ZMod p)
  have hsize : Fintype.card (Nat.primesBelow k) * (p-1)+1 ≤
      (Finset.range k).card := by simpa using (Nat.le_of_lt hbound)
  obtain ⟨s,hs,hsne,hscard,hsum⟩ :=
    bounded_vector_zero_sum p (Finset.range k) v hsize
  have hproper : (Finset.range k \ s).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hsub
    have hc : k ≤ s.card := by simpa using Finset.card_le_card hsub
    simp only [Fintype.card_coe] at hscard
    omega
  have hsmall : ∀ r ∈ Nat.primesBelow k,
      ∑ i ∈ s, (padicValNat r (n+i*d) : ZMod p) = 0 := by
    intro r hr
    simpa [v] using hsum ⟨r,hr⟩
  obtain ⟨r, hr⟩ := subproduct_power_of_small_row_sums hn hk hcop hprod s hs hsmall
  obtain ⟨z, hz⟩ := complement_power (Finset.range k) s (fun i => n+i*d)
    p q r hp.pos hs (by intro i hi; omega) hprod hr
  refine ⟨s,hs,hsne,hproper,?_,⟨r,hr⟩,⟨z,hz⟩⟩
  simpa using hscard

/-- For every `k ≥ 4`, the small-prime budget is strictly smaller than
`k-1`, because all such primes lie in `[2,k)`. -/
theorem square_budget_lt_length {k : ℕ} (hk : 4 ≤ k) :
    (Nat.primesBelow k).card*(2-1)+1 < k := by
  have hsub : Nat.primesBelow k ⊆ Finset.Ico 2 k := by
    intro p hp
    have h := Nat.mem_primesBelow.mp hp
    exact Finset.mem_Ico.mpr ⟨h.2.two_le,h.1⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Ico] at hc
  omega

/-- In particular the proper square-subproduct split follows at every
length in the original range; it is not asserted that either part is an AP. -/
theorem hypothetical_square_splits {k n d q : ℕ} (hk : 4 ≤ k)
    (hn : 0 < n) (hcop : n.Coprime d)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = q^2) :
    ∃ s ⊆ Finset.range k, s.Nonempty ∧ (Finset.range k \ s).Nonempty ∧
      s.card ≤ (Nat.primesBelow k).card+1 ∧
      (∃ r, (∏ i ∈ s, (n+i*d))=r^2) ∧
      (∃ z, (∏ i ∈ Finset.range k \ s, (n+i*d))=z^2) := by
  have hs := hypothetical_power_splits Nat.prime_two hn (by omega) hcop hprod
    (square_budget_lt_length hk)
  simpa using hs

#print axioms square_budget_lt_length
#print axioms hypothetical_square_splits
#print axioms vector_zero_sum
#print axioms bounded_vector_zero_sum
#print axioms partition_vector_zero_sums
#print axioms power_of_valuation_congruences
#print axioms subproduct_power_of_small_row_sums
#print axioms hypothetical_power_partition
#print axioms complement_power
#print axioms hypothetical_power_splits

end Erdos672ZeroSum
