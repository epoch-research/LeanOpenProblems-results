import Submission.Erdos672EscapingPrimes
import Submission.Erdos672ReductionObstruction

/-!
# Atomic valuation rows and a prime-exponent shortening obstruction

These are partial, unconditional results, not a proof or disproof of the
Erdős conjecture. For `k ≥ 4` and `l ≥ k-1`, an explicit positive increasing
sequence has a perfect-`l`th-power total product, the exact prime-row and
pairwise gcd conditions of a primitive AP, maximal small-row rank when `l`
is prime, and *no* power-product proper index AP of length at least two.
The sequence is proved not to have a common difference; it is not a witness.

The analogous actual primitive buffered AP passes all prime-valuation tests
up to an arbitrary bound but necessarily fails the power condition at a
larger prime. Finally, for every prime `p > m ≥ 2`, a power-product selected
subprogression of a primitive AP is constructed whose normalization loses
the power. Neither admitted declaration in `Submission.Spec` is used.
-/
set_option maxHeartbeats 0
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open Erdos672RowBarrier
namespace Erdos672AtomicRows

/-- No nontrivial `l`th power divides `(k-1)!` if `l >= k-1` and `k >= 2`. -/
theorem large_power_factorial_divisor_eq_one {k l z : ℕ}
    (hk : 2 ≤ k) (hl : k-1 ≤ l) (hdiv : z^l ∣ (k-1).factorial) : z = 1 := by
  have hl0 : 0 < l := by omega
  have hz0 : z ≠ 0 := by
    intro hz
    subst z
    simp [hl0.ne'] at hdiv
    exact Nat.factorial_ne_zero _ hdiv
  by_contra hz1
  obtain ⟨r, hr, hrz⟩ := Nat.exists_prime_and_dvd hz1
  letI : Fact r.Prime := ⟨hr⟩
  have hvz : 1 ≤ padicValNat r z := one_le_padicValNat_of_dvd hz0 hrz
  have hvle : padicValNat r (z^l) ≤ padicValNat r (k-1).factorial := by
    have h := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ hz0)
      (Nat.factorial_ne_zero _)).mpr hdiv) r
    simpa only [Nat.factorization_def _ hr] using h
  rw [padicValNat.pow] at hvle
  have hvlt : padicValNat r (k-1).factorial < k-1 :=
    padicValNat_factorial_lt_of_ne_zero r (by omega)
  nlinarith

/-- A positive-index product of an endpoint zero-sum set is 1. -/
theorem positive_zero_sum_subset_one {k l : ℕ} (s : Finset ℕ)
    (hk : 2 ≤ k) (hl : k-1 ≤ l) (hs : s ⊆ Finset.range k) (h0 : 0 ∉ s)
    (hsum : ∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0) :
    s ⊆ {1} := by
  obtain ⟨z,hz⟩ := (endpoint_zero_sums_iff_index_product_power k l s hs h0).mp hsum
  have hsubset : s ⊆ Finset.Ico 1 k := by
    intro i hi
    have hik := Finset.mem_range.mp (hs hi)
    have hi0 : i ≠ 0 := by intro h; subst i; contradiction
    exact Finset.mem_Ico.mpr ⟨by omega, hik⟩
  have hfac : (∏ i ∈ Finset.Ico 1 k, i) = (k-1).factorial := by
    have h := Finset.prod_Ico_id_eq_factorial (k-1)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h
  have hdiv : (∏ i ∈ s, i) ∣ (k-1).factorial := by
    rw [← hfac]
    exact Finset.prod_dvd_prod_of_subset s (Finset.Ico 1 k) id hsubset
  have hz1 : z = 1 := large_power_factorial_divisor_eq_one hk hl (by simpa [hz] using hdiv)
  have hprod1 : (∏ i ∈ s, i) = 1 := by simpa [hz1] using hz
  have hall : ∀ i ∈ s, i = 1 := Finset.prod_eq_one_iff.mp hprod1
  intro i hi
  exact Finset.mem_singleton.mpr (hall i hi)

/-- A balanced endpoint zero-sum set, or its complement, is contained in
`{1}` when `l >= k-1`. -/
theorem zero_sum_atom {k l : ℕ} (s : Finset ℕ)
    (hk : 2 ≤ k) (hl : k-1 ≤ l) (hs : s ⊆ Finset.range k)
    (hsum : ∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0) :
    s ⊆ {1} ∨ Finset.range k \ s ⊆ {1} := by
  by_cases h0 : 0 ∈ s
  · right
    apply positive_zero_sum_subset_one _ hk hl Finset.sdiff_subset (by simp [h0])
    exact (endpoint_zero_sums_complement k l (by omega) s hs).mp hsum
  · left
    exact positive_zero_sum_subset_one s hk hl hs h0 hsum

/-- The preceding obstruction is an exact classification, not only a bound. -/
theorem zero_sum_iff_atom {k l : ℕ} (s : Finset ℕ)
    (hk : 2 ≤ k) (hl : k-1 ≤ l) (hs : s ⊆ Finset.range k) :
    (∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0) ↔
      s ⊆ {1} ∨ Finset.range k \ s ⊆ {1} := by
  constructor
  · exact zero_sum_atom s hk hl hs
  · intro hh
    have small_zero (t : Finset ℕ) (ht : t ⊆ Finset.range k) (hone : t ⊆ {1}) :
        ∀ r : Nat.primesBelow k, ∑ i ∈ t, endpointColumn k l i r = 0 := by
      have hnot : 0 ∉ t := by
        intro h0
        have h := Finset.mem_singleton.mp (hone h0)
        omega
      apply (endpoint_zero_sums_iff_index_product_power k l t ht hnot).mpr
      refine ⟨1, ?_⟩
      simp only [one_pow]
      apply Finset.prod_eq_one
      intro i hi
      exact Finset.mem_singleton.mp (hone hi)
    rcases hh with hsmall | hsmall
    · exact small_zero s hs hsmall
    · apply (endpoint_zero_sums_complement k l (by omega) s hs).mpr
      exact small_zero _ Finset.sdiff_subset hsmall

/-- For every exponent at least `k-1`, the balanced endpoint profile has
no zero-sum proper index AP of length at least two. -/
theorem no_proper_zero_sum_AP {k l a h m : ℕ}
    (hk : 4 ≤ k) (hl : k-1 ≤ l) (hm : 2 ≤ m) (hmk : m < k)
    (hh : 0 < h) (hend : a+(m-1)*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m, endpointColumn k l (a+j*h) r = 0) := by
  intro hsum
  let I := indexAP a h m
  have hsub : I ⊆ Finset.range k := indexAP_subset (by omega) hend
  have hcard : I.card = m := by
    dsimp [I,indexAP]
    rw [Finset.card_image_of_injective _ (indexAP_injective (a:=a) hh)]
    simp
  have hsumI : ∀ r : Nat.primesBelow k, ∑ i ∈ I, endpointColumn k l i r = 0 := by
    intro r
    dsimp [I,indexAP]
    rw [Finset.sum_image (indexAP_injective (a:=a) hh).injOn]
    exact hsum r
  rcases zero_sum_atom I (by omega) hl hsub hsumI with hsmall | hsmall
  · have hhcard := Finset.card_le_card hsmall
    simp only [Finset.card_singleton,hcard] at hhcard
    omega
  · have hcompcard : (Finset.range k \ I).card = k-m := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
    have hcompne : (Finset.range k \ I).Nonempty := Finset.card_pos.mp (by
      rw [hcompcard]
      omega)
    obtain ⟨x,hx⟩ := hcompne
    have hx1 : x = 1 := Finset.mem_singleton.mp (hsmall hx)
    have h1not : 1 ∉ I := by
      simpa [hx1] using (Finset.mem_sdiff.mp hx).2
    have hmem (x : ℕ) (hxk : x < k) (hx1 : x ≠ 1) : x ∈ I := by
      by_contra hxI
      have hxC : x ∈ Finset.range k \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hxk,hxI⟩
      exact hx1 (Finset.mem_singleton.mp (hsmall hxC))
    have h0I := hmem 0 (by omega) (by omega)
    have h2I := hmem 2 (by omega) (by omega)
    have h3I := hmem 3 (by omega) (by omega)
    dsimp [I,indexAP] at h0I h2I h3I h1not
    obtain ⟨j0,hj0,heq0⟩ := Finset.mem_image.mp h0I
    have ha0 : a = 0 := by omega
    subst a
    obtain ⟨j2,hj2,heq2⟩ := Finset.mem_image.mp h2I
    obtain ⟨j3,hj3,heq3⟩ := Finset.mem_image.mp h3I
    have h2 : h ∣ 2 := ⟨j2, by simpa [Nat.mul_comm] using heq2.symm⟩
    have h3 : h ∣ 3 := ⟨j3, by simpa [Nat.mul_comm] using heq3.symm⟩
    have h1 : h ∣ 1 := by
      have hh := Nat.dvd_sub h3 h2
      simpa using hh
    have heqh : h=1 := Nat.dvd_one.mp h1
    subst h
    apply h1not
    exact Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr (by omega),by simp⟩

/-- Away from the origin, large-exponent endpoint columns are injective. -/
theorem endpoint_positive_columns_injective {k l i j : ℕ}
    (hk : 2 ≤ k) (hl : k-1 ≤ l) (hi : 0 < i) (hj : 0 < j)
    (hik : i < k) (hjk : j < k)
    (heq : endpointColumn k l i = endpointColumn k l j) : i = j := by
  have hval (r x : ℕ) (hr : r.Prime) (hx : 0 < x) (hxk : x < k) :
      padicValNat r x < l := by
    letI : Fact r.Prime := ⟨hr⟩
    have hdiv : x ∣ (k-1).factorial := Nat.dvd_factorial hx (by omega)
    have hle : padicValNat r x ≤ padicValNat r (k-1).factorial := by
      have h := ((Nat.factorization_le_iff_dvd hx.ne' (Nat.factorial_ne_zero _)).mpr hdiv) r
      simpa [Nat.factorization_def _ hr] using h
    have hlt := padicValNat_factorial_lt_of_ne_zero r (show k-1 ≠ 0 by omega)
    omega
  apply Nat.eq_of_factorization_eq hi.ne' hj.ne'
  intro r
  by_cases hr : r.Prime
  · rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    by_cases hrk : r < k
    · have heqr := congrFun heq ⟨r,Nat.mem_primesBelow.mpr ⟨hrk,hr⟩⟩
      have hc : (padicValNat r i : ZMod l) = (padicValNat r j : ZMod l) := by
        simpa [endpointColumn, Erdos672PrimeRows.distanceRow, hi.ne', hj.ne',
          Nat.dist_zero_right] using heqr
      have hmod := (ZMod.natCast_eq_natCast_iff' (padicValNat r i) (padicValNat r j) l).mp hc
      simpa [Nat.mod_eq_of_lt (hval r i hr hi hik), Nat.mod_eq_of_lt (hval r j hr hj hjk)] using hmod
    · have hri : ¬ r ∣ i := Nat.not_dvd_of_pos_of_lt hi (by omega)
      have hrj : ¬ r ∣ j := Nat.not_dvd_of_pos_of_lt hj (by omega)
      rw [padicValNat.eq_zero_of_not_dvd hri, padicValNat.eq_zero_of_not_dvd hrj]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

/-- The zero-center column is distinct from each positive column, witnessed by
an upper-half prime. No no-three-powers theorem is used. -/
theorem endpoint_zero_ne_positive {k l i : ℕ}
    (hk : 4 ≤ k) (hl : k-1 ≤ l) (hi : 0 < i) (hik : i < k) :
    endpointColumn k l 0 ≠ endpointColumn k l i := by
  obtain ⟨r,hr,hrle,hr2⟩ := Erdos672FactorialSecond.upper_prime_le (m:=k-1) (by omega)
  let r' : Nat.primesBelow k := ⟨r,Nat.mem_primesBelow.mpr ⟨by omega,hr⟩⟩
  have hzero : (-1 : ZMod l) ≠ 0 := by
    intro heq
    have hone : (1 : ZMod l) = 0 := neg_eq_zero.mp heq
    have hd : l ∣ 1 := (ZMod.natCast_eq_zero_iff 1 l).mp (by simpa using hone)
    have hle := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hd
    omega
  have hone : (-1 : ZMod l) ≠ 1 := by
    intro heq
    have htwo : (2 : ZMod l) = 0 := by linear_combination -heq
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using htwo)
    have hle := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hd
    omega
  intro heq
  have heqr := congrFun heq r'
  rw [window_row k l 0 (by omega) r' (by simpa [r'] using hr2) (by omega),
    window_row k l i (by omega) r' (by simpa [r'] using hr2) hik] at heqr
  by_cases hir : i = r
  · have h : (-1 : ZMod l) = 1 := by simpa [r', hi.ne', hir, hr.ne_zero] using heqr
    exact hone h
  · have h : (-1 : ZMod l) = 0 := by simpa [r', hi.ne', hir] using heqr
    exact hzero h

/-- Every column is a different color. This is the rainbow canonical-Ramsey
branch, realized for arbitrarily large `k` by taking an exponent `l >= k-1`. -/
theorem endpoint_injective_on_range (k l : ℕ) (hk : 4 ≤ k) (hl : k-1 ≤ l) :
    Set.InjOn (endpointColumn k l) (Finset.range k : Set ℕ) := by
  intro i hi j hj heq
  have hik : i < k := Finset.mem_range.mp hi
  have hjk : j < k := Finset.mem_range.mp hj
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · exact hj0.symm
    · exact False.elim ((endpoint_zero_ne_positive hk hl (Nat.pos_of_ne_zero hj0) hjk) heq)
  · by_cases hj0 : j = 0
    · subst j
      exact False.elim ((endpoint_zero_ne_positive hk hl (Nat.pos_of_ne_zero hi0) hik) heq.symm)
    · exact endpoint_positive_columns_injective (by omega) hl (Nat.pos_of_ne_zero hi0)
        (Nat.pos_of_ne_zero hj0) hik hjk heq

/-- The same absence of short zero-sum APs holds in an explicit positive
primitive progression, not only in an abstract profile. -/
theorem buffered_no_proper_zero_sum_AP {k l z a h m : ℕ}
    (hk : 4 ≤ k) (hl : k-1 ≤ l) (hz : 0 < z)
    (hm : 2 ≤ m) (hmk : m < k) (hh : 0 < h) (hend : a+(m-1)*h < k) :
    ¬ (∀ r : Nat.primesBelow k,
      ∑ j ∈ Finset.range m,
        (padicValNat r.val (Erdos672EscapingPrimes.bufferedStart k l z+(a+j*h)) : ZMod l) = 0) := by
  intro hsum
  apply no_proper_zero_sum_AP hk hl hm hmk hh hend
  exact (Erdos672EscapingPrimes.buffered_selected_row_sums_iff
    k l z a h m (by omega) (by omega) hz (by omega) hend).mp hsum

/-- For every finite bound on the tested primes there is one actual primitive
progression which passes all those valuation tests, has maximal rank, and
has no nontrivial proper zero-sum index AP. Its product is *not* a power. -/
theorem prime_buffer_atomic_countermodel (k p B : ℕ) [Fact p.Prime]
    (hk : 4 ≤ k) (hp : k-1 ≤ p) :
    ∃ n q : ℕ, 0 < n ∧ n.Coprime 1 ∧ q.Prime ∧ B < q ∧
      Erdos672RankZeroSum.apValueRank k n 1 p = (Nat.primesBelow k).card ∧
      (∀ r : Nat.primesBelow k,
        ∑ i ∈ Finset.range k, (padicValNat r.val (n+i) : ZMod p) = 0) ∧
      (∀ r, r.Prime → k ≤ r → r ≤ B → ∀ i < k,
        (padicValNat r (n+i) : ZMod p) = 0) ∧
      (∀ a h m, 2 ≤ m → m < k → 0 < h → a+(m-1)*h < k →
        ¬ (∀ r : Nat.primesBelow k,
          ∑ j ∈ Finset.range m, (padicValNat r.val (n+(a+j*h)) : ZMod p) = 0)) ∧
      padicValNat q (∏ i ∈ Finset.range k, (n+i)) = 1 ∧
      (∀ w, (∏ i ∈ Finset.range k, (n+i)) ≠ w^p) := by
  obtain ⟨z,q,hz,hbuf,hn,hcop,hq,hBq,hrank,hbalanced,hlarge,hprodbound,hval,hnopow⟩ :=
    Erdos672EscapingPrimes.escaping_prime_countermodel_full_rank k p B 1 (by omega) (by omega)
  refine ⟨Erdos672EscapingPrimes.bufferedStart k p z,q,hn,hcop,hq,hBq,hrank,
    hbalanced,hlarge,?_,hval,hnopow⟩
  intro a h m hm hmk hh hend
  exact buffered_no_proper_zero_sum_AP hk hp hz hm hmk hh hend

/-- For any prime exponent exceeding a target length of at least two,
there is a positive nonprimitive power-product AP whose gcd-normalization
is not a power. This includes every odd prime `p >= 5` with target length 4. -/
theorem nonprimitive_power_normalization_fails (m p : ℕ) [Fact p.Prime]
    (hm : 2 ≤ m) (hmp : m < p) :
    ∃ c q : ℕ, 1 < c ∧
      (∏ i ∈ Finset.range m, (c+i*c)) = q^p ∧
      ¬ ∃ w : ℕ, (∏ i ∈ Finset.range m, (1+i)) = w^p := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hnotp : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hmp
  have hcop : m.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnotp).symm
  obtain ⟨a,b,hbez⟩ := Erdos672ReductionObstruction.exists_weighted_bezout hp0 hcop
  let c := m.factorial^a
  have hc : 0 < c := pow_pos (Nat.factorial_pos _) _
  have hfac2 : 2 ≤ m.factorial := le_trans hm (Nat.self_le_factorial m)
  have hnot : ¬ ∃ w : ℕ, (∏ i ∈ Finset.range m, (1+i)) = w^p := by
    rintro ⟨w,hw⟩
    have hw' : m.factorial = w^p := by simpa [Nat.add_comm] using hw
    have hw1 : w=1 := large_power_factorial_divisor_eq_one (k:=m+1) (l:=p)
      (by omega) (by omega) (by simpa using (show w^p ∣ m.factorial by rw [hw']))
    rw [hw1] at hw'
    simp at hw'
    omega
  have hprod : (∏ i ∈ Finset.range m, (c+i*c)) = (m.factorial^b)^p := by
    calc
      (∏ i ∈ Finset.range m, (c+i*c)) = ∏ i ∈ Finset.range m, c*(i+1) := by
        apply Finset.prod_congr rfl
        intro i hi
        ring
      _ = c^m * m.factorial := by simp [Finset.prod_mul_distrib]
      _ = m.factorial^(a*m+1) := by simp [c, pow_mul, pow_succ]
      _ = m.factorial^(b*p) := by
        have hh : a*m+1=b*p := by nlinarith [hbez]
        rw [hh]
      _ = (m.factorial^b)^p := by rw [pow_mul]
  have hc1 : 1 < c := by
    by_contra! h
    have heq : c=1 := by omega
    apply hnot
    refine ⟨m.factorial^b, ?_⟩
    simpa [heq] using hprod
  exact ⟨c,m.factorial^b,hc1,hprod,hnot⟩

/-- The same bad normalization can occur when the selected progression is a
subprogression of the positive primitive progression `1,2,3,...`. The full
source product is not asserted to be a power. -/
theorem bad_normalization_occurs_inside_primitive_AP (m p : ℕ) [Fact p.Prime]
    (hm : 2 ≤ m) (hmp : m < p) :
    ∃ c q, 1 < c ∧ (m-1)*c+(c-1) < m*c ∧
      (∏ i ∈ Finset.range m, (1+((c-1)+i*c))) = q^p ∧
      ¬ ∃ w, (∏ i ∈ Finset.range m, (1+i))=w^p := by
  obtain ⟨c,q,hc,hpow,hnot⟩ := nonprimitive_power_normalization_fails m p hm hmp
  refine ⟨c,q,hc,?_,?_,hnot⟩
  · have hmult : (m-1)*c+c = m*c := by
      have h := congrArg (fun x : ℕ => x*c) (Nat.sub_add_cancel (show 1 ≤ m by omega))
      simpa [Nat.add_mul] using h
    omega
  · convert hpow using 2 <;> omega

/-- Artificial factors realizing *all* valuation constraints, without
asserting the much stronger common-difference equations. -/
def atomicBase (k l i : ℕ) : ℕ :=
  if i=0 then ((k-1).factorial)^(l-1) else i

def atomicFactor (k l : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  atomicBase k l i * u i^l

theorem atomicBase_positive (k l i : ℕ) : 0 < atomicBase k l i := by
  by_cases h : i=0
  · simp [atomicBase,h,Nat.factorial_pos]
  · simp [atomicBase,h,Nat.pos_of_ne_zero h]

theorem atomicFactor_positive (k l : ℕ) (u : ℕ → ℕ) (i : ℕ)
    (hu : 0 < u i) : 0 < atomicFactor k l u i :=
  Nat.mul_pos (atomicBase_positive k l i) (pow_pos hu _)

/-- The base numbers themselves have a perfect-power product. -/
theorem atomicBase_product (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (∏ i ∈ Finset.range k, atomicBase k l i) = ((k-1).factorial)^l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.prod_range_succ']
  simp only [atomicBase, Nat.succ_sub_one, Nat.succ_ne_zero, if_false, if_true,
    ← Nat.add_one, Finset.prod_range_add_one_eq_factorial]
  have he : l-1+1=l := Nat.sub_add_cancel (by omega)
  calc
    k.factorial * k.factorial^(l-1) = k.factorial^((l-1)+1) := by rw [pow_succ]; ring
    _ = k.factorial^l := by rw [he]

/-- Multiplying each artificial factor by any `l`th power preserves the full
perfect-power product. In particular one may choose scales making the factors
strictly increasing, but they are not asserted to form an AP. -/
theorem atomicFactor_product (k l : ℕ) (u : ℕ → ℕ) (hk : 0 < k) (hl : 0 < l) :
    (∏ i ∈ Finset.range k, atomicFactor k l u i) =
      (((k-1).factorial) * (∏ i ∈ Finset.range k, u i))^l := by
  simp only [atomicFactor, Finset.prod_mul_distrib, Finset.prod_pow,
    atomicBase_product k l hk hl, mul_pow]

/-- All small-prime valuation rows of the artificial factors are exactly
balanced distance rows, for any positive per-factor power scales. -/
theorem atomicFactor_small_profile (k l i : ℕ) (u : ℕ → ℕ)
    (hk : 0 < k) (hl : 1 ≤ l) (hui : 0 < u i) (hi : i < k)
    (r : Nat.primesBelow k) :
    (padicValNat r.val (atomicFactor k l u i) : ZMod l) = endpointColumn k l i r := by
  have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
  letI : Fact r.val.Prime := ⟨hr⟩
  rw [atomicFactor, padicValNat.mul (atomicBase_positive k l i).ne' (pow_ne_zero _ hui.ne'),
    padicValNat.pow, Nat.cast_add, Nat.cast_mul]
  simp only [ZMod.natCast_self, zero_mul, add_zero]
  by_cases hi0 : i=0
  · subst i
    rw [atomicBase, if_pos rfl, padicValNat.pow, Nat.cast_mul,
      endpoint_zero_eq_factorial k l hk r]
    have he : ((l-1 : ℕ) : ZMod l) = -1 := by
      rw [Nat.cast_sub hl]
      simp
    rw [he]
    ring
  · simp [atomicBase, hi0, endpointColumn, Erdos672PrimeRows.distanceRow, Nat.dist_zero_right]

/-- Every prime at least the length has zero individual row modulo the
exponent, for all choices of the positive scales. -/
theorem atomicFactor_large_profile (k l i r : ℕ) (u : ℕ → ℕ)
    (hi : i < k) (hui : 0 < u i) (hr : r.Prime) (hrk : k ≤ r) :
    (padicValNat r (atomicFactor k l u i) : ZMod l) = 0 := by
  letI : Fact r.Prime := ⟨hr⟩
  have hnotF : ¬ r ∣ (k-1).factorial := by
    intro h
    have hh := hr.dvd_factorial.mp h
    omega
  have hbase : padicValNat r (atomicBase k l i)=0 := by
    by_cases hi0 : i=0
    · simp [atomicBase,hi0,padicValNat.pow, padicValNat.eq_zero_of_not_dvd hnotF]
    · have hi' : 0 < i := Nat.pos_of_ne_zero hi0
      have hnot : ¬r ∣ i := Nat.not_dvd_of_pos_of_lt hi' (by omega)
      simp [atomicBase,hi0,padicValNat.eq_zero_of_not_dvd hnot]
  rw [atomicFactor, padicValNat.mul (atomicBase_positive k l i).ne' (pow_ne_zero _ hui.ne'),
    padicValNat.pow, hbase]
  simp

/-- For the artificial factors, unlike the buffered genuine AP, all
large-prime rows vanish, so a subproduct is a power exactly when its
small-prime row sums vanish. -/
theorem atomicFactor_subproduct_iff_rows {k l : ℕ} (u : ℕ → ℕ) (s : Finset ℕ)
    (hk : 0 < k) (hl : 1 ≤ l) (hu : ∀ i < k, 0 < u i) (hs : s ⊆ Finset.range k) :
    (∃ z, (∏ i ∈ s, atomicFactor k l u i)=z^l) ↔
      ∀ r : Nat.primesBelow k, ∑ i ∈ s, endpointColumn k l i r = 0 := by
  have hterm : ∀ i ∈ s, atomicFactor k l u i ≠ 0 := by
    intro i hi
    exact (atomicFactor_positive k l u i (hu i (Finset.mem_range.mp (hs hi)))).ne'
  have hv (r : ℕ) (hr : r.Prime) :
      padicValNat r (∏ i ∈ s, atomicFactor k l u i) =
        ∑ i ∈ s, padicValNat r (atomicFactor k l u i) := by
    have h := Nat.factorization_prod_apply (p:=r) hterm
    simpa [Nat.factorization_def _ hr] using h
  constructor
  · rintro ⟨z,hz⟩ r
    have hr : r.val.Prime := (Nat.mem_primesBelow.mp r.property).2
    letI : Fact r.val.Prime := ⟨hr⟩
    have hcast : (∑ i ∈ s, (padicValNat r.val (atomicFactor k l u i) : ZMod l)) = 0 := by
      rw [← Nat.cast_sum, ← hv r.val hr, hz, padicValNat.pow, Nat.cast_mul]
      simp
    calc
      (∑ i ∈ s, endpointColumn k l i r) =
          ∑ i ∈ s, (padicValNat r.val (atomicFactor k l u i) : ZMod l) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (atomicFactor_small_profile k l i u hk hl
          (hu i (Finset.mem_range.mp (hs hi))) (Finset.mem_range.mp (hs hi)) r).symm
      _ = 0 := hcast
  · intro hsum
    have hnonzero : (∏ i ∈ s, atomicFactor k l u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hterm
    apply Erdos672ZeroSum.power_of_valuation_congruences hnonzero
    intro r hr
    rw [hv r hr, Nat.cast_sum]
    by_cases hrk : r < k
    · let r' : Nat.primesBelow k := ⟨r,Nat.mem_primesBelow.mpr ⟨hrk,hr⟩⟩
      calc
        (∑ i ∈ s, (padicValNat r (atomicFactor k l u i) : ZMod l)) =
            ∑ i ∈ s, endpointColumn k l i r' := by
          apply Finset.sum_congr rfl
          intro i hi
          exact atomicFactor_small_profile k l i u hk hl
            (hu i (Finset.mem_range.mp (hs hi))) (Finset.mem_range.mp (hs hi)) r'
        _ = 0 := hsum r'
    · apply Finset.sum_eq_zero
      intro i hi
      exact atomicFactor_large_profile k l i r u (Finset.mem_range.mp (hs hi))
        (hu i (Finset.mem_range.mp (hs hi))) hr (by omega)

/-- Among the artificial factors, only the empty set, the one-element set
`{1}`, the full set, and the full set without `1` have a power product. -/
theorem atomicFactor_power_subset_classification {k l : ℕ}
    (u : ℕ → ℕ) (s : Finset ℕ) (hk : 2 ≤ k) (hl : k-1 ≤ l)
    (hu : ∀ i < k, 0 < u i) (hs : s ⊆ Finset.range k) :
    (∃ z, (∏ i ∈ s, atomicFactor k l u i)=z^l) ↔
      s ⊆ {1} ∨ Finset.range k \ s ⊆ {1} := by
  rw [atomicFactor_subproduct_iff_rows u s (by omega) (by omega) hu hs]
  exact zero_sum_iff_atom s hk hl hs

/-- The synthetic factors have a perfect-power total product but no proper
power subproduct whose indices form an AP of at least two terms. -/
theorem atomicFactor_no_proper_power_AP {k l a h m : ℕ} (u : ℕ → ℕ)
    (hk : 4 ≤ k) (hl : k-1 ≤ l) (hu : ∀ i < k, 0 < u i)
    (hm : 2 ≤ m) (hmk : m < k) (hh : 0 < h) (hend : a+(m-1)*h < k) :
    ¬ ∃ z, (∏ j ∈ Finset.range m, atomicFactor k l u (a+j*h))=z^l := by
  rintro ⟨z,hz⟩
  let I := indexAP a h m
  have hsub : I ⊆ Finset.range k := indexAP_subset (by omega) hend
  have hprodI : (∏ i ∈ I, atomicFactor k l u i) = z^l := by
    dsimp [I,indexAP]
    rw [Finset.prod_image (indexAP_injective (a:=a) hh).injOn]
    exact hz
  have hsumI := (atomicFactor_subproduct_iff_rows u I (by omega) (by omega) hu hsub).mp ⟨z,hprodI⟩
  apply no_proper_zero_sum_AP hk hl hm hmk hh hend
  intro r
  have h := hsumI r
  dsimp [I,indexAP] at h
  rwa [Finset.sum_image (indexAP_injective (a:=a) hh).injOn] at h

/-- Distinct, increasing primes larger than the whole factorial skeleton. -/
noncomputable def primeScale (k i : ℕ) : ℕ :=
  if i=0 then 1 else Nat.nth Nat.Prime ((k-1).factorial+i)

theorem primeScale_positive (k i : ℕ) : 0 < primeScale k i := by
  by_cases hi : i=0
  · simp [primeScale,hi]
  · simpa [primeScale,hi] using (Nat.prime_nth_prime ((k-1).factorial+i)).pos

theorem primeScale_prime (k i : ℕ) (hi : 0 < i) : (primeScale k i).Prime := by
  simpa [primeScale,hi.ne'] using Nat.prime_nth_prime ((k-1).factorial+i)

theorem primeScale_large (k i : ℕ) (hi : 0 < i) :
    (k-1).factorial < primeScale k i ∧ k < primeScale k i := by
  have hbound := Nat.add_two_le_nth_prime ((k-1).factorial+i)
  have hfact := Nat.self_le_factorial (k-1)
  simp only [primeScale,hi.ne',if_false]
  omega

theorem primeScale_increasing (k i j : ℕ) (hi : 0 < i) (hij : i < j) :
    primeScale k i < primeScale k j := by
  have hj : 0 < j := by omega
  simp only [primeScale,hi.ne',hj.ne',if_false]
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)

/-- By selecting distinct large prime power scales, the artificial perfect-
power example can be made strictly increasing, while still being non-AP. -/
theorem atomicFactor_strictly_increasing (k l i j : ℕ) (hl : 0 < l) (hij : i < j) :
    atomicFactor k l (primeScale k) i < atomicFactor k l (primeScale k) j := by
  have hj : 0 < j := by omega
  by_cases hi : i = 0
  · subst i
    have hFle : ((k-1).factorial)^(l-1) ≤ ((k-1).factorial)^l :=
      Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
    have hFlt : ((k-1).factorial)^l < (primeScale k j)^l :=
      Nat.pow_lt_pow_left (primeScale_large k j hj).1 hl.ne'
    have hjmul : (primeScale k j)^l ≤ j*(primeScale k j)^l :=
      Nat.le_mul_of_pos_left _ hj
    have hfinal := lt_of_le_of_lt hFle (lt_of_lt_of_le hFlt hjmul)
    simpa [atomicFactor,atomicBase,primeScale,hj.ne'] using hfinal
  · have hi' : 0 < i := Nat.pos_of_ne_zero hi
    have hpow : (primeScale k i)^l < (primeScale k j)^l :=
      Nat.pow_lt_pow_left (primeScale_increasing k i j hi' hij) hl.ne'
    have hmul : i*(primeScale k i)^l ≤ j*(primeScale k i)^l :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hij)
    have hmul' : j*(primeScale k i)^l < j*(primeScale k j)^l :=
      (Nat.mul_lt_mul_left hj).mpr hpow
    have hfinal := lt_of_le_of_lt hmul hmul'
    simpa [atomicFactor,atomicBase,hi,hj.ne'] using hfinal

/-- A new prime scale is coprime to every positive index below the length. -/
theorem primeScale_coprime_index (k i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hjk : j < k) :
    (primeScale k i).Coprime j := by
  apply (primeScale_prime k i hi).coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt hj (by have := (primeScale_large k i hi).2; omega)

/-- Even the exact pairwise gcd constraints of a primitive AP hold for the
artificial factors. They nonetheless fail the common-difference equations. -/
theorem atomicFactor_exact_pair_gcd {k l i j : ℕ} (hl : 2 ≤ l)
    (hij : i < j) (hjk : j < k) :
    Nat.gcd (atomicFactor k l (primeScale k) i) (atomicFactor k l (primeScale k) j) =
      Nat.gcd (atomicFactor k l (primeScale k) i) (j-i) := by
  have hj : 0 < j := by omega
  by_cases hi : i=0
  · subst i
    let F := (k-1).factorial
    let X := primeScale k j
    have hF : 0 < F := Nat.factorial_pos _
    have hXgt : F < X := (primeScale_large k j hj).1
    have hXF : X.Coprime F := (primeScale_prime k j hj).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hF hXgt)
    have hXpow : (X^l).Coprime (F^(l-1)) := hXF.pow l (l-1)
    have hjF : j ∣ F := Nat.dvd_factorial hj (by omega)
    have hjFpow : j ∣ F^(l-1) := dvd_pow hjF (by omega)
    have hcancel : Nat.gcd (F^(l-1)) (j*X^l) = Nat.gcd (F^(l-1)) j := by
      calc
        _ = Nat.gcd (j*X^l) (F^(l-1)) := Nat.gcd_comm _ _
        _ = Nat.gcd j (F^(l-1)) := hXpow.gcd_mul_right_cancel j
        _ = Nat.gcd (F^(l-1)) j := Nat.gcd_comm _ _
    simpa [atomicFactor,atomicBase,primeScale,hj.ne',F,X] using hcancel
  · have hi' : 0 < i := Nat.pos_of_ne_zero hi
    let X := primeScale k i
    let Y := primeScale k j
    have hXY : X.Coprime Y := (Nat.coprime_primes (primeScale_prime k i hi')
      (primeScale_prime k j hj)).mpr (ne_of_lt (primeScale_increasing k i j hi' hij))
    have hXj : X.Coprime j := primeScale_coprime_index k i j hi' hj hjk
    have hYi : Y.Coprime i := primeScale_coprime_index k j i hj hi' (by omega)
    have hXdiff : X.Coprime (j-i) := primeScale_coprime_index k i (j-i)
      hi' (by omega) (by omega)
    have hXjY : (X^l).Coprime (j*Y^l) := (hXj.mul_right (hXY.pow_right l)).pow_left l
    have hYpowi : (Y^l).Coprime i := hYi.pow_left l
    have hXpowdiff : (X^l).Coprime (j-i) := hXdiff.pow_left l
    have hfull : Nat.gcd (i*X^l) (j*Y^l) = Nat.gcd i j := by
      calc
        _ = Nat.gcd i (j*Y^l) := hXjY.gcd_mul_right_cancel i
        _ = Nat.gcd (j*Y^l) i := Nat.gcd_comm _ _
        _ = Nat.gcd j i := hYpowi.gcd_mul_right_cancel j
        _ = Nat.gcd i j := Nat.gcd_comm _ _
    have hdist : Nat.gcd (i*X^l) (j-i) = Nat.gcd i j := by
      calc
        _ = Nat.gcd i (j-i) := hXpowdiff.gcd_mul_right_cancel i
        _ = Nat.gcd i j := Nat.gcd_sub_self_right (by omega)
    have hres := hfull.trans hdist.symm
    simpa [atomicFactor,atomicBase,hi,hj.ne',X,Y] using hres

/-- The three first artificial terms already have a strictly positive second
difference, so this is not a genuine arithmetic progression. -/
theorem atomicFactor_not_three_AP (k l : ℕ) (hl : 0 < l) :
    2*atomicFactor k l (primeScale k) 1 <
      atomicFactor k l (primeScale k) 0 + atomicFactor k l (primeScale k) 2 := by
  have hpow : (primeScale k 1)^l < (primeScale k 2)^l :=
    Nat.pow_lt_pow_left (primeScale_increasing k 1 2 (by omega) (by omega)) hl.ne'
  have h0 : 0 < atomicFactor k l (primeScale k) 0 :=
    atomicFactor_positive k l _ 0 (primeScale_positive k 0)
  have h1 : atomicFactor k l (primeScale k) 1 = (primeScale k 1)^l := by simp [atomicFactor,atomicBase]
  have h2 : atomicFactor k l (primeScale k) 2 = 2*(primeScale k 2)^l := by simp [atomicFactor,atomicBase]
  rw [h1,h2]
  nlinarith

/-- The synthetic factors also attain the maximum possible row rank. -/
theorem atomicFactor_full_rank (k p : ℕ) [Fact p.Prime] (hk : 0 < k) :
    Erdos672RankZeroSum.valueRank p (Finset.range k)
      (fun i (r : Nat.primesBelow k) =>
        (padicValNat r.val (atomicFactor k p (primeScale k) i) : ZMod p)) =
        (Nat.primesBelow k).card := by
  classical
  have himage : (fun i (r : Nat.primesBelow k) =>
      (padicValNat r.val (atomicFactor k p (primeScale k) i) : ZMod p)) ''
        (Finset.range k : Set ℕ) = endpointColumn k p '' (Finset.range k : Set ℕ) := by
    apply Set.image_congr
    intro i hi
    funext r
    exact atomicFactor_small_profile k p i (primeScale k) hk
      (by have := (Fact.out : p.Prime).two_le; omega) (primeScale_positive k i)
      (Finset.mem_range.mp hi) r
  unfold Erdos672RankZeroSum.valueRank
  rw [himage]
  change Erdos672RankZeroSum.valueRank p (Finset.range k) (endpointColumn k p) = _
  exact endpoint_full_rank k p

/-- The synthetic factors' full valuation colors are injective: the canonical
rainbow branch is compatible with product power and all prime-row conditions. -/
theorem atomicFactor_rainbow (k l : ℕ) (hk : 4 ≤ k) (hl : k-1 ≤ l) :
    Set.InjOn (fun i (r : Nat.primesBelow k) =>
      (padicValNat r.val (atomicFactor k l (primeScale k) i) : ZMod l))
        (Finset.range k : Set ℕ) := by
  intro i hi j hj heq
  have hik : i < k := Finset.mem_range.mp hi
  have hjk : j < k := Finset.mem_range.mp hj
  have heq' : endpointColumn k l i = endpointColumn k l j := by
    funext r
    calc
      endpointColumn k l i r =
          (padicValNat r.val (atomicFactor k l (primeScale k) i) : ZMod l) :=
        (atomicFactor_small_profile k l i (primeScale k) (by omega) (by omega)
          (primeScale_positive k i) hik r).symm
      _ = (padicValNat r.val (atomicFactor k l (primeScale k) j) : ZMod l) := congrFun heq r
      _ = endpointColumn k l j r := atomicFactor_small_profile k l j (primeScale k)
        (by omega) (by omega) (primeScale_positive k j) hjk r
  exact endpoint_injective_on_range k l hk hl hi hj heq'

/-- The small-prime rows are balanced in the synthetic model. -/
theorem atomicFactor_balanced (k l : ℕ) (hk : 0 < k) (hl : 1 ≤ l)
    (r : Nat.primesBelow k) :
    ∑ i ∈ Finset.range k,
      (padicValNat r.val (atomicFactor k l (primeScale k) i) : ZMod l) = 0 := by
  calc
    _ = ∑ i ∈ Finset.range k, endpointColumn k l i r := by
      apply Finset.sum_congr rfl
      intro i hi
      exact atomicFactor_small_profile k l i (primeScale k) hk hl
        (primeScale_positive k i) (Finset.mem_range.mp hi) r
    _ = 0 := endpoint_balanced k l hk r

/-- A single theorem packages the complete atomic obstruction. The
conclusion explicitly says that the constructed sequence is not an AP. -/
theorem atomic_prime_countermodel (k p : ℕ) [Fact p.Prime]
    (hk : 4 ≤ k) (hp : k-1 ≤ p) :
    ∃ (A : ℕ → ℕ) (q : ℕ),
      (∀ i < k, 0 < A i) ∧
      (∀ i j, i < j → j < k → A i < A j) ∧
      (∀ i j, i < j → j < k → Nat.gcd (A i) (A j) = Nat.gcd (A i) (j-i)) ∧
      (∏ i ∈ Finset.range k, A i) = q^p ∧
      (∀ i < k, ∀ r, r.Prime → k ≤ r → (padicValNat r (A i) : ZMod p) = 0) ∧
      (∀ i < k, ∀ r : Nat.primesBelow k,
        (padicValNat r.val (A i) : ZMod p) = endpointColumn k p i r) ∧
      (∀ r : Nat.primesBelow k, ∑ i ∈ Finset.range k, (padicValNat r.val (A i) : ZMod p) = 0) ∧
      Erdos672RankZeroSum.valueRank p (Finset.range k)
        (fun i (r : Nat.primesBelow k) => (padicValNat r.val (A i) : ZMod p)) =
          (Nat.primesBelow k).card ∧
      Set.InjOn (fun i (r : Nat.primesBelow k) => (padicValNat r.val (A i) : ZMod p))
        (Finset.range k : Set ℕ) ∧
      (∀ s : Finset ℕ, s ⊆ Finset.range k →
        ((∃ z, (∏ i ∈ s, A i) = z^p) ↔
          s ⊆ {1} ∨ Finset.range k \ s ⊆ {1})) ∧
      (∀ a h m, 2 ≤ m → m < k → 0 < h → a+(m-1)*h < k →
        ¬ ∃ z, (∏ j ∈ Finset.range m, A (a+j*h))=z^p) ∧
      2*A 1 < A 0+A 2 := by
  let A := atomicFactor k p (primeScale k)
  let q := (k-1).factorial * (∏ i ∈ Finset.range k, primeScale k i)
  refine ⟨A,q,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact atomicFactor_positive k p _ i (primeScale_positive k i)
  · intro i j hij hj
    exact atomicFactor_strictly_increasing k p i j (Fact.out : p.Prime).pos hij
  · intro i j hij hj
    exact atomicFactor_exact_pair_gcd (Fact.out : p.Prime).two_le hij hj
  · exact atomicFactor_product k p _ (by omega) (Fact.out : p.Prime).pos
  · intro i hi r hr hkr
    exact atomicFactor_large_profile k p i r _ hi (primeScale_positive k i) hr hkr
  · intro i hi r
    exact atomicFactor_small_profile k p i _ (by omega) (Fact.out : p.Prime).pos
      (primeScale_positive k i) hi r
  · intro r
    exact atomicFactor_balanced k p (by omega) (by have := (Fact.out : p.Prime).two_le; omega) r
  · exact atomicFactor_full_rank k p (by omega)
  · exact atomicFactor_rainbow k p hk hp
  · intro s hs
    exact atomicFactor_power_subset_classification _ s (by omega) hp
      (fun i _ => primeScale_positive k i) hs
  · intro a h m hm hmk hh hend
    exact atomicFactor_no_proper_power_AP _ hk hp (fun i _ => primeScale_positive k i)
      hm hmk hh hend
  · exact atomicFactor_not_three_AP k p (Fact.out : p.Prime).pos

#print axioms atomic_prime_countermodel

/-- A compact explicit odd-prime instance of the artificial model. -/
def exampleScale (i : ℕ) : ℕ :=
  if i=0 then 1 else if i=1 then 29 else if i=2 then 31 else if i=3 then 37 else 41

def exampleFactor (i : ℕ) : ℕ := atomicFactor 5 5 exampleScale i

theorem exampleScale_positive (i : ℕ) : 0 < exampleScale i := by
  simp only [exampleScale]
  split_ifs <;> norm_num

theorem example_values :
    exampleFactor 0 = 331776 ∧ exampleFactor 1 = 20511149 ∧
    exampleFactor 2 = 57258302 ∧ exampleFactor 3 = 208031871 ∧
    exampleFactor 4 = 463424804 := by
  norm_num [exampleFactor,atomicFactor,atomicBase,exampleScale]

theorem example_perfect_fifth :
    (∏ i ∈ Finset.range 5, exampleFactor i) = (24*29*31*37*41)^5 := by
  norm_num [exampleFactor,atomicFactor,atomicBase,exampleScale,Finset.prod_range_succ]

theorem example_increasing :
    exampleFactor 0 < exampleFactor 1 ∧ exampleFactor 1 < exampleFactor 2 ∧
    exampleFactor 2 < exampleFactor 3 ∧ exampleFactor 3 < exampleFactor 4 := by
  norm_num [exampleFactor,atomicFactor,atomicBase,exampleScale]

theorem example_pair_gcd (i j : ℕ) (hij : i < j) (hj : j < 5) :
    Nat.gcd (exampleFactor i) (exampleFactor j) = Nat.gcd (exampleFactor i) (j-i) := by
  have hi : i ≤ 3 := by omega
  have hj' : j ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;>
    norm_num [exampleFactor,atomicFactor,atomicBase,exampleScale] at *

theorem example_power_subsets (s : Finset ℕ) (hs : s ⊆ Finset.range 5) :
    (∃ z, (∏ i ∈ s, exampleFactor i)=z^5) ↔
      s ⊆ {1} ∨ Finset.range 5 \ s ⊆ {1} := by
  exact atomicFactor_power_subset_classification exampleScale s (by omega) (by omega)
    (fun i _ => exampleScale_positive i) hs

theorem example_not_AP : 2*exampleFactor 1 < exampleFactor 0+exampleFactor 2 := by
  norm_num [exampleFactor,atomicFactor,atomicBase,exampleScale]

#print axioms example_values
#print axioms example_perfect_fifth
#print axioms example_pair_gcd
#print axioms example_power_subsets
#print axioms example_not_AP
#print axioms atomicFactor_full_rank
#print axioms atomicFactor_rainbow
#print axioms atomicFactor_balanced
#print axioms atomicFactor_exact_pair_gcd
#print axioms atomicFactor_not_three_AP
#print axioms atomicFactor_strictly_increasing
#print axioms atomicFactor_no_proper_power_AP
#print axioms atomicFactor_subproduct_iff_rows
#print axioms atomicFactor_power_subset_classification
#print axioms atomicFactor_small_profile
#print axioms atomicFactor_large_profile
#print axioms atomicBase_product
#print axioms atomicFactor_product
#print axioms nonprimitive_power_normalization_fails
#print axioms bad_normalization_occurs_inside_primitive_AP
#print axioms buffered_no_proper_zero_sum_AP
#print axioms prime_buffer_atomic_countermodel
#print axioms endpoint_positive_columns_injective
#print axioms endpoint_zero_ne_positive
#print axioms endpoint_injective_on_range
#print axioms large_power_factorial_divisor_eq_one
#print axioms positive_zero_sum_subset_one
#print axioms zero_sum_atom
#print axioms zero_sum_iff_atom
#print axioms no_proper_zero_sum_AP
end Erdos672AtomicRows
