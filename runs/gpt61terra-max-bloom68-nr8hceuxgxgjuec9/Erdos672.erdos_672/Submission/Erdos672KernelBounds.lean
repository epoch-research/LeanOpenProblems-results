import Submission.Erdos672HeightPartial
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Squarefree products and the Erdős 672 prime budget

The numbers `squarefreeAt i` are the positive squarefree integers in increasing
order, indexed from zero. `squarefreeProduct k` is the `S(k)` of
`Erdos672Deletion.md`, and `Erdos672HeightPartial.squarefreeCoreBudget` is
its `M(k)`.

The global comparison follows from two elementary estimates. Multiples of
four give `k! * 5^(k-11) ≤ S(k) * 4^(k-11)`. For the upper bound, set

`E(k) = 2^(k/4+k/8+k/16) * 3^(k/9+k/27) * 5^(k/25)`.

Legendre's formula and a carry in the central binomial coefficient imply the
stronger divisibility `M(k) * E(k) ∣ k! * (2*(k/2)).choose (k/2)`. A
kernel-checked base interval and a supermultiplicative 32-step argument show
that these bounds imply `M(k) < S(k)` for all `k ≥ 110`. The smaller range is
checked by a finite sieve proved equal to the abstract squarefree enumeration.
At length 8 the arithmetic comparison fails; the final height theorem instead
uses the independent 2-adic argument in `Erdos672HeightPartial`.

The global comparison, repeated-core assertion, height inequality, and
above-height exclusion are proved below. They do not settle the unrestricted
Erdős 672 conjecture, which remains open in the complementary height region.
-/

open scoped BigOperators
open Finset

namespace Erdos672KernelBounds

/-- There are infinitely many squarefree naturals, since every prime is squarefree. -/
theorem infinite_squarefree : {n : ℕ | Squarefree n}.Infinite :=
  Nat.infinite_setOfPred_prime.mono (fun _ hp => hp.squarefree)

/-- The `(i+1)`st positive squarefree natural number. -/
noncomputable def squarefreeAt (i : ℕ) : ℕ := Nat.nth Squarefree i

/-- Product of the first `k` positive squarefree numbers. -/
noncomputable def squarefreeProduct (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, squarefreeAt i

theorem squarefreeAt_squarefree (i : ℕ) : Squarefree (squarefreeAt i) :=
  Nat.nth_mem_of_infinite infinite_squarefree i

theorem squarefreeAt_strictMono : StrictMono squarefreeAt :=
  Nat.nth_strictMono infinite_squarefree

theorem squarefreeAt_pos (i : ℕ) : 0 < squarefreeAt i :=
  Nat.pos_of_ne_zero (squarefreeAt_squarefree i).ne_zero

theorem index_succ_le_squarefreeAt (i : ℕ) : i + 1 ≤ squarefreeAt i := by
  have h := squarefreeAt_strictMono.add_le_nat i 0
  simp only [Nat.add_zero] at h
  have h0 := squarefreeAt_pos 0
  omega

@[simp] theorem squarefreeProduct_zero : squarefreeProduct 0 = 1 := by
  simp [squarefreeProduct]

theorem squarefreeProduct_succ (k : ℕ) :
    squarefreeProduct (k+1) = squarefreeProduct k * squarefreeAt k := by
  simp [squarefreeProduct, Finset.prod_range_succ]

/-- `S(k)` is the smallest product of any `k` distinct squarefree naturals. -/
theorem squarefreeProduct_le_product (s : Finset ℕ) (k : ℕ)
    (hs : s.card = k) (hsq : ∀ a ∈ s, Squarefree a) :
    squarefreeProduct k ≤ ∏ a ∈ s, a := by
  classical
  let f := s.orderEmbOfFin hs
  have hb : ∀ i : ℕ, ∀ hi : i < k, squarefreeAt i ≤ f ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      apply (Nat.isLeast_nth_of_infinite infinite_squarefree i).2
      constructor
      · exact hsq _ (Finset.orderEmbOfFin_mem s hs ⟨i, hi⟩)
      · intro j hj
        have hjk : j < k := hj.trans hi
        exact (ih j hj hjk).trans_lt (f.strictMono (show (⟨j, hjk⟩ : Fin k) < ⟨i, hi⟩ from hj))
  calc
    squarefreeProduct k = ∏ i : Fin k, squarefreeAt i := by
      rw [squarefreeProduct, Finset.prod_range]
    _ ≤ ∏ i : Fin k, f i := by
      apply Finset.prod_le_prod'
      intro i _
      exact hb i i.isLt
    _ = ∏ a ∈ s, a := by
      let e := (s.orderIsoOfFin hs).toEquiv
      calc
        (∏ i : Fin k, f i) = ∏ a : s, (a : ℕ) := by
          exact Fintype.prod_equiv e _ _ (fun _ => rfl)
        _ = ∏ a ∈ s, a := Finset.prod_coe_sort s id

/-- `n!` is a simple lower bound for the first-squarefree product. -/
theorem factorial_le_squarefreeProduct (k : ℕ) : k.factorial ≤ squarefreeProduct k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, squarefreeProduct_succ]
    exact Nat.mul_le_mul (index_succ_le_squarefreeAt k) ih |>.trans_eq (Nat.mul_comm _ _)

/-- Multiples of four are not squarefree. -/
theorem not_squarefree_of_four_dvd {n : ℕ} (h : 4 ∣ n) : ¬Squarefree n := by
  intro hn
  exact (Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two) (by simpa using h)

/-- In `[1,n]`, at least `⌊n/4⌋` numbers are not squarefree. -/
theorem count_squarefree_add_four_div_le (n : ℕ) :
    Nat.count Squarefree (n+1) + n / 4 ≤ n := by
  let A := (Finset.range (n+1)).filter Squarefree
  let B := (Finset.Ioc 0 n).filter (fun x => 4 ∣ x)
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have hsq := (Finset.mem_filter.mp hxA).2
    have hdiv := (Finset.mem_filter.mp hxB).2
    exact not_squarefree_of_four_dvd hdiv hsq
  have hsub : A ∪ B ⊆ Finset.Ioc 0 n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxrange, hsq⟩ := Finset.mem_filter.mp hx
      have hpos : 0 < x := Nat.pos_of_ne_zero hsq.ne_zero
      exact Finset.mem_Ioc.mpr ⟨hpos, by simpa using (Finset.mem_range.mp hxrange)⟩
    · exact (Finset.mem_filter.mp hx).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  have hA : A.card = Nat.count Squarefree (n+1) := (Nat.count_eq_card_filter_range Squarefree (n+1)).symm
  have hB : B.card = n / 4 := Nat.Ioc_filter_dvd_card_eq_div n 4
  simpa [hA, hB] using hc

/-- The `(i+1)`st squarefree number is at least `5(i+1)/4` from index 12 on. -/
theorem five_mul_index_le_four_mul_squarefreeAt (i : ℕ) (hi : 12 ≤ i+1) :
    5*(i+1) ≤ 4*squarefreeAt i := by
  have hc := count_squarefree_add_four_div_le (squarefreeAt i)
  have heq : Nat.count Squarefree (squarefreeAt i + 1) = i+1 :=
    Nat.count_nth_succ_of_infinite infinite_squarefree i
  rw [heq] at hc
  omega

/-- Uniform elementary lower bound, in exact integer form:
`S(k)/k! ≥ (5/4)^(k-11)`. -/
theorem factorial_mul_five_pow_le_squarefreeProduct_mul_four_pow (k : ℕ) :
    k.factorial * 5^(k-11) ≤ squarefreeProduct k * 4^(k-11) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < 11
    · have : k+1-11 = 0 := by omega
      simpa [this] using factorial_le_squarefreeProduct (k+1)
    · have hk' : k+1-11 = (k-11)+1 := by omega
      have hfactor := five_mul_index_le_four_mul_squarefreeAt k (by omega)
      calc
        (k+1).factorial * 5^(k+1-11) =
            (k.factorial * 5^(k-11)) * (5*(k+1)) := by
              rw [hk', Nat.factorial_succ, pow_succ]; ring
        _ ≤ (squarefreeProduct k * 4^(k-11)) * (4*squarefreeAt k) :=
          Nat.mul_le_mul ih hfactor
        _ = squarefreeProduct (k+1) * 4^(k+1-11) := by
          rw [hk', squarefreeProduct_succ, pow_succ]; ring

/-- Filtering a finite range gives the corresponding initial segment of
`Nat.nth`.  This connects a computable sieve with the abstract enumeration. -/
theorem filter_range_eq_nth (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (List.range n).filter (fun x => decide (p x)) =
      (List.range (Nat.count p n)).map (Nat.nth p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : p n
    · simp [List.range_succ, Nat.count_succ, ih, h, Nat.nth_count h]
    · simp [List.range_succ, Nat.count_succ, ih, h]

/-- A computable finite sieve for a prefix of the squarefree sequence. -/
def boundedSquarefreeProduct (bound k : ℕ) : ℕ :=
  (((List.range bound).filter (fun x => decide (Squarefree x))).take k).prod

/-- The finite sieve is exactly `S(k)` once the bound contains `k` entries. -/
theorem boundedSquarefreeProduct_eq (bound k : ℕ)
    (h : k ≤ Nat.count Squarefree bound) :
    boundedSquarefreeProduct bound k = squarefreeProduct k := by
  unfold boundedSquarefreeProduct
  rw [filter_range_eq_nth, ← List.map_take, List.take_range, Nat.min_eq_left h]
  rw [squarefreeProduct, ← List.toFinset_range, List.prod_toFinset squarefreeAt List.nodup_range]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
/-- The finite sieve has enough entries for the range used below. -/
theorem count_squarefree_below_180 : Nat.count Squarefree 180 = 109 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
/-- Finite integer comparison, using the computable sieve. -/
private theorem finite_sieve_comparison :
    ∀ k ∈ Finset.range 110, 5 ≤ k → k ≠ 8 →
      Erdos672HeightPartial.squarefreeCoreBudget k < boundedSquarefreeProduct 180 k := by
  decide +kernel

/-- For `5 ≤ k < 110`, except `k = 8`, the product of the first `k`
squarefree integers strictly exceeds the valuation budget `M(k)`. -/
theorem squarefreeProduct_gt_budget_of_lt_110 {k : ℕ}
    (hk5 : 5 ≤ k) (hk110 : k < 110) (hk8 : k ≠ 8) :
    Erdos672HeightPartial.squarefreeCoreBudget k < squarefreeProduct k := by
  have hcount : k ≤ Nat.count Squarefree 180 := by
    rw [count_squarefree_below_180]
    omega
  rw [← boundedSquarefreeProduct_eq 180 k hcount]
  exact finite_sieve_comparison k (Finset.mem_range.mpr hk110) hk5 hk8

/-- The same comparison applies to *any* set of `k` distinct squarefree
numbers, in the finite range. -/
theorem all_squarefree_products_gt_budget_of_lt_110 {k : ℕ}
    (hk5 : 5 ≤ k) (hk110 : k < 110) (hk8 : k ≠ 8)
    (s : Finset ℕ) (hs : s.card = k) (hsq : ∀ a ∈ s, Squarefree a) :
    Erdos672HeightPartial.squarefreeCoreBudget k < ∏ a ∈ s, a :=
  (squarefreeProduct_gt_budget_of_lt_110 hk5 hk110 hk8).trans_le
    (squarefreeProduct_le_product s k hs hsq)

/-- A truncated product of higher prime-power contributions in Legendre's
formula. Only the primes 2, 3 and 5 are used. -/
def factorialExcess (k : ℕ) : ℕ :=
  2^(k/4+k/8+k/16) * 3^(k/9+k/27) * 5^(k/25)

theorem factorialExcess_pos (k : ℕ) : 0 < factorialExcess k := by
  unfold factorialExcess
  positivity

/-- Each floor quotient is superadditive, hence so is this multiplicative
prime-power correction. -/
theorem factorialExcess_mul_le (a b : ℕ) :
    factorialExcess a * factorialExcess b ≤ factorialExcess (a+b) := by
  have h4 := Nat.div_add_div_le_add_div (x := a) (y := b) (z := 4)
  have h8 := Nat.div_add_div_le_add_div (x := a) (y := b) (z := 8)
  have h16 := Nat.div_add_div_le_add_div (x := a) (y := b) (z := 16)
  have h9 := Nat.div_add_div_le_add_div (x := a) (y := b) (z := 9)
  have h27 := Nat.div_add_div_le_add_div (x := a) (y := b) (z := 27)
  have h25 := Nat.div_add_div_le_add_div (x := a) (y := b) (z := 25)
  have h2 : (a/4+a/8+a/16)+(b/4+b/8+b/16) ≤
      (a+b)/4+(a+b)/8+(a+b)/16 := by
    calc
      (a/4+a/8+a/16)+(b/4+b/8+b/16) =
          (a/4+b/4)+(a/8+b/8)+(a/16+b/16) := by ac_rfl
      _ ≤ (a+b)/4+(a+b)/8+(a+b)/16 := Nat.add_le_add (Nat.add_le_add h4 h8) h16
  have h3 : (a/9+a/27)+(b/9+b/27) ≤ (a+b)/9+(a+b)/27 := by
    calc
      (a/9+a/27)+(b/9+b/27) = (a/9+b/9)+(a/27+b/27) := by ac_rfl
      _ ≤ (a+b)/9+(a+b)/27 := Nat.add_le_add h9 h27
  unfold factorialExcess
  calc
    (2^(a/4+a/8+a/16) * 3^(a/9+a/27) * 5^(a/25)) *
        (2^(b/4+b/8+b/16) * 3^(b/9+b/27) * 5^(b/25)) =
      2^((a/4+a/8+a/16)+(b/4+b/8+b/16)) *
      3^((a/9+a/27)+(b/9+b/27)) * 5^(a/25+b/25) := by
        simp only [pow_add]; ring
    _ ≤ 2^((a+b)/4+(a+b)/8+(a+b)/16) *
        3^((a+b)/9+(a+b)/27) * 5^((a+b)/25) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h2)
        (Nat.pow_le_pow_right (by decide) h3)) (Nat.pow_le_pow_right (by decide) h25)

set_option maxRecDepth 4096 in
/-- The step of size 32 increases the lower-bound ratio. -/
private theorem factorialExcess_step_32 :
    2^32 * 4^32 < factorialExcess 32 * 5^32 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Initial interval for the elementary 32-step comparison. -/
private theorem factorialExcess_base :
    ∀ k ∈ Finset.Ico 110 142,
      2^k * 4^(k-11) < factorialExcess k * 5^(k-11) := by
  decide

/-- For every `k ≥ 110`, the truncated factorial correction already beats
what is needed for the `5/4` squarefree lower bound. The proof uses exact
integer arithmetic and a supermultiplicative step of length 32. -/
theorem factorialExcess_dominates (k : ℕ) (hk : 110 ≤ k) :
    2^k * 4^(k-11) < factorialExcess k * 5^(k-11) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 142
    · exact factorialExcess_base k (Finset.mem_Ico.mpr ⟨hk, hsmall⟩)
    · let j := k-32
      have hj : 110 ≤ j := by dsimp [j]; omega
      have hjk : j+32 = k := by dsimp [j]; omega
      have hjlt : j < k := by dsimp [j]; omega
      have hprev := ih j hjlt hj
      have hsuper := factorialExcess_mul_le j 32
      have hexp : j+32-11 = (j-11)+32 := by omega
      calc
        2^k * 4^(k-11) = (2^j * 4^(j-11)) * (2^32 * 4^32) := by
          rw [← hjk, hexp, pow_add, pow_add]; ring
        _ < (factorialExcess j * 5^(j-11)) * (factorialExcess 32 * 5^32) :=
          Nat.mul_lt_mul_of_lt_of_le hprev (le_of_lt factorialExcess_step_32)
            (Nat.mul_pos (factorialExcess_pos 32) (by positivity))
        _ ≤ factorialExcess (j+32) * 5^((j+32)-11) := by
          calc
            (factorialExcess j * 5^(j-11)) * (factorialExcess 32 * 5^32) =
                (factorialExcess j * factorialExcess 32) * (5^(j-11) * 5^32) := by ring
            _ ≤ factorialExcess (j+32) * (5^(j-11) * 5^32) :=
              Nat.mul_le_mul_right _ hsuper
            _ = factorialExcess (j+32) * 5^((j+32)-11) := by rw [hexp, pow_add]
        _ = factorialExcess k * 5^(k-11) := by rw [hjk]

/-- Once the factorial upper estimate for the prime budget is supplied, the
uniform comparison follows without real logarithms or asymptotic analysis. -/
theorem squarefreeProduct_gt_budget_of_factorial_estimate {k : ℕ} (hk : 110 ≤ k)
    (hupper : Erdos672HeightPartial.squarefreeCoreBudget k * factorialExcess k ≤
      k.factorial * 2^k) :
    Erdos672HeightPartial.squarefreeCoreBudget k < squarefreeProduct k := by
  by_contra h
  have hSM : squarefreeProduct k ≤ Erdos672HeightPartial.squarefreeCoreBudget k := by omega
  have hlower := factorial_mul_five_pow_le_squarefreeProduct_mul_four_pow k
  have hgeom := factorialExcess_dominates k hk
  have hlt := Nat.mul_lt_mul_of_pos_left hgeom (Nat.factorial_pos k)
  have hle : k.factorial * (factorialExcess k * 5^(k-11)) ≤
      k.factorial * (2^k * 4^(k-11)) := by
    calc
      k.factorial * (factorialExcess k * 5^(k-11)) =
          factorialExcess k * (k.factorial * 5^(k-11)) := by ring
      _ ≤ factorialExcess k * (squarefreeProduct k * 4^(k-11)) :=
        Nat.mul_le_mul_left _ hlower
      _ ≤ factorialExcess k * (Erdos672HeightPartial.squarefreeCoreBudget k * 4^(k-11)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSM)
      _ = (Erdos672HeightPartial.squarefreeCoreBudget k * factorialExcess k) * 4^(k-11) := by ring
      _ ≤ (k.factorial * 2^k) * 4^(k-11) := Nat.mul_le_mul_right _ hupper
      _ = k.factorial * (2^k * 4^(k-11)) := by ring
  exact (Nat.not_le_of_gt hlt) hle

/-- Product of each prime below `k` to its first Legendre exponent. -/
def primeFirstFactorial (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range k).filter Nat.Prime, p^(k/p)

theorem primeFirstFactorial_pos (k : ℕ) : 0 < primeFirstFactorial k := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos ((Finset.mem_filter.mp hp).2.pos) _

/-- Exact valuation of a product of powers of distinct primes. -/
theorem factorization_product_prime_powers (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ q ∈ s, q.Prime) (p : ℕ) :
    (∏ q ∈ s, q^(e q)).factorization p = if p ∈ s then e p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  calc
    (∑ q ∈ s, e q * q.factorization p) = ∑ q ∈ s, if q = p then e q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hs q hq).factorization]
      by_cases h : q = p
      · simp [h]
      · simp [h, Ne.symm h]
    _ = if p ∈ s then e p else 0 := by simp

theorem primeFirstFactorial_factorization (k p : ℕ) :
    (primeFirstFactorial k).factorization p =
      if p < k ∧ p.Prime then k/p else 0 := by
  unfold primeFirstFactorial
  rw [factorization_product_prime_powers _ _ (fun q hq => (Finset.mem_filter.mp hq).2)]
  simp only [Finset.mem_filter, Finset.mem_range]

theorem budget_factorization (k p : ℕ) :
    (Erdos672HeightPartial.squarefreeCoreBudget k).factorization p =
      if p < k ∧ p.Prime then 2*((k ⌈/⌉ p)/2) else 0 := by
  unfold Erdos672HeightPartial.squarefreeCoreBudget
  rw [factorization_product_prime_powers _ _ (fun q hq => (Finset.mem_filter.mp hq).2)]
  simp only [Finset.mem_filter, Finset.mem_range]

/-- A finite initial part of Legendre's formula is always a lower bound. -/
theorem partial_legendre (k p r : ℕ) (hp : p.Prime) (hr : r ≤ k) :
    (∑ i ∈ Finset.Icc 1 r, k / p^i) ≤ k.factorial.factorization p := by
  have hlog : Nat.log p k < k+1 := Nat.lt_succ_of_le (Nat.log_le_self p k)
  rw [Nat.factorization_factorial hp hlog]
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_Icc] at hi
  simp only [Finset.mem_Ico]
  omega

theorem factorialExcess_factorization (k p : ℕ) :
    (factorialExcess k).factorization p =
      if p = 2 then k/4+k/8+k/16
      else if p = 3 then k/9+k/27
      else if p = 5 then k/25 else 0 := by
  unfold factorialExcess
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Nat.prime_five.factorization,
    Finsupp.single_apply]
  by_cases h2 : p = 2 <;> by_cases h3 : p = 3 <;> by_cases h5 : p = 5 <;>
    simp_all [eq_comm]

/-- The Legendre estimate for the range in which all three primes `2,3,5`
occur in the first-prime product. -/
private theorem primeFirstFactorial_mul_excess_dvd_factorial_of_six
    {k : ℕ} (hk : 6 ≤ k) :
    primeFirstFactorial k * factorialExcess k ∣ k.factorial := by
  have hleft : primeFirstFactorial k * factorialExcess k ≠ 0 :=
    (Nat.mul_pos (primeFirstFactorial_pos k) (factorialExcess_pos k)).ne'
  apply (Nat.factorization_prime_le_iff_dvd hleft (Nat.factorial_ne_zero k)).mp
  intro p hp
  rw [Nat.factorization_mul (primeFirstFactorial_pos k).ne' (factorialExcess_pos k).ne',
    Finsupp.add_apply, primeFirstFactorial_factorization, factorialExcess_factorization]
  by_cases h2 : p = 2
  · subst p
    have hleg := partial_legendre k 2 4 Nat.prime_two (by omega)
    simp only [show 2 < k ∧ Nat.Prime 2 from ⟨by omega, Nat.prime_two⟩,
      ↓reduceIte]
    norm_num [Finset.sum_Icc_succ_top] at hleg ⊢
    omega
  · by_cases h3 : p = 3
    · subst p
      have hleg := partial_legendre k 3 3 Nat.prime_three (by omega)
      simp only [show 3 < k ∧ Nat.Prime 3 from ⟨by omega, Nat.prime_three⟩,
        ↓reduceIte, show (3 : ℕ) ≠ 2 by decide]
      norm_num [Finset.sum_Icc_succ_top] at hleg ⊢
      omega
    · by_cases h5 : p = 5
      · subst p
        have hleg := partial_legendre k 5 2 Nat.prime_five (by omega)
        simp only [show 5 < k ∧ Nat.Prime 5 from ⟨by omega, Nat.prime_five⟩,
          ↓reduceIte, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide]
        norm_num [Finset.sum_Icc_succ_top] at hleg ⊢
        omega
      · simp only [h2, h3, h5, ↓reduceIte, add_zero]
        by_cases hpk : p < k
        · simp only [hpk, hp, and_self, ↓reduceIte]
          have hleg := partial_legendre k p 1 hp (by omega)
          simpa using hleg
        · simp [hpk]

/-- For every `k`, the truncated higher-prime-power excess together with
the first Legendre exponents is a divisor of `k!`. -/
theorem primeFirstFactorial_mul_excess_dvd_factorial (k : ℕ) :
    primeFirstFactorial k * factorialExcess k ∣ k.factorial := by
  by_cases hk : 6 ≤ k
  · exact primeFirstFactorial_mul_excess_dvd_factorial_of_six hk
  · have hsmall : k < 6 := by omega
    interval_cases k <;> decide +kernel

/-- If even rounding of `ceil(k/p)` exceeds `floor(k/p)`, then the latter
is odd, and `p` does not divide `k`. -/
theorem exceptional_rounding {k p : ℕ} (hp : 0 < p)
    (hex : k/p < 2*((k ⌈/⌉ p)/2)) :
    k/p % 2 = 1 ∧ 0 < k%p := by
  have hmod := Nat.mod_lt k hp
  have hdiv := Nat.div_add_mod k p
  have hceil : k ⌈/⌉ p ≤ k/p+1 := by
    apply (ceilDiv_le_iff_le_mul hp).2
    nlinarith
  have hevenle : 2*((k ⌈/⌉ p)/2) ≤ k ⌈/⌉ p := by omega
  have hr : 0 < k%p := by
    by_contra hn
    have hz : k%p = 0 := by omega
    have hc : k ⌈/⌉ p ≤ k/p := by
      apply (ceilDiv_le_iff_le_mul hp).2
      nlinarith
    omega
  constructor
  · omega
  · exact hr

/-- An odd first quotient together with a nonzero remainder forces a carry
when the two halves of `2*floor(k/2)` are added in base `p`. -/
theorem half_carry_of_odd_quotient {k p : ℕ} (hp : 0 < p)
    (hodd : (k/p)%2 = 1) (hrem : 0 < k%p) :
    p ≤ (k/2)%p + (k/2)%p := by
  have hL : 2*(k/2) ≤ k := by omega
  have hL' : k ≤ 2*(k/2)+1 := by omega
  have hdiv := Nat.div_add_mod k p
  have hqle : (2*(k/2))/p ≤ k/p := Nat.div_le_div_right hL
  have hqge : k/p ≤ (2*(k/2))/p := by
    apply (Nat.le_div_iff_mul_le hp).2
    nlinarith
  have hq : (2*(k/2))/p = k/p := Nat.le_antisymm hqle hqge
  by_contra hc
  have hadd := Nat.add_div (a := k/2) (b := k/2) (c := p) hp
  simp only [if_neg hc, add_zero] at hadd
  have he : (2*(k/2))/p = 2*((k/2)/p) := by
    simpa [two_mul] using hadd
  omega

/-- A carry in the first base-`p` digit puts `p` in the central binomial
coefficient. This is the `j = 1` part of Kummer's formula. -/
theorem prime_dvd_centralBinom_of_half_carry {k p : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hcarry : p ≤ (k/2)%p+(k/2)%p) :
    p ∣ Nat.centralBinom (k/2) := by
  have hlog : Nat.log p (k/2+k/2) < k+1 := by
    have hl := Nat.log_le_self p (k/2+k/2)
    have hsum : k/2+k/2 ≤ k := by omega
    omega
  have hkum := Nat.factorization_choose' (p := p) (n := k/2) (k := k/2)
    (b := k+1) hp hlog
  have hmem : 1 ∈ (Finset.Ico 1 (k+1)).filter
      (fun i => p^i ≤ (k/2) % p^i + (k/2) % p^i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.le_refl, true_and, pow_one]
    exact ⟨by omega, hcarry⟩
  have hcard : 1 ≤ ((Finset.Ico 1 (k+1)).filter
      (fun i => p^i ≤ (k/2) % p^i + (k/2) % p^i)).card :=
    Finset.card_pos.mpr ⟨1, hmem⟩
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos _).ne').2
  have hchoose : (k/2+k/2).choose (k/2) = Nat.centralBinom (k/2) := by
    simp [Nat.centralBinom, two_mul]
  rw [← hchoose, hkum]
  exact hcard

/-- The budget exponent is bounded by the first Legendre exponent plus the
central-binomial valuation, for every prime below `k`. -/
theorem budget_exponent_le_first_add_central {k p : ℕ} (hp : p.Prime) (hpk : p < k) :
    2*((k ⌈/⌉ p)/2) ≤ k/p + (Nat.centralBinom (k/2)).factorization p := by
  by_cases h : 2*((k ⌈/⌉ p)/2) ≤ k/p
  · omega
  · have hex : k/p < 2*((k ⌈/⌉ p)/2) := by omega
    obtain ⟨hodd, hrem⟩ := exceptional_rounding hp.pos hex
    have hcarry := half_carry_of_odd_quotient hp.pos hodd hrem
    have hpC := prime_dvd_centralBinom_of_half_carry hp (by have := hp.two_le; omega) hcarry
    have hfac := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos _).ne').1 hpC
    have hmod := Nat.mod_lt k hp.pos
    have hdiv := Nat.div_add_mod k p
    have hceil : k ⌈/⌉ p ≤ k/p+1 := by
      apply (ceilDiv_le_iff_le_mul hp.pos).2
      nlinarith
    have hevenle : 2*((k ⌈/⌉ p)/2) ≤ k ⌈/⌉ p := by omega
    omega

/-- The prime-budget divides the first factorial contribution times the
central binomial coefficient. -/
theorem budget_dvd_first_mul_central (k : ℕ) :
    Erdos672HeightPartial.squarefreeCoreBudget k ∣
      primeFirstFactorial k * Nat.centralBinom (k/2) := by
  apply (Nat.factorization_prime_le_iff_dvd
    (Erdos672HeightPartial.squarefreeCoreBudget_pos k).ne'
    (Nat.mul_pos (primeFirstFactorial_pos k) (Nat.centralBinom_pos _)).ne').mp
  intro p hp
  rw [budget_factorization, Nat.factorization_mul (primeFirstFactorial_pos k).ne'
    (Nat.centralBinom_pos _).ne', Finsupp.add_apply, primeFirstFactorial_factorization]
  by_cases hpk : p < k
  · simpa [hpk, hp] using budget_exponent_le_first_add_central hp hpk
  · simp [hpk]

/-- The factorial estimate holds in the stronger form of a divisibility,
for every length, even the small exceptional lengths. -/
theorem budget_mul_excess_dvd_factorial_mul_central (k : ℕ) :
    Erdos672HeightPartial.squarefreeCoreBudget k * factorialExcess k ∣
      k.factorial * Nat.centralBinom (k/2) := by
  have hfirst := budget_dvd_first_mul_central k
  have hleg := primeFirstFactorial_mul_excess_dvd_factorial k
  calc
    Erdos672HeightPartial.squarefreeCoreBudget k * factorialExcess k ∣
        (primeFirstFactorial k * Nat.centralBinom (k/2)) * factorialExcess k :=
      Nat.mul_dvd_mul_right hfirst _
    _ ∣ k.factorial * Nat.centralBinom (k/2) := by
      have h := Nat.mul_dvd_mul_right hleg (Nat.centralBinom (k/2))
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- A global exact-integer factorial upper bound for `M(k)`. -/
theorem budget_mul_excess_le_factorial_two_pow (k : ℕ) :
    Erdos672HeightPartial.squarefreeCoreBudget k * factorialExcess k ≤
      k.factorial * 2^k := by
  have hbin : Nat.centralBinom (k/2) ≤ 2^k := by
    calc
      Nat.centralBinom (k/2) ≤ 2^(2*(k/2)) := Nat.choose_le_two_pow _ _
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    Erdos672HeightPartial.squarefreeCoreBudget k * factorialExcess k ≤
        k.factorial * Nat.centralBinom (k/2) :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (Nat.centralBinom_pos _))
        (budget_mul_excess_dvd_factorial_mul_central k)
    _ ≤ k.factorial * 2^k := Nat.mul_le_mul_left _ hbin

/-- The desired comparison in the infinite range. -/
theorem squarefreeProduct_gt_budget_of_ge_110 {k : ℕ} (hk : 110 ≤ k) :
    Erdos672HeightPartial.squarefreeCoreBudget k < squarefreeProduct k :=
  squarefreeProduct_gt_budget_of_factorial_estimate hk (budget_mul_excess_le_factorial_two_pow k)

/-- **Global numerical comparison.** For every `k ≥ 5` other than `8`,
the product of the first `k` positive squarefree integers exceeds `M(k)`. -/
theorem squarefreeProduct_gt_budget {k : ℕ} (hk : 5 ≤ k) (h8 : k ≠ 8) :
    Erdos672HeightPartial.squarefreeCoreBudget k < squarefreeProduct k := by
  by_cases hsmall : k < 110
  · exact squarefreeProduct_gt_budget_of_lt_110 hk hsmall h8
  · exact squarefreeProduct_gt_budget_of_ge_110 (by omega)

/-- Actual numerical exceptions: the comparison fails at 4 and 8. -/
theorem budget_exceptions :
    squarefreeProduct 4 = 30 ∧ Erdos672HeightPartial.squarefreeCoreBudget 4 = 36 ∧
    squarefreeProduct 8 = 138600 ∧ Erdos672HeightPartial.squarefreeCoreBudget 8 = 176400 := by
  have h4 : 4 ≤ Nat.count Squarefree 180 := by rw [count_squarefree_below_180]; decide
  have h8 : 8 ≤ Nat.count Squarefree 180 := by rw [count_squarefree_below_180]; decide
  rw [← boundedSquarefreeProduct_eq 180 4 h4, ← boundedSquarefreeProduct_eq 180 8 h8]
  decide +kernel

/-- At lengths at least four, `4` and `8` are exactly the exceptions. -/
theorem budget_lt_squarefreeProduct_iff {k : ℕ} (hk : 4 ≤ k) :
    Erdos672HeightPartial.squarefreeCoreBudget k < squarefreeProduct k ↔
      k ≠ 4 ∧ k ≠ 8 := by
  constructor
  · intro h
    rcases budget_exceptions with ⟨hs4, hm4, hs8, hm8⟩
    constructor
    · intro h4
      subst k
      rw [hm4, hs4] at h
      omega
    · intro h8
      subst k
      rw [hm8, hs8] at h
      omega
  · rintro ⟨h4, h8⟩
    exact squarefreeProduct_gt_budget (by omega) h8

/-- The global bound for every set of `k` distinct squarefree natural numbers. -/
theorem all_squarefree_products_gt_budget {k : ℕ} (hk : 5 ≤ k) (h8 : k ≠ 8)
    (s : Finset ℕ) (hs : s.card = k) (hsq : ∀ a ∈ s, Squarefree a) :
    Erdos672HeightPartial.squarefreeCoreBudget k < ∏ a ∈ s, a :=
  (squarefreeProduct_gt_budget hk h8).trans_le (squarefreeProduct_le_product s k hs hsq)

/-- In a primitive AP with a square product and `k ≥ 5`, two squarefree
cores agree. Length eight is supplied by the independent 2-adic argument in
`Erdos672HeightPartial`, because the numerical comparison fails there. -/
theorem repeated_core_of_square_product {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    ∃ i j, i < j ∧ j < k ∧
      Erdos672HeightPartial.squarefreeCore (n+i*d) =
        Erdos672HeightPartial.squarefreeCore (n+j*d) := by
  by_cases h8 : k = 8
  · subst k
    exact Erdos672HeightPartial.repeated_core_of_square_product_length_eight hn hcop hprod
  · apply Erdos672HeightPartial.repeated_core_of_squarefree_product_comparison hn hcop hprod
    exact all_squarefree_products_gt_budget hk h8

/-- **Global necessary height inequality:** a primitive positive AP of
length at least five with square product satisfies `4*n < (k-1)^2*d^2`. -/
theorem height_of_square_product {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    4*n < (k-1)^2*d^2 := by
  obtain ⟨i, j, hij, hjk, heq⟩ := repeated_core_of_square_product hn hcop hk hprod
  exact Erdos672HeightPartial.height_of_equal_squarefreeCore hn hd hij hjk heq

/-- Every even power is a square, so the height bound holds for it as well. -/
theorem height_of_even_power {n d k l q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hl : 2 ∣ l) (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^l) :
    4*n < (k-1)^2*d^2 := by
  obtain ⟨r, rfl⟩ := hl
  apply height_of_square_product (q := q^r) hn hd hcop hk
  simpa only [← pow_mul, Nat.mul_comm] using hprod

/-- Above the height bound, a primitive AP product cannot be a square, at
any length at least five. -/
theorem no_square_product_above_height {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hheight : (k-1)^2*d^2 ≤ 4*n) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^2 := by
  intro hprod
  have h := height_of_square_product hn hd hcop hk hprod
  omega

/-- The same global exclusion applies to every even exponent. -/
theorem no_even_power_above_height {n d k l q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk : 5 ≤ k)
    (hl : 2 ∣ l) (hheight : (k-1)^2*d^2 ≤ 4*n) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  intro hprod
  have h := height_of_even_power hn hd hcop hk hl hprod
  omega

end Erdos672KernelBounds
