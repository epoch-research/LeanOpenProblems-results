import Submission.Erdos672FactorialSecond
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# A two-prime middle-anchor obstruction for all long lengths

A prime bigger than both arms of a centered progression hits only the anchor;
a second prime bigger than half of each arm but no bigger than either arm
hits exactly the anchor and the two neighboring indices at distance that prime.
If their anchor valuations are `a` and `a-1`, with `a >= 3`, the product
valuations are `a` and `a+1`.  They are coprime, so no perfect power is
possible.  The proof uses no specification axiom and no theorem about three
or four powers in arithmetic progression.
-/
open scoped BigOperators
namespace Erdos672MiddleTwoPrime

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The valuation-distance rule only needs a bound on this one distance,
not on the whole length of the progression. -/
theorem off_center_of_short_distance {n d p i j e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hpnd : ¬p ∣ d)
    (hij : i ≠ j) (hbound : Nat.dist i j < 2*p)
    (he : padicValNat p (n+j*d) = e) (he2 : 2 ≤ e) :
    padicValNat p (n+i*d) = padicValNat p (Nat.dist i j) := by
  have hdistpos : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
  have hdistv : padicValNat p (Nat.dist i j) ≤ 1 := by
    rw [Erdos672AnchorCut.short_distance_valuation hp hdistpos hbound]
    split <;> omega
  apply Erdos672FactorialSecond.off_center_of_distance_lt hn hd hp hpnd hij
  rw [he]
  omega

/-- At a centered high-valuation anchor, a short prime occurs exactly at
three positions; the off-center two each have valuation one. -/
theorem valuation_sum_triple {n d k q j e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hq : q.Prime) (hqnd : ¬q ∣ d)
    (hj : j < k) (hqj : q ≤ j) (hjq : j+q < k)
    (hleft : j < 2*q) (hright : k ≤ j+2*q)
    (he : padicValNat q (n+j*d) = e) (he2 : 2 ≤ e) :
    (∑ i ∈ Finset.range k, padicValNat q (n+i*d)) = e+2 := by
  classical
  have hq0 : 0 < q := hq.pos
  have hjminus : j-q < k := by omega
  have hdist (i : ℕ) : Nat.dist i j = q ↔ i = j-q ∨ i = j+q := by
    unfold Nat.dist
    omega
  calc
    (∑ i ∈ Finset.range k, padicValNat q (n+i*d)) =
      ∑ i ∈ Finset.range k,
        ((if i=j then e else 0) + (if i=j-q then 1 else 0) +
          (if i=j+q then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      by_cases hij : i=j
      · subst i
        have hm : j ≠ j-q := by omega
        simp [hm, he, hq0.ne']
      · have hbound : Nat.dist i j < 2*q := by
          unfold Nat.dist
          omega
        rw [off_center_of_short_distance hn hd hq hqnd hij hbound he he2]
        rw [Erdos672AnchorCut.short_distance_valuation hq (Nat.dist_pos_of_ne hij) hbound]
        simp only [hdist i, if_neg hij, zero_add]
        by_cases hm : i=j-q <;> by_cases hp : i=j+q <;> simp_all
        omega
    _ = e+2 := by
      simp [Finset.sum_add_distrib, hj, hjminus, hjq]

/-- A single-hit prime and a triple-hit prime with adjacent anchor valuations
rule out every perfect-power exponent. -/
theorem two_prime_middle_cut {n d k p q j a : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (hcop : n.Coprime d)
    (hpk : k ≤ 2*p) (hj : j < k) (hjp : j < p) (hpend : k ≤ j+p)
    (hqj : q ≤ j) (hjq : j+q < k) (hleft : j < 2*q) (hright : k ≤ j+2*q)
    (ha : 3 ≤ a) (hep : padicValNat p (n+j*d) = a)
    (heq : padicValNat q (n+j*d) = a-1)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  have hpdiv : p ∣ n+j*d := dvd_of_one_le_padicValNat (by rw [hep]; omega)
  have hqdiv : q ∣ n+j*d := dvd_of_one_le_padicValNat (by rw [heq]; omega)
  have hpnd : ¬p ∣ d := Erdos672AnchorCut.prime_not_step_of_term hcop hp hpdiv
  have hqnd : ¬q ∣ d := Erdos672AnchorCut.prime_not_step_of_term hcop hq hqdiv
  intro hprod
  have hpdivl := Erdos672AnchorCut.power_forces_sum_dvd hn hp hprod
  have hqdivl := Erdos672AnchorCut.power_forces_sum_dvd hn hq hprod
  rw [Erdos672AnchorCut.valuation_sum_single hn hd hp hpk hpnd hj hjp hpend hep
      (by omega)] at hpdivl
  rw [valuation_sum_triple hn hd hq hqnd hj hqj hjq hleft hright heq
      (by omega)] at hqdivl
  have hplus : a-1+2 = a+1 := by omega
  rw [hplus] at hqdivl
  have h1 : l ∣ 1 := by
    have hh := Nat.dvd_sub hqdivl hpdivl
    simpa using hh
  have hle : l ≤ 1 := Nat.le_of_dvd (by decide) h1
  omega

/-- For every length at least six there are primes in the requisite intervals.
The smaller prime is chosen strictly below `floor(k/2)`; the case 3 is explicit. -/
theorem middle_primes_exist {k : ℕ} (hk : 6 ≤ k) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k ≤ 2*p ∧
      (k-1)/2 < p ∧ k ≤ (k-1)/2+p ∧
      q ≤ (k-1)/2 ∧ (k-1)/2+q < k ∧
      (k-1)/2 < 2*q ∧ k ≤ (k-1)/2+2*q := by
  let m := k/2
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hpbig : 4 ≤ 2*m := by omega
  obtain ⟨p, hp, hpLt, hpGt⟩ := Erdos672FactorialSecond.upper_prime_lt hpbig
  have hqexists : ∃ q : ℕ, q.Prime ∧ q < m ∧ m < 2*q := by
    by_cases hm4 : 4 ≤ m
    · exact Erdos672FactorialSecond.upper_prime_lt hm4
    · have hm3 : m=3 := by omega
      refine ⟨2, by norm_num, ?_, ?_⟩ <;> omega
  obtain ⟨q,hq,hqLt,hqGt⟩ := hqexists
  refine ⟨p,q,hp,hq,?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp [m] at * <;> omega

/-- Any such pair from Bertrand yields an explicit all-length obstruction.
This version separates the existence of the primes from the valuation hypotheses. -/
theorem all_length_middle_cut {k n d a : ℕ}
    (_hk : 6 ≤ k) (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (ha : 3 ≤ a)
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k ≤ 2*p ∧
      (k-1)/2 < p ∧ k ≤ (k-1)/2+p ∧
      q ≤ (k-1)/2 ∧ (k-1)/2+q < k ∧
      (k-1)/2 < 2*q ∧ k ≤ (k-1)/2+2*q ∧
      padicValNat p (n+((k-1)/2)*d) = a ∧
      padicValNat q (n+((k-1)/2)*d) = a-1)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  obtain ⟨p,q,hp,hq,hpk,hjp,hpend,hqj,hjq,hleft,hright,hep,heq⟩ := h
  have hj : (k-1)/2 < k := by omega
  exact two_prime_middle_cut hn hd hp hq hcop hpk hj hjp hpend hqj hjq hleft
    hright ha hep heq l hl z

/-- Exact valuation from divisibility by one prime power and not the next. -/
theorem valuation_of_dvd_not_next {p x e : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hlow : p^e ∣ x) (hhigh : ¬p^(e+1) ∣ x) : padicValNat p x = e := by
  let : Fact p.Prime := ⟨hp⟩
  have hlo : e ≤ padicValNat p x := (padicValNat_dvd_iff_le hx).mp hlow
  have hhi : ¬e+1 ≤ padicValNat p x := by
    intro h
    exact hhigh ((padicValNat_dvd_iff_le hx).mpr h)
  omega

/-- An explicit primitive *nonexample*; its product is not a perfect power.
The term at index 55 contains the squares of all primes below 110 other
than 29 and 59, whose squares instead divide the central term. -/
def largeN : ℕ :=
  655748278373894701296759171008751418412634749609966213619509408131927638077825580884094508775485

def largeD : ℕ := 113

def largeR : ℕ := 163492108017448823014772742181220227746930

theorem large_coprime : largeN.Coprime largeD := by
  norm_num [largeN, largeD, Nat.Coprime]

theorem large_59_anchor : padicValNat 59 (largeN+54*largeD) = 3 := by
  apply valuation_of_dvd_not_next (by norm_num) (by norm_num [largeN, largeD])
  · norm_num [largeN, largeD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [largeN, largeD, Nat.dvd_iff_mod_eq_zero]

theorem large_29_anchor : padicValNat 29 (largeN+54*largeD) = 2 := by
  apply valuation_of_dvd_not_next (by norm_num) (by norm_num [largeN, largeD])
  · norm_num [largeN, largeD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [largeN, largeD, Nat.dvd_iff_mod_eq_zero]

theorem large_59_product :
    padicValNat 59 (∏ i ∈ Finset.range 110, (largeN+i*largeD)) = 3 := by
  rw [Erdos672AnchorCut.ap_product_valuation (by norm_num [largeN]) (by norm_num : Nat.Prime 59)]
  have hnd : ¬59 ∣ largeD := by norm_num [largeD, Nat.dvd_iff_mod_eq_zero]
  exact Erdos672AnchorCut.valuation_sum_single
    (by norm_num [largeN]) (by norm_num [largeD]) (by norm_num) (by norm_num)
    hnd (by norm_num) (by norm_num) (by norm_num) large_59_anchor (by norm_num)

theorem large_29_product :
    padicValNat 29 (∏ i ∈ Finset.range 110, (largeN+i*largeD)) = 4 := by
  rw [Erdos672AnchorCut.ap_product_valuation (by norm_num [largeN]) (by norm_num : Nat.Prime 29)]
  have hnd : ¬29 ∣ largeD := by norm_num [largeD, Nat.dvd_iff_mod_eq_zero]
  exact valuation_sum_triple (by norm_num [largeN]) (by norm_num [largeD])
    (by norm_num) hnd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) large_29_anchor (by norm_num)

theorem large_no_power (l z : ℕ) (hl : 1 < l) :
    (∏ i ∈ Finset.range 110, (largeN+i*largeD)) ≠ z^l := by
  exact two_prime_middle_cut (by norm_num [largeN]) (by norm_num [largeD])
    (by norm_num : Nat.Prime 59) (by norm_num : Nat.Prime 29) large_coprime
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    large_59_anchor large_29_anchor l hl z

/-- The square of the displayed radical divides the term following the
anchor; the verification uses only exact integer arithmetic. -/
theorem large_radical_square : largeR^2 ∣ largeN+55*largeD := by
  norm_num [largeN, largeD, largeR, Nat.dvd_iff_mod_eq_zero]

/-- Every prime below 110 other than the two distinguished primes divides
this radical. -/
theorem large_radical_prime (p : ℕ) (hp : p.Prime) (hpk : p < 110)
    (h29 : p ≠ 29) (h59 : p ≠ 59) : p ∣ largeR := by
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals try { norm_num at h29 }
  all_goals try { norm_num at h59 }
  all_goals norm_num [largeR, Nat.dvd_iff_mod_eq_zero]

/-- Every prime below the length has valuation at least two in the product;
there is no singleton-valuation small-prime certificate in this example. -/
theorem large_small_prime_square_support (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    p^2 ∣ ∏ i ∈ Finset.range 110, (largeN+i*largeD) := by
  have hhit : ∃ i < 110, p^2 ∣ largeN+i*largeD := by
    by_cases h29 : p=29
    · subst p
      refine ⟨54, by norm_num, ?_⟩
      norm_num [largeN, largeD, Nat.dvd_iff_mod_eq_zero]
    by_cases h59 : p=59
    · subst p
      refine ⟨54, by norm_num, ?_⟩
      norm_num [largeN, largeD, Nat.dvd_iff_mod_eq_zero]
    · refine ⟨55, by norm_num, ?_⟩
      exact (pow_dvd_pow_of_dvd (large_radical_prime p hp hpk h29 h59) 2).trans large_radical_square
  obtain ⟨i,hi,hdiv⟩ := hhit
  exact hdiv.trans (Finset.dvd_prod_of_mem (fun i => largeN+i*largeD) (Finset.mem_range.mpr hi))

#print axioms off_center_of_short_distance
#print axioms valuation_sum_triple
#print axioms two_prime_middle_cut
#print axioms middle_primes_exist
#print axioms all_length_middle_cut
#print axioms large_coprime
#print axioms large_59_product
#print axioms large_29_product
#print axioms large_no_power
#print axioms large_small_prime_square_support
end Erdos672MiddleTwoPrime
