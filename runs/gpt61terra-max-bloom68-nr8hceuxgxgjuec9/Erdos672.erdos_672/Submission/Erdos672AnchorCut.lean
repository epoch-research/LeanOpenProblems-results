import Submission.Erdos672PrimeRows
import Mathlib.Tactic

/-!
# Mixed-center upper-half prime obstruction

A prime above half the length can occur at at most two indices.  If it has
one term with valuation `e ≥ 2`, and there is a second such term, its total
valuation is `e+1`.  A second upper-half prime with exactly one divisible term
and the same valuation `e` gives total valuation `e`.  Their greatest common
divisor is 1, so the product cannot be any nontrivial perfect power.

The two primes may have different centers.  The argument is independent of
all statements in `Spec.lean` and uses no no-three-powers theorem.
-/

open scoped BigOperators

namespace Erdos672AnchorCut

set_option maxHeartbeats 2000000

/-- A positive multiple of `p` which is strictly smaller than `2p` is `p`. -/
theorem small_multiple_eq {p x : ℕ} (_hp : 0 < p) (hx : 0 < x)
    (hbound : x < 2*p) (hdiv : p ∣ x) : x = p := by
  obtain ⟨a, ha⟩ := hdiv
  have ha1 : 1 ≤ a := by
    by_contra hh
    have : a = 0 := by omega
    simp [this] at ha
    omega
  have ha2 : a < 2 := by
    by_contra hh
    have hh' : 2 ≤ a := by omega
    have hh'' := Nat.mul_le_mul_left p hh'
    rw [ha] at hbound
    nlinarith
  have : a = 1 := by omega
  simpa [this] using ha

/-- At distances below `2p`, the only nonzero p-adic valuation is at `p`. -/
theorem short_distance_valuation {p x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hbound : x < 2*p) :
    padicValNat p x = if x = p then 1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hxp : x = p
  · subst x
    simp
  · have hnd : ¬p ∣ x := by
      intro h
      exact hxp (small_multiple_eq hp.pos hx hbound h)
    simp [hxp, padicValNat.eq_zero_of_not_dvd hnd]

/-- For a high-valuation center and an upper-half prime, each other valuation
is the valuation of its distance to that center. -/
theorem short_off_center {n d k p j e i : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hpk : k ≤ 2*p)
    (hpnd : ¬p ∣ d) (hj : j < k) (hi : i < k) (hij : i ≠ j)
    (he : padicValNat p (n+j*d) = e) (he2 : 2 ≤ e) :
    padicValNat p (n+i*d) = padicValNat p (Nat.dist i j) := by
  let : Fact p.Prime := ⟨hp⟩
  have hdistpos : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
  have hdistlt : Nat.dist i j < 2*p := by
    unfold Nat.dist
    omega
  have hdistv : padicValNat p (Nat.dist i j) ≤ 1 := by
    rw [short_distance_valuation hp hdistpos hdistlt]
    split <;> omega
  let A : ℚ := ((n+i*d : ℕ) : ℚ)
  let B : ℚ := ((n+j*d : ℕ) : ℚ)
  have hA : A ≠ 0 := by
    dsimp [A]
    exact_mod_cast (show n+i*d ≠ 0 by omega)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast (show n+j*d ≠ 0 by omega)
  have hdiff : A-B ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp [A,B]
    intro h
    have hz : n+i*d = n+j*d := by exact_mod_cast h
    have hh : i = j := Nat.mul_right_cancel hd (Nat.add_left_cancel hz)
    exact hij hh
  have hvdiff : padicValRat p (A-B) = (padicValNat p (Nat.dist i j) : ℤ) := by
    exact Erdos672PrimeRows.ap_difference_valuation hp hpnd hij
  have hvlt : padicValRat p (A-B) < padicValRat p B := by
    rw [hvdiff]
    dsimp [B]
    rw [padicValRat.of_nat, he]
    exact_mod_cast (show padicValNat p (Nat.dist i j) < e by omega)
  have hv := padicValRat.add_eq_of_lt (p := p) (q := A-B) (r := B)
    (by simpa using hA) hdiff hB hvlt
  have heq : A-B+B=A := by ring
  rw [heq, hvdiff] at hv
  dsimp [A] at hv
  rw [padicValRat.of_nat] at hv
  exact_mod_cast hv

/-- Explicit row in the upper-half, for a center of valuation at least 2. -/
theorem short_prime_row {n d k p j e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hpk : k ≤ 2*p)
    (hpnd : ¬p ∣ d) (hj : j < k)
    (he : padicValNat p (n+j*d) = e) (he2 : 2 ≤ e)
    (i : ℕ) (hi : i < k) :
    padicValNat p (n+i*d) =
      if i = j then e else if Nat.dist i j = p then 1 else 0 := by
  by_cases hij : i=j
  · subst i
    simpa using he
  · rw [if_neg hij, short_off_center hn hd hp hpk hpnd hj hi hij he he2]
    have hpos : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
    have hlt : Nat.dist i j < 2*p := by
      unfold Nat.dist
      omega
    exact short_distance_valuation hp hpos hlt

/-- Total valuation when the anchor and the anchor-plus-p are both in range. -/
theorem valuation_sum_double {n d k p j e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hpk : k ≤ 2*p)
    (hpnd : ¬p ∣ d) (hjnext : j+p < k) (hjp : j < p)
    (he : padicValNat p (n+j*d) = e) (he2 : 2 ≤ e) :
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) = e+1 := by
  classical
  have hj : j < k := by omega
  have hp0 : 0 < p := hp.pos
  have hdist (i : ℕ) (hi : i < k) : Nat.dist i j = p ↔ i = j+p := by
    unfold Nat.dist
    omega
  calc
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
        ∑ i ∈ Finset.range k, ((if i=j then e else 0) +
          (if i=j+p then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [short_prime_row hn hd hp hpk hpnd hj he he2 i hi']
      simp only [hdist i hi']
      by_cases h : i=j <;> by_cases h' : i=j+p <;> simp_all
    _ = e+1 := by
      simp [Finset.sum_add_distrib, hj, hjnext]

/-- Total valuation when the high-valuation center is the only possible hit. -/
theorem valuation_sum_single {n d k p j e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hpk : k ≤ 2*p)
    (hpnd : ¬p ∣ d) (hj : j < k) (hjp : j < p) (hjend : k ≤ j+p)
    (he : padicValNat p (n+j*d) = e) (he2 : 2 ≤ e) :
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) = e := by
  classical
  have hdist (i : ℕ) (hi : i < k) : Nat.dist i j ≠ p := by
    unfold Nat.dist
    omega
  calc
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
        ∑ i ∈ Finset.range k, (if i=j then e else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [short_prime_row hn hd hp hpk hpnd hj he he2 i hi']
      simp [hdist i hi']
    _ = e := by simp [hj]

/-- The valuation sum of a perfect-power product is divisible by the exponent. -/
theorem power_forces_sum_dvd {n d k p l z : ℕ}
    (hn : 0 < n) (hp : p.Prime)
    (hprod : (∏ i ∈ Finset.range k, (n+i*d)) = z^l) :
    l ∣ (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) := by
  have h := Erdos672PrimeRows.sum_valuationRow_eq_zero_of_power hn hp hprod
  have h' : ((∑ i ∈ Finset.range k, padicValNat p (n+i*d) : ℕ) : ZMod l) = 0 := by
    simpa only [Erdos672PrimeRows.valuationRow, Nat.cast_sum] using h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h'

/-- More generally the two high valuations may differ.  It is enough that
`a+1` and `b` be coprime; the prime centers are independent. -/
theorem two_prime_coprime_exponents_no_power {n d k p q j h a b : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (hp : p.Prime) (hq : q.Prime) (hpk : k ≤ 2*p) (hqk : k ≤ 2*q)
    (hpnd : ¬p ∣ d) (hqnd : ¬q ∣ d)
    (hjnext : j+p < k) (hjp : j < p)
    (hh : h < k) (hhq : h < q) (hhend : k ≤ h+q)
    (hep : padicValNat p (n+j*d) = a)
    (heq : padicValNat q (n+h*d) = b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : (a+1).Coprime b)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  have hpdiv := power_forces_sum_dvd hn hp hprod
  have hqdiv := power_forces_sum_dvd hn hq hprod
  rw [valuation_sum_double hn hd hp hpk hpnd hjnext hjp hep ha] at hpdiv
  rw [valuation_sum_single hn hd hq hqk hqnd hh hhq hhend heq hb] at hqdiv
  have h1 : l ∣ 1 := by
    have hg := Nat.dvd_gcd hpdiv hqdiv
    simpa [hab.gcd_eq_one] using hg
  have hle : l ≤ 1 := Nat.le_of_dvd (by decide) h1
  omega


/-- Two different upper-half primes may have different centers.  If the first
has two hits and the second one, while their high valuations agree, no
nontrivial perfect power is possible. -/
theorem two_prime_cut_no_power {n d k p q j h e : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (hp : p.Prime) (hq : q.Prime) (hpk : k ≤ 2*p) (hqk : k ≤ 2*q)
    (hpnd : ¬p ∣ d) (hqnd : ¬q ∣ d)
    (hjnext : j+p < k) (hjp : j < p)
    (hh : h < k) (hhq : h < q) (hhend : k ≤ h+q)
    (hep : padicValNat p (n+j*d) = e)
    (heq : padicValNat q (n+h*d) = e) (he2 : 2 ≤ e)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  have hpdiv := power_forces_sum_dvd hn hp hprod
  have hqdiv := power_forces_sum_dvd hn hq hprod
  rw [valuation_sum_double hn hd hp hpk hpnd hjnext hjp hep he2] at hpdiv
  rw [valuation_sum_single hn hd hq hqk hqnd hh hhq hhend heq he2] at hqdiv
  have h1 : l ∣ 1 := by
    have h := Nat.dvd_sub hpdiv hqdiv
    simpa using h
  have hle : l ≤ 1 := Nat.le_of_dvd (by decide) h1
  omega

/-- In a primitive progression, a prime dividing one term cannot divide the
step. -/
theorem prime_not_step_of_term {n d i p : ℕ}
    (hcop : n.Coprime d) (hp : p.Prime) (hpi : p ∣ n+i*d) : ¬p ∣ d := by
  intro hpd
  have hpn : p ∣ n := by
    have h := Nat.dvd_sub hpi (dvd_mul_of_dvd_right hpd i)
    simpa using h
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpn hpd)

/-- An upper-half prime occurs exactly once in the factorization of `k!`. -/
theorem upper_factorial_valuation {k p : ℕ} (hp : p.Prime)
    (hle : p ≤ k) (hlt : k < 2*p) : padicValNat p k.factorial = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hk : k = p*1 + (k-p) := by omega
  calc
    padicValNat p k.factorial =
        padicValNat p (p*1+(k-p)).factorial := by rw [← hk]
    _ = padicValNat p (p*1).factorial :=
        padicValNat_factorial_mul_add 1 (by omega)
    _ = 1 := by rw [padicValNat_factorial_mul]; norm_num

/-- A factorial-power anchor cannot be a perfect-power product if two
upper-half primes lie on opposite sides of the longer-distance cutoff. -/
theorem factorial_anchor_two_prime_cut {n d k p q j e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : p.Prime) (hq : q.Prime)
    (hpk : p ≤ k) (hqk : q ≤ k) (hpk2 : k < 2*p) (hqk2 : k < 2*q)
    (hjnext : j+p < k) (hjp : j < p)
    (hj : j < k) (hjq : j < q) (hjend : k ≤ j+q)
    (hanchor : n+j*d = k.factorial^e) (he : 2 ≤ e)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  have hpv : padicValNat p (n+j*d) = e := by
    let : Fact p.Prime := ⟨hp⟩
    rw [hanchor, padicValNat.pow, upper_factorial_valuation hp hpk hpk2]
    simp
  have hqv : padicValNat q (n+j*d) = e := by
    let : Fact q.Prime := ⟨hq⟩
    rw [hanchor, padicValNat.pow, upper_factorial_valuation hq hqk hqk2]
    simp
  have hpdiv : p ∣ n+j*d := dvd_of_one_le_padicValNat (by rw [hpv]; omega)
  have hqdiv : q ∣ n+j*d := dvd_of_one_le_padicValNat (by rw [hqv]; omega)
  exact two_prime_cut_no_power hn hd hp hq (by omega) (by omega)
    (prime_not_step_of_term hcop hp hpdiv) (prime_not_step_of_term hcop hq hqdiv)
    hjnext hjp hj hjq hjend hpv hqv he l hl z

/-- An instance with different high-valuation centers, valid for every
positive primitive 110-term progression. -/
theorem length_110_mixed_cut {n d e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (h59 : padicValNat 59 (n+10*d) = e)
    (h109 : padicValNat 109 (n+11*d) = e) (he : 2 ≤ e)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range 110, (n+i*d)) ≠ z^l := by
  have hp59 : Nat.Prime 59 := by norm_num
  have hp109 : Nat.Prime 109 := by norm_num
  have h59div : 59 ∣ n+10*d := dvd_of_one_le_padicValNat (by rw [h59]; omega)
  have h109div : 109 ∣ n+11*d := dvd_of_one_le_padicValNat (by rw [h109]; omega)
  have h59nd : ¬59 ∣ d := prime_not_step_of_term hcop hp59 h59div
  have h109nd : ¬109 ∣ d := prime_not_step_of_term hcop hp109 h109div
  exact two_prime_cut_no_power hn hd hp59 hp109 (by norm_num) (by norm_num)
    h59nd h109nd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h59 h109 he l hl z

/-- Exact valuation two from ordinary divisibility data. -/
theorem valuation_two_of_square_not_cube {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (h2 : p^2 ∣ x) (h3 : ¬p^3 ∣ x) : padicValNat p x = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hlow : 2 ≤ padicValNat p x := (padicValNat_dvd_iff_le hx).mp h2
  have hhigh : ¬3 ≤ padicValNat p x := by
    intro h
    exact h3 ((padicValNat_dvd_iff_le hx).mpr h)
  omega

/-- A positive primitive 110-term example with three different valuation
centers.  It is deliberately a **nonexample**, not a power witness. -/
def mixedD : ℕ := 126459568506372769

def mixedN : ℕ :=
  106477053327693664066057217631355737387088626274458835314999484111798513031514603105168913404373100091042785786602969012677132285136375957488245771078400

theorem mixed_coprime : mixedN.Coprime mixedD := by
  norm_num [mixedN, mixedD, Nat.Coprime]

theorem mixed_59_val : padicValNat 59 (mixedN+10*mixedD) = 2 := by
  apply valuation_two_of_square_not_cube (by norm_num) (by norm_num [mixedN, mixedD])
  · norm_num [mixedN, mixedD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [mixedN, mixedD, Nat.dvd_iff_mod_eq_zero]

theorem mixed_109_val : padicValNat 109 (mixedN+11*mixedD) = 2 := by
  apply valuation_two_of_square_not_cube (by norm_num) (by norm_num [mixedN, mixedD])
  · norm_num [mixedN, mixedD, Nat.dvd_iff_mod_eq_zero]
  · norm_num [mixedN, mixedD, Nat.dvd_iff_mod_eq_zero]

/-- Every prime below the length occurs with exponent at least two in some
term.  Thus this example has no small prime of total valuation one. -/
theorem mixed_small_prime_square_support (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    ∃ i < 110, p^2 ∣ mixedN+i*mixedD := by
  by_cases h59 : p = 59
  · subst p
    exact ⟨10, by norm_num, by norm_num [mixedN, mixedD, Nat.dvd_iff_mod_eq_zero]⟩
  by_cases h109 : p = 109
  · subst p
    exact ⟨11, by norm_num, by norm_num [mixedN, mixedD, Nat.dvd_iff_mod_eq_zero]⟩
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals try { norm_num at h59 }
  all_goals try { norm_num at h109 }
  all_goals exact ⟨0, by norm_num, by norm_num [mixedN, mixedD, Nat.dvd_iff_mod_eq_zero]⟩

/-- Kernel-checked product divisibility for every prime below 110. -/
theorem mixed_product_small_prime_squared (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    p^2 ∣ ∏ i ∈ Finset.range 110, (mixedN+i*mixedD) := by
  obtain ⟨i, hi, hdiv⟩ := mixed_small_prime_square_support p hp hpk
  exact hdiv.trans (Finset.dvd_prod_of_mem (fun i => mixedN+i*mixedD)
    (Finset.mem_range.mpr hi))

/-- Valuation of a product of the positive AP terms, as a sum. -/
theorem ap_product_valuation {n d k p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    padicValNat p (∏ i ∈ Finset.range k, (n+i*d)) =
      ∑ i ∈ Finset.range k, padicValNat p (n+i*d) := by
  rw [← Nat.factorization_def _ hp,
    Nat.factorization_prod_apply (fun i hi => by omega : ∀ i ∈ Finset.range k,
      n+i*d ≠ 0)]
  simp only [Nat.factorization_def _ hp]

/-- Exact valuation rows for the two primes; they have different unique
maximal indices 10 and 11. -/
theorem mixed_row_59 (i : ℕ) (hi : i < 110) :
    padicValNat 59 (mixedN+i*mixedD) = if i=10 then 2 else if i=69 then 1 else 0 := by
  have hnd : ¬59 ∣ mixedD := by norm_num [mixedD, Nat.dvd_iff_mod_eq_zero]
  have h := short_prime_row (n:=mixedN) (d:=mixedD) (k:=110) (p:=59) (j:=10) (e:=2)
    (by norm_num [mixedN]) (by norm_num [mixedD]) (by norm_num) (by norm_num)
    hnd (by norm_num) mixed_59_val (by norm_num) i hi
  have hdist : Nat.dist i 10 = 59 ↔ i = 69 := by unfold Nat.dist; omega
  simpa [hdist] using h

theorem mixed_row_109 (i : ℕ) (hi : i < 110) :
    padicValNat 109 (mixedN+i*mixedD) = if i=11 then 2 else 0 := by
  have hnd : ¬109 ∣ mixedD := by norm_num [mixedD, Nat.dvd_iff_mod_eq_zero]
  have h := short_prime_row (n:=mixedN) (d:=mixedD) (k:=110) (p:=109) (j:=11) (e:=2)
    (by norm_num [mixedN]) (by norm_num [mixedD]) (by norm_num) (by norm_num)
    hnd (by norm_num) mixed_109_val (by norm_num) i hi
  have hdist : Nat.dist i 11 ≠ 109 := by unfold Nat.dist; omega
  simpa [hdist] using h

/-- Exact prime exponents of the entire 110-factor product. -/
theorem mixed_product_valuation_59 :
    padicValNat 59 (∏ i ∈ Finset.range 110, (mixedN+i*mixedD)) = 3 := by
  rw [ap_product_valuation (by norm_num [mixedN]) (by norm_num : Nat.Prime 59)]
  have hnd : ¬59 ∣ mixedD := by norm_num [mixedD, Nat.dvd_iff_mod_eq_zero]
  exact valuation_sum_double (by norm_num [mixedN]) (by norm_num [mixedD])
    (by norm_num) (by norm_num) hnd (by norm_num) (by norm_num) mixed_59_val (by norm_num)

theorem mixed_product_valuation_109 :
    padicValNat 109 (∏ i ∈ Finset.range 110, (mixedN+i*mixedD)) = 2 := by
  rw [ap_product_valuation (by norm_num [mixedN]) (by norm_num : Nat.Prime 109)]
  have hnd : ¬109 ∣ mixedD := by norm_num [mixedD, Nat.dvd_iff_mod_eq_zero]
  exact valuation_sum_single (by norm_num [mixedN]) (by norm_num [mixedD])
    (by norm_num) (by norm_num) hnd (by norm_num) (by norm_num) (by norm_num)
    mixed_109_val (by norm_num)

/-- The step is larger than 10^10 and is a product of eight distinct primes,
all larger than the length. -/
theorem mixed_step_factorization :
    mixedD = 113*127*131*137*139*149*151*157 ∧
    (113 : ℕ).Prime ∧ (127 : ℕ).Prime ∧ (131 : ℕ).Prime ∧
    (137 : ℕ).Prime ∧ (139 : ℕ).Prime ∧ (149 : ℕ).Prime ∧
    (151 : ℕ).Prime ∧ (157 : ℕ).Prime ∧ 10^10 < mixedD := by
  norm_num [mixedD]

/-- The example's full product is not a perfect power of any exponent > 1.
The product is not expanded or factored. -/
theorem mixed_example_not_power (l z : ℕ) (hl : 1 < l) :
    (∏ i ∈ Finset.range 110, (mixedN+i*mixedD)) ≠ z^l := by
  exact length_110_mixed_cut (by norm_num [mixedN]) (by norm_num [mixedD])
    mixed_coprime mixed_59_val mixed_109_val (by norm_num) l hl z

#print axioms small_multiple_eq
#print axioms short_off_center
#print axioms valuation_sum_double
#print axioms valuation_sum_single
#print axioms two_prime_coprime_exponents_no_power
#print axioms two_prime_cut_no_power
#print axioms upper_factorial_valuation
#print axioms factorial_anchor_two_prime_cut
#print axioms length_110_mixed_cut
#print axioms mixed_coprime
#print axioms mixed_product_small_prime_squared
#print axioms mixed_row_59
#print axioms mixed_row_109
#print axioms mixed_product_valuation_59
#print axioms mixed_product_valuation_109
#print axioms mixed_example_not_power

end Erdos672AnchorCut
