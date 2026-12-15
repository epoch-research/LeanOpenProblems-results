import Submission.Erdos975Landreau975

/-!
# The finite sorted-prime step in Erdős's divisor bound

All cutoffs here are integral.  The condition `N ≤ d^4` means exactly
`N^(1/4) ≤ d`, and `p^r ≤ N` means exactly `p ≤ N^(1/r)` for positive
integers.  Thus no choice of rounded roots is hidden in the definitions.
-/

open Finset
namespace Erdos975FiniteDivisor975

open Erdos975Landreau975

/-- Divisors of `m` at most `N`. -/
def smallDivisors (N m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d ↦ d ≤ N)

/-- The rank-`r` smooth family, independently of the number being divided. -/
def smoothFamily (N r : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter (fun d ↦ N ≤ d ^ 4 ∧ ∀ p ∈ d.primeFactors, p ^ r ≤ N)

/-- Those members of the smooth family which divide `m`. -/
def smoothDivisors (N r m : ℕ) : Finset ℕ :=
  (smoothFamily N r).filter (fun d ↦ d ∣ m)


/-- The small-divisor set is exactly the positive integers at most `N` that
divide `m`; no zero divisor is hidden by the `Nat.divisors` convention. -/
theorem smallDivisors_eq_interval_filter (N m : ℕ) (hm : m ≠ 0) :
    smallDivisors N m = (Ioc 0 N).filter (fun d ↦ d ∣ m) := by
  ext d
  simp only [smallDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hd, _⟩, hN⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)
    exact ⟨⟨hdpos, hN⟩, hd⟩
  · rintro ⟨⟨_, hN⟩, hd⟩
    exact ⟨⟨hd, hm⟩, hN⟩

/-- An integer power cutoff is equivalent to the corresponding real root
cutoff, for every positive exponent. -/
theorem pow_le_cutoff_iff_real_root (N p r : ℕ) (hr : 0 < r) :
    p ^ r ≤ N ↔ (p : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ)) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hroot : (p : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ)) ↔ (p : ℝ) ^ r ≤ N := by
    simpa only [one_div, Real.rpow_natCast] using
      (Real.le_rpow_inv_iff_of_pos (by positivity : (0 : ℝ) ≤ p)
        (by positivity : (0 : ℝ) ≤ N) hrR)
  constructor
  · intro h
    apply hroot.mpr
    exact_mod_cast h
  · intro h
    have hh := hroot.mp h
    exact_mod_cast hh

/-- Membership of the integer-defined smooth family is exactly the usual
real-analytic condition `N^(1/4) ≤ d ≤ N` and `p ≤ N^(1/r)` for each prime
divisor. -/
theorem mem_smoothFamily_iff_real (N r d : ℕ) (hr : 0 < r) :
    d ∈ smoothFamily N r ↔ 1 ≤ d ∧ (d : ℝ) ≤ N ∧
      (N : ℝ) ^ (1 / (4 : ℝ)) ≤ (d : ℝ) ∧
      ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ)) := by
  have hroot : (N : ℝ) ^ (1 / (4 : ℝ)) ≤ (d : ℝ) ↔ N ≤ d ^ 4 := by
    have h := Real.rpow_inv_le_iff_of_pos (by positivity : (0 : ℝ) ≤ N)
      (by positivity : (0 : ℝ) ≤ d) (by norm_num : (0 : ℝ) < 4)
    have h' : (N : ℝ) ^ (1 / (4 : ℝ)) ≤ (d : ℝ) ↔ (N : ℝ) ≤ (d : ℝ) ^ 4 := by
      simpa only [one_div, Real.rpow_ofNat] using h
    constructor
    · intro hh
      have hh' := h'.mp hh
      exact_mod_cast hh'
    · intro hh
      apply h'.mpr
      exact_mod_cast hh
  simp only [smoothFamily, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hd0, hdN⟩, hN, hs⟩
    refine ⟨by omega, by exact_mod_cast hdN, hroot.mpr hN, ?_⟩
    intro p hp
    exact (pow_le_cutoff_iff_real_root N p r hr).mp (hs p hp)
  · rintro ⟨hd0, hdN, hN, hs⟩
    refine ⟨⟨by omega, by exact_mod_cast hdN⟩, hroot.mp hN, ?_⟩
    intro p hp
    exact (pow_le_cutoff_iff_real_root N p r hr).mpr (hs p hp)

/-- At least half of the divisors of a positive integer lie on or above its
square root.  Complementary divisors give the injection. -/
theorem tau_le_twice_card_large_divisors (a : ℕ) (ha : a ≠ 0) :
    tau a ≤ 2 * (a.divisors.filter (fun d ↦ a ≤ d ^ 2)).card := by
  let big := a.divisors.filter (fun d ↦ a ≤ d ^ 2)
  let small := a.divisors.filter (fun d ↦ ¬ a ≤ d ^ 2)
  have hsmall_big : small.card ≤ big.card := by
    apply Finset.card_le_card_of_injOn (fun d : ℕ ↦ a / d)
    · intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ a := (Nat.mem_divisors.mp hd'.1).1
      have hprod : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd
      have hsmall : d ^ 2 < a := Nat.lt_of_not_ge hd'.2
      have hle : d ≤ a / d := by nlinarith
      have hlarge : a ≤ (a / d) ^ 2 := by nlinarith
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, ha⟩,
        hlarge⟩
    · intro d hd e he hde
      have hdd : d ∣ a := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hed : e ∣ a := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
      change a / d = a / e at hde
      calc
        d = a / (a / d) := (Nat.div_div_self hdd ha).symm
        _ = a / (a / e) := by rw [hde]
        _ = e := Nat.div_div_self hed ha
  have hpartition : big.card + small.card = a.divisors.card :=
    Finset.card_filter_add_card_filter_not (fun d ↦ a ≤ d ^ 2)
  change a.divisors.card ≤ 2 * big.card
  omega

/-- A list of primes contributes at most a factor two to `τ` per entry,
without requiring distinctness or coprimality. -/
theorem tau_list_prod_le (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    tau l.prod ≤ 2 ^ l.length := by
  induction l with
  | nil => simp [tau]
  | cons p l ih =>
      have hp : p.Prime := hl p (by simp)
      have hrest : ∀ q ∈ l, q.Prime := by
        intro q hq
        exact hl q (by simp [hq])
      have ht : tau p = 2 := by
        simpa [tau, ArithmeticFunction.sigma_zero_apply] using
          (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)
      calc
        tau (p :: l).prod ≤ tau p * tau l.prod := by
          simp only [List.prod_cons]; exact tau_mul_le p l.prod
        _ ≤ 2 * 2 ^ l.length := by rw [ht]; exact Nat.mul_le_mul_left 2 (ih hrest)
        _ = 2 ^ (p :: l).length := by simp [pow_succ, Nat.mul_comm]

/-- If all terms of a list are at least `b`, then its product is at least
`b` raised to its length. -/
theorem pow_length_le_list_prod (b : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, b ≤ p) :
    b ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
      have hp : b ≤ p := hl p (by simp)
      have hrest : ∀ q ∈ l, b ≤ q := by intro q hq; exact hl q (by simp [hq])
      calc
        b ^ (p :: l).length = b * b ^ l.length := by simp [pow_succ, Nat.mul_comm]
        _ ≤ p * l.prod := Nat.mul_le_mul hp (ih hrest)
        _ = (p :: l).prod := rfl


/-- Cut the sorted prime factorization just before the first prefix exceeding
`N`.  The tail is bounded below by a power of its first prime, and above in
divisor count by a power of two.  This also covers an empty prefix. -/
theorem sorted_prime_cut (N m : ℕ) (hN : 1 ≤ N) (hm : m ≠ 0) (hmN : N < m) :
    ∃ a b p L : ℕ, m = a * b ∧ a ≤ N ∧ N < a * p ∧ p.Prime ∧
      (∀ q : ℕ, q.Prime → q ∣ a → q ≤ p) ∧
      p ^ L ≤ b ∧ tau b ≤ 2 ^ L := by
  classical
  let l := m.primeFactorsList
  let good := (Finset.range (l.length + 1)).filter (fun j ↦ (l.take j).prod ≤ N)
  have hgood : good.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa using hN
  let j := good.max' hgood
  have hjgood : j ∈ good := Finset.max'_mem good hgood
  have hjle : j ≤ l.length := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hjgood).1
    omega
  have hja : (l.take j).prod ≤ N := (Finset.mem_filter.mp hjgood).2
  have hjlt : j < l.length := by
    by_contra h
    have heq : j = l.length := by omega
    have hprod : (l.take j).prod = m := by
      rw [heq, List.take_length]
      exact Nat.prod_primeFactorsList hm
    omega
  have hjnext : N < (l.take (j + 1)).prod := by
    by_contra h
    have hmem : j + 1 ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hmax : j + 1 ≤ j := Finset.le_max' good (j + 1) hmem
    omega
  let p := l[j]
  let a := (l.take j).prod
  let b := (l.drop j).prod
  let L := (l.drop j).length
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (List.getElem_mem hjlt)
  have hab : a * b = m := by
    dsimp [a, b, l]
    rw [List.prod_take_mul_prod_drop, Nat.prod_primeFactorsList hm]
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at hab
    exact hm hab.symm
  have hs : l.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted m).pairwise
  have hsplit : (l.take j).Pairwise (· ≤ ·) ∧ (l.drop j).Pairwise (· ≤ ·) ∧
      ∀ x ∈ l.take j, ∀ y ∈ l.drop j, x ≤ y := by
    rw [← List.take_append_drop j l, List.pairwise_append] at hs
    exact hs
  have hpdrop : p ∈ l.drop j := by
    change l[j] ∈ l.drop j
    rw [List.drop_eq_getElem_cons hjlt]
    exact List.mem_cons_self
  have hbefore : ∀ q ∈ l.take j, q ≤ p := by
    intro q hq
    exact hsplit.2.2 q hq p hpdrop
  have hafter : ∀ q ∈ l.drop j, p ≤ q := by
    have hsdrop := hsplit.2.1
    rw [List.drop_eq_getElem_cons hjlt, List.pairwise_cons] at hsdrop
    intro q hq
    rw [List.drop_eq_getElem_cons hjlt, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst q; exact le_rfl
    · exact hsdrop.1 q hq
  have hprime_take : ∀ q ∈ l.take j, q.Prime := by
    intro q hq
    apply Nat.prime_of_mem_primeFactorsList
    exact (List.take_sublist j l).subset hq
  have hprime_drop : ∀ q ∈ l.drop j, q.Prime := by
    intro q hq
    apply Nat.prime_of_mem_primeFactorsList
    exact (List.drop_sublist j l).subset hq
  have hprime_divisor : ∀ q : ℕ, q.Prime → q ∣ a → q ≤ p := by
    intro q hq hqa
    have hperm : List.Perm (l.take j) a.primeFactorsList :=
      Nat.primeFactorsList_unique rfl hprime_take
    have hqmem : q ∈ a.primeFactorsList := (Nat.mem_primeFactorsList ha0).mpr ⟨hq, hqa⟩
    exact hbefore q (hperm.mem_iff.mpr hqmem)
  have hpL : p ^ L ≤ b := pow_length_le_list_prod p (l.drop j) hafter
  have htb : tau b ≤ 2 ^ L := tau_list_prod_le (l.drop j) hprime_drop
  have hnext : N < a * p := by
    simpa [a, p, List.prod_take_succ l j hjlt] using hjnext
  exact ⟨a, b, p, L, hab.symm, hja, hnext, hp, hprime_divisor, hpL, htb⟩


/-- A tail of length `L` whose primes are all at least `p` has length at
most `D*s` if `N ≤ p^s` and the entire product is at most `N^D`. -/
theorem tail_length_le_of_pow_bound (N D m p b L s : ℕ) (hN : 2 ≤ N)
    (hsize : m ≤ N ^ D) (hb : b ≤ m) (hpL : p ^ L ≤ b) (hNp : N ≤ p ^ s) :
    L ≤ D * s := by
  have hpow : N ^ L ≤ N ^ (D * s) := by
    calc
      N ^ L ≤ (p ^ s) ^ L := Nat.pow_le_pow_left hNp L
      _ = (p ^ L) ^ s := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ b ^ s := Nat.pow_le_pow_left hpL s
      _ ≤ m ^ s := Nat.pow_le_pow_left hb s
      _ ≤ (N ^ D) ^ s := Nat.pow_le_pow_left hsize s
      _ = N ^ (D * s) := by rw [pow_mul]
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < N)).mp hpow

/-- The explicit constant used in the finite alternative. -/
def divisorConstant (D : ℕ) : ℕ := 2 ^ (2 * D + 1)

/-- The sharp finite divisor alternative.  For `m ≤ N^D`, either the ordinary
small divisors control `τ(m)`, or a single rank `r ≥ 2` controls it using the
`N^(1/r)`-smooth divisors in `[N^(1/4),N]`.  The second family is nonempty.
No exceptional-set, prime-power, or asymptotic hypothesis is needed here. -/
theorem divisor_smooth_alternative (N D m : ℕ) (hN : 2 ≤ N) (hm : m ≠ 0)
    (hsize : m ≤ N ^ D) :
    tau m ≤ divisorConstant D * (smallDivisors N m).card ∨
      ∃ r : ℕ, 2 ≤ r ∧ (smoothDivisors N r m).Nonempty ∧
        tau m ≤ (divisorConstant D) ^ r * (smoothDivisors N r m).card := by
  classical
  have hKpos : 0 < divisorConstant D := by unfold divisorConstant; positivity
  by_cases hmN : m ≤ N
  · left
    have heq : smallDivisors N m = m.divisors := by
      unfold smallDivisors
      apply Finset.filter_eq_self.mpr
      intro d hd
      exact (Nat.divisor_le hd).trans hmN
    rw [heq]
    change m.divisors.card ≤ divisorConstant D * m.divisors.card
    exact Nat.le_mul_of_pos_left _ hKpos
  · obtain ⟨a, b, p, L, hmab, haN, hnext, hp, hprimes, hpL, htb⟩ :=
      sorted_prime_cut N m (by omega) hm (by omega)
    have ha0 : a ≠ 0 := by
      intro ha
      simp [ha] at hmab
      exact hm hmab
    have hadvd : a ∣ m := hmab ▸ dvd_mul_right a b
    have hbdvd : b ∣ m := hmab ▸ dvd_mul_left b a
    have hb_le : b ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hbdvd
    have hsub_tau : tau m ≤ tau a * tau b := by rw [hmab]; exact tau_mul_le a b
    by_cases hlarge : N ≤ p ^ 2
    · left
      have hL : L ≤ 2 * D := by
        have h := tail_length_le_of_pow_bound N D m p b L 2 hN hsize hb_le hpL hlarge
        omega
      have hpow : 2 ^ L ≤ divisorConstant D := by
        unfold divisorConstant
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hcard : tau a ≤ (smallDivisors N m).card := by
        unfold tau smallDivisors
        apply Finset.card_le_card
        intro d hd
        apply Finset.mem_filter.mpr
        exact ⟨(Nat.divisors_subset_of_dvd hm hadvd) hd, (Nat.divisor_le hd).trans haN⟩
      calc
        tau m ≤ tau a * tau b := hsub_tau
        _ ≤ (smallDivisors N m).card * divisorConstant D := Nat.mul_le_mul hcard (htb.trans hpow)
        _ = divisorConstant D * (smallDivisors N m).card := Nat.mul_comm _ _
    · have hp2 : p ^ 2 < N := by omega
      let r := Nat.log p N
      have hr : 2 ≤ r := Nat.le_log_of_pow_le hp.one_lt hp2.le
      have hpr : p ^ r ≤ N := Nat.pow_log_le_self p (by omega)
      have hNpr : N ≤ p ^ (r + 1) := by
        have h := Nat.lt_pow_succ_log_self hp.one_lt N
        exact h.le
      have hL : L ≤ D * (r + 1) :=
        tail_length_le_of_pow_bound N D m p b L (r + 1) hN hsize hb_le hpL hNpr
      have ha2 : N < a ^ 2 := by
        have hpa : p < a := by
          by_contra hh
          have hh' : a ≤ p := by omega
          have hmul := Nat.mul_le_mul_right p hh'
          nlinarith
        nlinarith
      have hcard : tau a ≤ 2 * (smoothDivisors N r m).card := by
        have hsub : a.divisors.filter (fun d ↦ a ≤ d ^ 2) ⊆ smoothDivisors N r m := by
          intro d hd
          obtain ⟨hd, hlarge_d⟩ := Finset.mem_filter.mp hd
          have hda : d ∣ a := (Nat.mem_divisors.mp hd).1
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hda (Nat.pos_of_ne_zero ha0)
          have hdN : d ≤ N := (Nat.divisor_le hd).trans haN
          have hfour : N ≤ d ^ 4 := by
            have hh := Nat.pow_le_pow_left hlarge_d 2
            have heq : (d ^ 2) ^ 2 = d ^ 4 := by ring
            rw [heq] at hh
            omega
          have hsmooth : ∀ q ∈ d.primeFactors, q ^ r ≤ N := by
            intro q hq
            have hq' := Nat.mem_primeFactors.mp hq
            have hqp : q ≤ p := hprimes q hq'.1 (hq'.2.1.trans hda)
            exact (Nat.pow_le_pow_left hqp r).trans hpr
          apply Finset.mem_filter.mpr
          constructor
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_Ioc.mpr ⟨hdpos, hdN⟩, hfour, hsmooth⟩
          · exact hda.trans hadvd
        have hhalf := tau_le_twice_card_large_divisors a ha0
        exact hhalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
      have hexp : L + 1 ≤ (2 * D + 1) * r := by nlinarith
      have hcoeff : 2 ^ (L + 1) ≤ (divisorConstant D) ^ r := by
        unfold divisorConstant
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) hexp
      have hmain : tau m ≤ (divisorConstant D) ^ r * (smoothDivisors N r m).card := by
        calc
          tau m ≤ tau a * tau b := hsub_tau
          _ ≤ (2 * (smoothDivisors N r m).card) * 2 ^ L := Nat.mul_le_mul hcard htb
          _ = 2 ^ (L + 1) * (smoothDivisors N r m).card := by rw [pow_succ]; ac_rfl
          _ ≤ (divisorConstant D) ^ r * (smoothDivisors N r m).card :=
            Nat.mul_le_mul_right _ hcoeff
      have hsne : (smoothDivisors N r m).Nonempty := by
        apply Finset.card_pos.mp
        by_contra hh
        have hc : (smoothDivisors N r m).card = 0 := by omega
        simp [hc] at hmain
        have htpos := tau_pos hm
        omega
      exact Or.inr ⟨r, hr, hsne, hmain⟩

#print axioms smallDivisors_eq_interval_filter
#print axioms pow_le_cutoff_iff_real_root
#print axioms mem_smoothFamily_iff_real
#print axioms tau_le_twice_card_large_divisors
#print axioms tau_list_prod_le
#print axioms pow_length_le_list_prod
#print axioms sorted_prime_cut
#print axioms tail_length_le_of_pow_bound
#print axioms divisor_smooth_alternative

end Erdos975FiniteDivisor975
