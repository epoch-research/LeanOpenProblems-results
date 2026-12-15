import FormalConjecturesUtil

/-!
# A completely additive height for the Euler totient

This file proves exact height identities used in the spectral investigation.
It does not prove the unrestricted infinitude conjecture.
-/

namespace Erdos1003.Spectral

open scoped Nat
open Finset

/-- The weight of 2 is 1, and the weight of an odd prime is the weight of its predecessor. -/
def primeWeight (n : ℕ) : ℕ :=
  if n = 2 then 1 else
    ((n - 1).primeFactors.attach).sum fun q =>
      (n - 1).factorization q.val * primeWeight q.val
termination_by n
decreasing_by
  obtain ⟨_, hqdiv, hnne⟩ := Nat.mem_primeFactors.mp q.property
  have hle : q.val ≤ n - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hnne) hqdiv
  omega

/-- The completely additive extension of `primeWeight` to positive integers. -/
def height (n : ℕ) : ℕ := n.factorization.sum fun p e => e * primeWeight p

@[simp] theorem height_one : height 1 = 0 := by
  simp [height]

theorem height_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    height (a*b) = height a + height b := by
  rw [height, Nat.factorization_mul ha hb]
  apply Finsupp.sum_add_index <;> simp [add_mul]

theorem height_prime {p : ℕ} (hp : Nat.Prime p) : height p = primeWeight p := by
  simp [height, hp.factorization, Finsupp.sum_single_index]

theorem weight_pred {n : ℕ} (hn : n ≠ 2) : primeWeight n = height (n-1) := by
  rw [primeWeight]
  simp only [hn, ↓reduceIte, height, Finsupp.sum]
  exact Finset.sum_attach (n-1).primeFactors
    (fun q => (n-1).factorization q * primeWeight q)

theorem height_prime_pred {p : ℕ} (hp : Nat.Prime p) (hptwo : p ≠ 2) :
    height p = height (p-1) := by
  rw [height_prime hp, weight_pred hptwo]

@[simp] theorem height_two : height 2 = 1 := by
  rw [height_prime Nat.prime_two]
  rw [primeWeight]
  simp

theorem height_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    height (n^k) = k * height n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, height_mul (pow_ne_zero _ hn) hn, ih]
    simp [Nat.succ_mul, Nat.add_comm]

theorem height_prod {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    height (∏ x ∈ s, f x) = ∑ x ∈ s, height (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x ≠ 0 := by
      intro x hx
      exact hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, height_mul hfa (Finset.prod_ne_zero_iff.mpr hfs),
      Finset.sum_insert ha, ih hfs]

/-- On a prime, the predecessor has the same height except for 2. -/
theorem height_prime_step {p : ℕ} (hp : Nat.Prime p) :
    height p = height (p-1) + if p = 2 then 1 else 0 := by
  by_cases he : p=2
  · subst p; simp
  · simp [he, height_prime_pred hp he]

/-- Euler's product and complete additivity imply that the totient lowers
height by exactly one at positive even inputs, and preserves it at odd inputs. -/
theorem height_totient {n : ℕ} (hn : 0 < n) :
    height (Nat.totient n) + (if 2 ∣ n then 1 else 0) = height n := by
  let S := n.primeFactors
  have hps : ∀ p ∈ S, p ≠ 0 := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.ne_zero
  have hpms : ∀ p ∈ S, p - 1 ≠ 0 := by
    intro p hp
    have h := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hsum : (∑ p ∈ S, height p) = (∑ p ∈ S, height (p-1)) +
      (if 2 ∈ S then 1 else 0) := by
    calc
      (∑ p ∈ S, height p) =
          ∑ p ∈ S, (height (p-1) + if p = 2 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact height_prime_step (Nat.mem_primeFactors.mp hp).1
      _ = (∑ p ∈ S, height (p-1)) + (∑ p ∈ S, if p = 2 then 1 else 0) := by
            rw [Finset.sum_add_distrib]
      _ = _ := by simp
  have hmem : 2 ∈ S ↔ 2 ∣ n := by
    simp [S, Nat.mem_primeFactors, Nat.prime_two, hn.ne']
  have heq := congrArg height (Nat.totient_mul_prod_primeFactors n)
  change height (Nat.totient n * ∏ p ∈ S, p) =
    height (n * ∏ p ∈ S, (p-1)) at heq
  have hprod1 : height (∏ p ∈ S, p) = ∑ p ∈ S, height p := by
    simpa only [id_eq] using height_prod S id hps
  have hprod2 : height (∏ p ∈ S, (p-1)) = ∑ p ∈ S, height (p-1) :=
    height_prod S (fun p => p-1) hpms
  rw [height_mul (Nat.totient_pos.mpr hn).ne' (Finset.prod_ne_zero_iff.mpr hps),
    height_mul hn.ne' (Finset.prod_ne_zero_iff.mpr hpms), hprod1, hprod2] at heq
  have hif : (if 2 ∈ S then 1 else 0) = (if 2 ∣ n then 1 else 0) := by
    split_ifs <;> simp_all
  omega

/-- The height cannot exceed the base-two logarithm. -/
theorem two_pow_height_le {n : ℕ} (hn : 0 < n) : 2 ^ height n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; simp
    · have hn2 : 2 ≤ n := by omega
      by_cases hp : Nat.Prime n
      · by_cases h2 : n = 2
        · subst n; simp
        · rw [height_prime_pred hp h2]
          have hp1 : 0 < n-1 := by omega
          have hlt : n-1 < n := by omega
          exact (ih (n-1) hlt hp1).trans (Nat.sub_le _ _)
      · obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn2).mp hp
        have ha0 : a ≠ 0 := by intro hz; simp [hz] at hab; omega
        have hb0 : b ≠ 0 := by intro hz; simp [hz] at hab; omega
        rw [← hab, height_mul ha0 hb0, pow_add]
        exact Nat.mul_le_mul (ih a ha (Nat.pos_of_ne_zero ha0))
          (ih b hb (Nat.pos_of_ne_zero hb0))

/-- Every Fermat number has height at most its defining exponent; equality holds
only when it is prime. -/
theorem fermat_height_le (j : ℕ) :
    height (Nat.fermatNumber j) ≤ 2^j := by
  let F := Nat.fermatNumber j
  have hF : 0 < F := by dsimp [F]; have := Nat.two_lt_fermatNumber j; omega
  have hodd : ¬2 ∣ F := Nat.odd_fermatNumber j |>.not_two_dvd_nat
  have hh : height (Nat.totient F) = height F := by
    simpa [hodd] using height_totient hF
  have hphi : 0 < Nat.totient F := Nat.totient_pos.mpr hF
  apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
  calc
    2 ^ height F = 2 ^ height (Nat.totient F) := by rw [hh]
    _ ≤ Nat.totient F := two_pow_height_le hphi
    _ ≤ F-1 := by
      have : 1 < F := by dsimp [F]; have := Nat.two_lt_fermatNumber j; omega
      have := Nat.totient_lt F this
      omega
    _ = 2^(2^j) := by simp [F, Nat.fermatNumber]

/-- A composite Fermat number has strictly smaller height than its exponent. -/
theorem fermat_height_lt_of_composite (j : ℕ)
    (hc : ¬ Nat.Prime (Nat.fermatNumber j)) :
    height (Nat.fermatNumber j) < 2^j := by
  let F := Nat.fermatNumber j
  have hF : 0 < F := by dsimp [F]; have := Nat.two_lt_fermatNumber j; omega
  have hodd : ¬2 ∣ F := Nat.odd_fermatNumber j |>.not_two_dvd_nat
  have hh : height (Nat.totient F) = height F := by
    simpa [hodd] using height_totient hF
  have hphi : 0 < Nat.totient F := Nat.totient_pos.mpr hF
  have hphilt : Nat.totient F < F-1 := by
    have : 1 < F := by dsimp [F]; have := Nat.two_lt_fermatNumber j; omega
    have hle : Nat.totient F ≤ F-1 := by have := Nat.totient_lt F this; omega
    have hne : Nat.totient F ≠ F-1 := by
      intro he
      exact hc ((Nat.totient_eq_iff_prime hF).mp he)
    omega
  apply (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
  calc
    2 ^ height F = 2 ^ height (Nat.totient F) := by rw [hh]
    _ ≤ Nat.totient F := two_pow_height_le hphi
    _ < F-1 := hphilt
    _ = 2^(2^j) := by simp [F, Nat.fermatNumber]

/-- Euler's composite sixth Fermat number supplies a strict height defect. -/
theorem fermat_five_height_lt : height (Nat.fermatNumber 5) < 2^5 := by
  apply fermat_height_lt_of_composite
  norm_num [Nat.fermatNumber]

/-- Height of a positive rational represented by numerator and denominator. -/
def ratioHeight (a b : ℕ) : ℤ := (height b : ℤ) - height a

theorem ratioHeight_congr {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (heq : a*d = c*b) :
    ratioHeight a b = ratioHeight c d := by
  have he := congrArg height heq
  rw [height_mul ha hd, height_mul hc hb] at he
  simp only [ratioHeight]
  omega

theorem ratioHeight_mul {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    ratioHeight (a*c) (b*d) = ratioHeight a b + ratioHeight c d := by
  rw [ratioHeight, height_mul hb hd, height_mul ha hc]
  simp only [ratioHeight, Nat.cast_add]
  ring

/-- Odd normalized totients have ratio-height zero and even ones have one. -/
theorem ratioHeight_totient {n : ℕ} (hn : 0 < n) :
    ratioHeight (Nat.totient n) n = if 2 ∣ n then 1 else 0 := by
  have hh := height_totient hn
  unfold ratioHeight
  split_ifs at hh ⊢ <;> omega

@[simp] theorem height_fermat_pred (j : ℕ) :
    height (Nat.fermatNumber j - 1) = 2^j := by
  simp only [Nat.fermatNumber, Nat.add_sub_cancel]
  rw [height_pow (by norm_num : (2:ℕ) ≠ 0), height_two]
  simp

/-- A formal Fermat Euler factor has nonpositive ratio-height. -/
theorem fermat_ratioHeight_nonpos (j : ℕ) :
    ratioHeight (Nat.fermatNumber j - 1) (Nat.fermatNumber j) ≤ 0 := by
  have hh := fermat_height_le j
  simp only [ratioHeight, height_fermat_pred]
  omega

/-- A composite Fermat Euler factor has strictly negative ratio-height. -/
theorem fermat_ratioHeight_neg (j : ℕ)
    (hc : ¬ Nat.Prime (Nat.fermatNumber j)) :
    ratioHeight (Nat.fermatNumber j - 1) (Nat.fermatNumber j) < 0 := by
  have hh := fermat_height_lt_of_composite j hc
  simp only [ratioHeight, height_fermat_pred]
  omega

theorem fermat_five_ratioHeight_neg :
    ratioHeight (Nat.fermatNumber 5 - 1) (Nat.fermatNumber 5) < 0 := by
  apply fermat_ratioHeight_neg
  norm_num [Nat.fermatNumber]

/-- Odd and even normalized totients are never exactly equal. -/
theorem normalized_odd_even_ne {o e : ℕ} (ho : Odd o) (he : Even e)
    (hep : 0 < e) :
    (Nat.totient o : ℚ) / o ≠ (Nat.totient e : ℚ) / e := by
  have hop : 0 < o := by obtain ⟨a, ha⟩ := ho; omega
  have hoq : (o : ℚ) ≠ 0 := by exact_mod_cast hop.ne'
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast hep.ne'
  intro h
  have heqQ : (Nat.totient o : ℚ) * e = (Nat.totient e : ℚ) * o :=
    (div_eq_div_iff hoq heq).mp h
  have heqN : Nat.totient o * e = Nat.totient e * o := by exact_mod_cast heqQ
  have hweights := ratioHeight_congr (Nat.totient_pos.mpr hop).ne' hop.ne'
    (Nat.totient_pos.mpr hep).ne' hep.ne' heqN
  have hno : ¬ 2 ∣ o := ho.not_two_dvd_nat
  have hye : 2 ∣ e := he.two_dvd
  rw [ratioHeight_totient hop, ratioHeight_totient hep] at hweights
  simp [hno, hye] at hweights

/-- An omitted composite Fermat factor cannot equal a ratio of two odd
normalized totients, irrespective of the remaining finite Fermat factors. -/
theorem composite_fermat_product_not_odd_ratio {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (S : Finset ℕ) {j : ℕ} (hj : j ∈ S) (hc : ¬ Nat.Prime (Nat.fermatNumber j)) :
    Nat.totient a * b * (∏ i ∈ S, Nat.fermatNumber i) ≠
      a * Nat.totient b * (∏ i ∈ S, (Nat.fermatNumber i - 1)) := by
  have hapos : 0 < a := ha.pos
  have hbpos : 0 < b := hb.pos
  have hpa : 0 < Nat.totient a := Nat.totient_pos.mpr hapos
  have hpb : 0 < Nat.totient b := Nat.totient_pos.mpr hbpos
  have hnF : ∀ i ∈ S, Nat.fermatNumber i ≠ 0 := by
    intro i hi
    have := Nat.two_lt_fermatNumber i
    omega
  have hnm : ∀ i ∈ S, Nat.fermatNumber i - 1 ≠ 0 := by
    intro i hi
    have := Nat.two_lt_fermatNumber i
    omega
  have hsum : (∑ i ∈ S, height (Nat.fermatNumber i)) <
      ∑ i ∈ S, height (Nat.fermatNumber i - 1) := by
    apply Finset.sum_lt_sum
    · intro i hi
      rw [height_fermat_pred]
      exact fermat_height_le i
    · refine ⟨j, hj, ?_⟩
      rw [height_fermat_pred]
      exact fermat_height_lt_of_composite j hc
  have hta : height (Nat.totient a) = height a := by
    simpa [ha.not_two_dvd_nat] using height_totient hapos
  have htb : height (Nat.totient b) = height b := by
    simpa [hb.not_two_dvd_nat] using height_totient hbpos
  intro heq
  have hheq := congrArg height heq
  rw [height_mul (mul_ne_zero hpa.ne' hbpos.ne') (Finset.prod_ne_zero_iff.mpr hnF),
    height_mul hpa.ne' hbpos.ne',
    height_mul (mul_ne_zero hapos.ne' hpb.ne') (Finset.prod_ne_zero_iff.mpr hnm),
    height_mul hapos.ne' hpb.ne',
    height_prod S Nat.fermatNumber hnF,
    height_prod S (fun i => Nat.fermatNumber i - 1) hnm,
    hta, htb] at hheq
  omega

/-- The shifted Fermat factors have the exact dyadic product, with no primality
assumptions on the Fermat numbers. -/
theorem fermat_pred_product (j : ℕ) :
    2 * (∏ i ∈ Finset.range j, (Nat.fermatNumber i - 1)) = 2^(2^j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.prod_range_succ, Nat.fermatNumber, Nat.add_sub_cancel,
      ← mul_assoc, ih, ← pow_add, pow_succ (2 : ℕ) j]
    congr 1
    omega

/-- Euclid's Fermat product, including the normalization used by the infinite
product argument, is exact even for composite terms. -/
theorem fermat_product_balance (j : ℕ) :
    (∏ i ∈ Finset.range j, Nat.fermatNumber i) + 1 =
      2 * (∏ i ∈ Finset.range j, (Nat.fermatNumber i - 1)) := by
  rw [Nat.prod_fermatNumber, fermat_pred_product]
  simp only [Nat.fermatNumber]
  have hpow : 0 < (2:ℕ)^(2^j) := Nat.two_pow_pos _
  omega

/-- The first signed Fermat factor strictly dominates the entire later
unsigned tail: `t/(t+1) < 1 - 1/t^2` for `t ≥ 2`. -/
theorem fermat_head_dominates_tail {t : ℚ} (ht : 2 ≤ t) :
    t/(t+1) < (t^2-1)/t^2 := by
  have hp : 0 < t := by linarith
  apply (div_lt_div_iff₀ (by linarith : 0 < t+1) (sq_pos_of_pos hp)).mpr
  nlinarith [sq_nonneg (t-2)]

/-- The integer separation step used when a missing Fermat factor makes the
square of a prefix too accurate an approximation to a fixed rational. -/
theorem square_denominator_separation (a b A B H t : ℕ)
    (hB : 0 < B) (hHB : H*B < t) (hH : 2*b < H^2)
    (hstrict : a*B^2 < b*A^2)
    (hupper : (b*A^2 - a*B^2)*t^2 ≤ 2*b*B^2) : False := by
  have hd : 1 ≤ b*A^2 - a*B^2 := Nat.sub_pos_of_lt hstrict
  have hlt1 : (2*b)*B^2 < H^2 * B^2 :=
    Nat.mul_lt_mul_of_pos_right hH (pow_pos hB 2)
  have hlt2 : H^2 * B^2 < t^2 := by
    simpa only [mul_pow] using (Nat.pow_lt_pow_left hHB (by norm_num : (2:ℕ) ≠ 0))
  have hlt : 2*b*B^2 < t^2 := hlt1.trans hlt2
  have hge : t^2 ≤ (b*A^2 - a*B^2)*t^2 := by
    simpa only [one_mul] using Nat.mul_le_mul_right (t^2) hd
  omega

end Erdos1003.Spectral
