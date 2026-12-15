import Submission.Trajectory

/-!
For each nonempty subset of the odd primes in an exponent, take the products of
`a ^ d - 1` and of `a ^ d + 1` over all subproducts `d` (including `d = 1`).
When `a ≡ 2 (mod 4)`, both products are `3 (mod 4)`.  A prime occurring to odd
order in one of them determines the subset up to membership of that prime.
-/

open Nat

namespace Erdos364

/-- A prime that satisfies the Fermat congruence for the base even modulo its cube. -/
def CubePrime (a q : ℕ) : Prop := q.Prime ∧ q ^ 3 ∣ a ^ (q - 1) - 1

namespace Binary

def Valid (s : Finset ℕ) := ∀ p ∈ s, p.Prime ∧ Odd p

def expo (s : Finset ℕ) := ∏ p ∈ s, p

def term (a : ℕ) (b : Bool) (n : ℕ) := if b then a ^ n + 1 else a ^ n - 1

def allTerms (a : ℕ) (b : Bool) (s : Finset ℕ) := ∏ t ∈ s.powerset, term a b (expo t)

variable {s t : Finset ℕ} {a p q k d : ℕ} {b : Bool}

lemma Valid.sub (hs : Valid s) (ht : t ⊆ s) : Valid t := fun p hp ↦ hs p (ht hp)

lemma Valid.pos (hs : Valid s) : 0 < expo s :=
  Finset.prod_pos fun p hp ↦ (hs p hp).1.pos

lemma Valid.odd (hs : Valid s) : Odd (expo s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [expo]⟩
  | @insert p t hp ih =>
    rw [expo, Finset.prod_insert hp, Nat.odd_mul]
    exact ⟨(hs _ (Finset.mem_insert_self ..)).2, ih (hs.sub (Finset.subset_insert ..))⟩

lemma Valid.gt (hs : Valid s) (hne : s.Nonempty) : 1 < expo s := by
  obtain ⟨p,hp⟩ := hne
  exact lt_of_lt_of_le (hs _ hp).1.one_lt (Nat.le_of_dvd hs.pos
    (Finset.dvd_prod_of_mem (fun n ↦ n) hp))

lemma expo_dvd (ht : t ⊆ s) : expo t ∣ expo s :=
  Finset.prod_dvd_prod_of_subset _ _ id ht

lemma Valid.not_dvd (hs : Valid s) (hp : p.Prime) (hn : p ∉ s) : ¬ p ∣ expo s := by
  rw [expo, hp.prime.dvd_finsetProd_iff]
  rintro ⟨r,hr,hd⟩
  exact hn (((prime_dvd_prime_iff_eq hp (hs _ hr).1).mp hd).symm ▸ hr)

lemma term_dvd (a : ℕ) (b : Bool) {u v : ℕ} (hv : Odd v) (hd : u ∣ v) :
    term a b u ∣ term a b v := by
  cases b with
  | false => exact Nat.pow_sub_one_dvd_pow_sub_one a hd
  | true =>
    obtain ⟨n,rfl⟩ := hd
    have hn := (Nat.odd_mul.mp hv).2
    simp only [term, if_true, pow_mul]
    simpa using hn.nat_add_dvd_pow_add_pow (a ^ u) 1

lemma term_ne (ha : 1 < a) (b : Bool) (hd : 0 < d) : term a b d ≠ 0 := by
  have := Nat.one_lt_pow hd.ne' ha
  unfold term
  split <;> omega

lemma split_terms (a d : ℕ) (b : Bool) :
    (a ^ 2) ^ d - 1 = term a b d * term a (!b) d := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  have h := Nat.sq_sub_sq (a ^ d) 1
  cases b <;> simpa [term, mul_comm] using h

lemma opposite (ha : 1 < a) (hq : q % 4 = 3) (hd : 0 < d)
    (h : q ∣ term a b d) : ¬ q ∣ term a (!b) d := by
  have h1 := Nat.one_lt_pow hd.ne' ha
  have he : a ^ d + 1 = a ^ d - 1 + 2 := by omega
  have haux : q ∣ a ^ d - 1 → q ∣ a ^ d + 1 → False := by
    intro hm hp
    have h2 := (Nat.dvd_add_iff_right hm).mpr (he ▸ hp : q ∣ a ^ d - 1 + 2)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  cases b
  · exact haux h
  · exact fun hn ↦ haux hn h

lemma three_prime (hn : d % 4 = 3) :
    ∃ q, q.Prime ∧ q % 4 = 3 ∧ Odd (d.factorization q) := by
  by_contra! h
  have hd : d ≠ 0 := by omega
  have hm : d ≡ 1 [MOD 4] := by
    have he : ∏ q ∈ d.primeFactors, q ^ d.factorization q ≡
        ∏ _q ∈ d.primeFactors, (1 : ℕ) [MOD 4] := by
      apply Nat.ModEq.prod
      intro q hq
      obtain ⟨hp,hdq,_⟩ := mem_primeFactors.mp hq
      have h2 : q ≠ 2 := by rintro rfl; omega
      have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
      rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h1 | h3
      · have he : q ≡ 1 [MOD 4] := h1
        simpa using he.pow (d.factorization q)
      · obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp (h q hp h3)
        have he : q ^ 2 ≡ 1 [MOD 4] := (show q ≡ 3 [MOD 4] from h3).pow 2
        rw [hk, ← two_mul, pow_mul]
        simpa using he.pow k
    simpa only [← prod_primeFactors_pow_factorization hd, Finset.prod_const_one] using he
  have : d % 4 = 1 := hm
  omega

lemma prod_three {ι : Type} (u : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ u, f i % 4 = 3)
    (hu : Odd u.card) : (∏ i ∈ u, f i) % 4 = 3 := by
  have he : ∏ i ∈ u, f i ≡ ∏ _i ∈ u, (3 : ℕ) [MOD 4] :=
    Nat.ModEq.prod fun i hi ↦ hf i hi
  obtain ⟨r,hr⟩ := hu
  rw [Finset.prod_const, hr, pow_succ, pow_mul] at he
  have ht : (3 ^ 2 : ℕ) ≡ 1 [MOD 4] := by decide
  have he' := he.trans ((ht.pow r).mul (Nat.ModEq.refl 3))
  rw [one_pow, one_mul] at he'
  exact he'

lemma allTerms_mod (ha : a % 4 = 2) (hs : Valid s) (hs' : s.Nonempty) (b : Bool) :
    allTerms a b s % 4 = 3 := by
  have hm : ∅ ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have htf (t) (ht : t ∈ s.powerset.erase ∅) : 4 ∣ a ^ expo t := by
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
    have h2 := (hs.sub (Finset.mem_powerset.mp hsub)).gt
      (Finset.nonempty_iff_ne_empty.mpr hne)
    exact (pow_dvd_pow_of_dvd (show 2 ∣ a by omega) 2).trans (pow_dvd_pow _ h2)
  have ha' : 1 < a := by omega
  have hodd : Odd (s.powerset.erase ∅).card := by
    rw [Finset.card_erase_of_mem hm, Finset.card_powerset, Nat.odd_iff]
    have hd := dvd_pow_self 2 (Finset.card_pos.mpr hs').ne'
    have hp : 0 < 2 ^ s.card := Nat.pow_pos (by decide)
    omega
  rw [allTerms, ← Finset.mul_prod_erase _ _ hm]
  cases b with
  | false =>
    have h : (∏ t ∈ s.powerset.erase ∅, term a false (expo t)) % 4 = 3 := by
      apply prod_three _ _ _ hodd
      intro t ht
      have := htf t ht
      have hp : 0 < a ^ expo t := Nat.pow_pos (by omega)
      simp only [term, Bool.false_eq_true, ↓reduceIte]
      omega
    rw [Nat.mul_mod, h]
    have : term a false (expo ∅) % 4 = 1 := by simp [term, expo]; omega
    rw [this]
  | true =>
    have h : ∏ t ∈ s.powerset.erase ∅, term a true (expo t) ≡
        ∏ _t ∈ s.powerset.erase ∅, (1 : ℕ) [MOD 4] := by
      apply Nat.ModEq.prod
      intro t ht
      have := htf t ht
      change (a ^ expo t + 1) % 4 = 1
      omega
    rw [Finset.prod_const_one] at h
    have h1 : term a true (expo ∅) ≡ 3 [MOD 4] := by
      change term a true (expo ∅) % 4 = 3
      simp [term, expo]
      omega
    exact h1.mul h

/-- The valuation is unchanged when an exponent is multiplied by a number prime
    to the modulus, if the prime already divides the difference. -/
lemma val_lift (ha : 1 < a) (hd : q ∣ a - 1) (hk : ¬q ∣ k) :
    (a ^ k - 1).factorization q = (a - 1).factorization q := by
  have he : 1 ≡ a [MOD q] := (Nat.modEq_iff_dvd' ha.le).mpr hd
  have hsum : (∑ i ∈ Finset.range k, a ^ i) ≡ k [MOD q] := by
    simpa using (Nat.ModEq.sum (s := Finset.range k) (f := fun i ↦ a ^ i)
      (g := fun i ↦ 1 ^ i) fun i _ ↦ he.symm.pow i)
  have hn := mt (hsum.dvd_iff (dvd_refl q)).mp hk
  have h0 : (∑ i ∈ Finset.range k, a ^ i) ≠ 0 := fun h ↦ hn (h.symm ▸ dvd_zero q)
  have hh : a ^ k - 1 = (a - 1) * ∑ i ∈ Finset.range k, a ^ i := by
    apply Nat.sub_eq_of_eq_add
    rw [mul_comm]
    simpa only [Nat.sub_add_cancel ha.le] using (geom_sum_mul_add (a - 1) k).symm
  rw [hh, Nat.factorization_mul (by omega) h0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, Nat.add_zero]

def Occurs (a q : ℕ) (s : Finset ℕ) := q ∣ (a ^ 2) ^ expo s - 1

lemma Occurs.mono (ht : t ⊆ s) (h : Occurs a q t) : Occurs a q s :=
  dvd_trans h (Nat.pow_sub_one_dvd_pow_sub_one _ (expo_dvd ht))

lemma Occurs.remove (hs : Valid s) (ht : Valid t) (hp : p ∈ s) (hn : p ∉ t)
    (h : Occurs a q s) (h' : Occurs a q t) : Occurs a q (s.erase p) := by
  unfold Occurs at *
  have hcop := (hs p hp).1.coprime_iff_not_dvd.mpr (ht.not_dvd (hs p hp).1 hn)
  have hg := Nat.dvd_gcd h h'
  have he : expo s = p * expo (s.erase p) := (Finset.mul_prod_erase s id hp).symm
  rw [Nat.pow_sub_one_gcd_pow_sub_one, he, hcop.gcd_mul_left_cancel] at hg
  exact hg.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.gcd_dvd_left _ _))

lemma selected_top (hs : Valid s) (hq : q.Prime)
    (hn : Odd ((allTerms a b s).factorization q)) : q ∣ term a b (expo s) := by
  have h : q ∣ allTerms a b s := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.odd_iff] at hn
    omega
  rw [allTerms, hq.prime.dvd_finsetProd_iff] at h
  obtain ⟨t,ht,hq'⟩ := h
  exact hq'.trans (term_dvd _ _ hs.odd (expo_dvd (Finset.mem_powerset.mp ht)))

lemma val_term (ha : 1 < a) (hs : Valid s) (hq3 : q % 4 = 3)
    (h : q ∣ term a b (expo s)) (ht : t ⊆ s) :
    ((a ^ 2) ^ expo t - 1).factorization q = (term a b (expo t)).factorization q := by
  have hp := (hs.sub ht).pos
  have hn : ¬ q ∣ term a (!b) (expo t) := fun hd ↦
    opposite ha hq3 hs.pos h (hd.trans (term_dvd _ _ hs.odd (expo_dvd ht)))
  rw [split_terms a (expo t) b, Nat.factorization_mul (term_ne ha _ hp) (term_ne ha _ hp),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, Nat.add_zero]

/-- If the sign-product has odd valuation at `q`, we cannot remove any other
    prime in `s` while keeping `q` as a divisor. The summands pair off otherwise. -/
lemma selected_minimal (ha : 1 < a) (hs : Valid s) (hq : q.Prime) (hq3 : q % 4 = 3)
    (hn : Odd ((allTerms a b s).factorization q)) (hp : p ∈ s) (hne : p ≠ q) :
    ¬ Occurs a q (s.erase p) := by
  intro h
  have htop := selected_top hs hq hn
  let f := fun t ↦ ((a ^ 2) ^ expo t - 1).factorization q
  have he : (allTerms a b s).factorization q = ∑ t ∈ s.powerset, f t := by
    rw [allTerms, Nat.factorization_prod_apply (fun t ht ↦
      term_ne ha _ (hs.sub (Finset.mem_powerset.mp ht)).pos)]
    exact Finset.sum_congr rfl fun t ht ↦
      (val_term ha hs hq3 htop (Finset.mem_powerset.mp ht)).symm
  have hsub : s.erase p ⊆ s := Finset.erase_subset _ _
  have hpair (t) (ht : t ∈ (s.erase p).powerset) : f (insert p t) = f t := by
    have ht' := Finset.mem_powerset.mp ht
    have hpt : p ∉ t := (Finset.subset_erase.mp ht').2
    have hst : insert p t ⊆ s := Finset.insert_subset hp (ht'.trans hsub)
    have hv := hs.sub (ht'.trans hsub)
    by_cases hd : Occurs a q (insert p t)
    · have hq0 := Occurs.remove (hs.sub hst) (hs.sub hsub) (Finset.mem_insert_self ..)
        (Finset.notMem_erase _ _) hd h
      rw [Finset.erase_insert hpt] at hq0
      have hqp : ¬q ∣ p := fun hqp ↦ hne ((prime_dvd_prime_iff_eq hq (hs _ hp).1).mp hqp).symm
      have h1 := Nat.one_lt_pow hv.pos.ne' (Nat.one_lt_pow (by decide : 2 ≠ 0) ha)
      have hex : expo (insert p t) = expo t * p := by rw [expo, Finset.prod_insert hpt, mul_comm]; rfl
      dsimp [f]
      rw [hex, pow_mul]
      exact val_lift h1 hq0 hqp
    · have hn' : ¬ Occurs a q t := fun hh ↦ hd (hh.mono (Finset.subset_insert ..))
      exact (Nat.factorization_eq_zero_of_not_dvd hd).trans
        (Nat.factorization_eq_zero_of_not_dvd hn').symm
  have hsum := Finset.sum_powerset_insert (Finset.notMem_erase p s) f
  rw [Finset.insert_erase hp, Finset.sum_congr (s₁ := (s.erase p).powerset)
    (f := fun t ↦ f (insert p t)) rfl hpair] at hsum
  rw [he, hsum] at hn
  exact Nat.not_even_iff_odd.mpr hn ⟨_, rfl⟩

/-- One signed witness for a prime subset. -/
structure Witness (a : ℕ) (s : Finset ℕ) (b : Bool) (q : ℕ) : Prop where
  prime : q.Prime
  mod4 : q % 4 = 3
  top : q ∣ term a b (expo s)
  minimal : ∀ p ∈ s, p ≠ q → ¬ Occurs a q (s.erase p)
  odd : Odd ((allTerms a b s).factorization q)

lemma witness_exists (ha : a % 4 = 2) (hs : Valid s) (hne : s.Nonempty) (b : Bool) :
    ∃ q, Witness a s b q := by
  obtain ⟨q,hq,hq3,hn⟩ := three_prime (allTerms_mod ha hs hne b)
  have h1 : 1 < a := by omega
  exact ⟨q, hq, hq3, selected_top hs hq hn,
    fun _ hp ↦ selected_minimal h1 hs hq hq3 hn hp, hn⟩

lemma Witness.occurs (w : Witness a s b q) : Occurs a q s := by
  unfold Occurs
  rw [split_terms a _ b]
  exact dvd_mul_of_dvd_left w.top _

lemma Witness.incl {c : Bool} (w : Witness a s b q) (w' : Witness a t c q)
    (hs : Valid s) (ht : Valid t) (hp : p ∈ s) (hne : p ≠ q) : p ∈ t := by
  by_contra hn
  exact w.minimal p hp hne (Occurs.remove hs ht hp hn w.occurs w'.occurs)

lemma Witness.uniq {c : Bool} {u : Finset ℕ} (hu : Valid u) (ha : 1 < a)
    (hs : s ⊆ u) (ht : t ⊆ u) (w : Witness a s b q) (w' : Witness a t c q)
    (he : q ∈ s ↔ q ∈ t) : s = t ∧ b = c := by
  have hv := hu.sub hs
  have hv' := hu.sub ht
  constructor
  · ext p
    by_cases h : p = q
    · exact h.symm ▸ he
    exact ⟨fun hp ↦ w.incl w' hv hv' hp h, fun hp ↦ w'.incl w hv' hv hp h⟩
  · by_contra hh
    have h : c = !b := by cases b <;> cases c <;> simp_all
    rw [h] at w'
    exact opposite ha w.mod4 hu.pos (w.top.trans (term_dvd _ _ hu.odd (expo_dvd hs)))
      (w'.top.trans (term_dvd _ _ hu.odd (expo_dvd ht)))

lemma Witness.top_odd (w : Witness a s b q) (ha : 1 < a) (hs : Valid s)
    (hn : q ∉ s) : Odd (((a ^ 2) ^ expo s - 1).factorization q) := by
  have he : (allTerms a b s).factorization q = (term a b (expo s)).factorization q := by
    rw [allTerms, Nat.factorization_prod_apply (fun t ht ↦
      term_ne ha _ (hs.sub (Finset.mem_powerset.mp ht)).pos)]
    apply Finset.sum_eq_single s
    · intro t ht hne
      have hsub := Finset.mem_powerset.mp ht
      obtain ⟨p,hp,hp'⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne hne)
      have hnq : p ≠ q := fun h ↦ hn (h ▸ hp)
      rw [← val_term ha hs w.mod4 w.top hsub]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ w.minimal p hp hnq
        (Occurs.mono (Finset.subset_erase.mpr ⟨hsub,hp'⟩) hd))
    · exact fun h ↦ False.elim (h (Finset.mem_powerset.mpr (Finset.Subset.refl _)))
  rw [val_term ha hs w.mod4 w.top (Finset.Subset.refl _), ← he]
  exact w.odd

/-- If the witness is not absorbed into the exponent, it must be a prime
    satisfying the stronger, cubic version of the Fermat congruence. -/
theorem Witness.cube (w : Witness a s b q) (hs : Valid s) (h : Center (a ^ k))
    (hd : expo s ∣ k) (hn : ¬ q ∣ k) : CubePrime a q := by
  have ha := h.base.1
  have hns : q ∉ s := fun hq ↦ hn ((Finset.dvd_prod_of_mem id hq).trans hd)
  have h2 : 1 < (a ^ 2) ^ expo s := Nat.one_lt_pow hs.pos.ne'
    (Nat.one_lt_pow (by decide) ha)
  have hsquare : q ^ 2 ∣ (a ^ 2) ^ expo s - 1 := by
    by_contra hsq
    have hh : SimplePrime q ((a ^ expo s) ^ 2 - 1) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact ⟨w.prime, w.occurs, hsq⟩
    obtain ⟨l,rfl⟩ := hd
    rw [pow_mul] at h
    exact hn (dvd_mul_of_dvd_right (h.dvd_multiplier hh) _)
  have hcub : q ^ 3 ∣ (a ^ 2) ^ expo s - 1 := by
    have ht : (a ^ 2) ^ expo s - 1 ≠ 0 := by omega
    have hodd := Nat.odd_iff.mp (w.top_odd ha hs hns)
    rw [w.prime.pow_dvd_iff_le_factorization ht] at hsquare ⊢
    omega
  let d := 2 * expo s
  have hd' : ¬ q ∣ d := fun he ↦ (w.prime.dvd_mul.mp he).elim
    (fun hq ↦ (by have := w.mod4; have := Nat.le_of_dvd (by decide : 0 < 2) hq; omega))
    (fun hq ↦ hn (hq.trans hd))
  have hnqa : ¬ q ∣ a := by
    intro hqa
    have hh := (Nat.modEq_iff_dvd' h2.le).mpr (show q ∣ (a ^ 2) ^ expo s - 1 from w.occurs)
    exact w.prime.not_dvd_one ((hh.dvd_iff (dvd_refl q)).mpr
      ((hqa.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (dvd_pow_self _ hs.pos.ne')))
  have hf : q ∣ a ^ (q - 1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card w.prime
      (w.prime.coprime_iff_not_dvd.mpr hnqa).symm)
  have h3 : 1 < a ^ (q - 1) := Nat.one_lt_pow (by have := w.prime.two_le; omega) ha
  have hlong : q ^ 3 ∣ (a ^ (q - 1)) ^ d - 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [← pow_mul] at hcub
    exact hcub.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  have hdl : d ≠ 0 := fun e ↦ hd' (e.symm ▸ dvd_zero _)
  have ht := Nat.one_lt_pow hdl h3
  rw [w.prime.pow_dvd_iff_le_factorization (by omega), val_lift h3 hf hd'] at hlong
  exact ⟨w.prime, (w.prime.pow_dvd_iff_le_factorization (by omega)).mpr hlong⟩

end Binary
end Erdos364
