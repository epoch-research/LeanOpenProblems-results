/-
The totient-square lower-bound lemmas in the first section are adapted from
LeanPool/LatticeTriangle/Solution.lean.
Copyright (c) 2026 Evan Chen, Kenny Lau, Ken Ono, Jujian Zhang.
Released under the Apache 2.0 license; see LICENSE.LeanPool.
The remaining finite counting lemmas were developed for this submission.
-/
import Mathlib

/-!
# Finite inverse-totient counting tools
-/

namespace Erdos821Finite

open scoped BigOperators

/-! ## Finiteness of the full totient fibers -/

lemma pred_sq_ge (p : ℕ) (hp : 3 ≤ p) : p ≤ (p - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 from by omega]
  ring_nf
  nlinarith

lemma odd_prime_pow_le_totient_sq (p k : ℕ) (hp : Nat.Prime p) (hodd : p ≠ 2) (hk : 1 ≤ k) :
    p ^ k ≤ (p ^ k).totient ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [Nat.totient_prime_pow_succ hp, mul_pow]
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  calc p ^ (m + 1)
      = p ^ m * p := pow_succ p m
    _ ≤ p ^ m * (p - 1) ^ 2 := Nat.mul_le_mul_left _ (pred_sq_ge p hp3)
    _ ≤ (p ^ m) ^ 2 * (p - 1) ^ 2 := by
        apply Nat.mul_le_mul_right
        exact Nat.le_self_pow (by omega) _

lemma ordCompl_lt_of_dvd (n p : ℕ) (hn : 0 < n) (hp : Nat.Prime p) (hdvd : p ∣ n) :
    n / p ^ n.factorization p < n := by
  apply Nat.div_lt_self hn
  have hpos : 0 < n.factorization p := hp.factorization_pos_of_dvd (by omega) hdvd
  exact one_lt_pow' hp.one_lt (by omega)

lemma not_two_dvd_of_dvd_odd (n d : ℕ) (hodd : ¬ 2 ∣ n) (hdvd : d ∣ n) : ¬ 2 ∣ d := by
  intro h
  exact hodd (dvd_trans h hdvd)

lemma totient_sq_mul_of_coprime (a b : ℕ) (hcop : a.Coprime b)
    (ha : a ≤ a.totient ^ 2) (hb : b ≤ b.totient ^ 2) :
    a * b ≤ (a * b).totient ^ 2 := by
  have h₁ : (a * b).totient = a.totient * b.totient := Nat.totient_mul hcop
  rw [h₁, mul_pow]
  exact Nat.mul_le_mul ha hb

lemma odd_le_totient_sq (n : ℕ) (hn : 1 ≤ n) (hodd : ¬ 2 ∣ n) : n ≤ n.totient ^ 2 := by
  induction n using Nat.strongRec with
  | _ n ih =>
  obtain rfl | hn2 := eq_or_lt_of_le hn
  · simp [Nat.totient_one]
  · set p := n.minFac with hp_def
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hpodd : p ≠ 2 := fun heq => hodd (heq ▸ hpdvd)
    set v := n.factorization p
    set m := n / p ^ v
    have hm_lt : m < n := ordCompl_lt_of_dvd n p (by omega) hp hpdvd
    have hm_pos : 0 < m := Nat.ordCompl_pos p (by omega)
    have hm_odd : ¬ 2 ∣ m := not_two_dvd_of_dvd_odd n m hodd (Nat.ordCompl_dvd n p)
    have hn_eq : p ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hv_pos : 1 ≤ v := hp.factorization_pos_of_dvd (by omega) hpdvd
    have hcop : (p ^ v).Coprime m :=
      (Nat.coprime_pow_left_iff hv_pos p m).mpr (Nat.coprime_ordCompl hp (by omega))
    have hpv : p ^ v ≤ (p ^ v).totient ^ 2 :=
      odd_prime_pow_le_totient_sq p v hp hpodd hv_pos
    have hm_ih : m ≤ m.totient ^ 2 := ih m hm_lt hm_pos hm_odd
    calc n = p ^ v * m := hn_eq.symm
      _ ≤ (p ^ v * m).totient ^ 2 := totient_sq_mul_of_coprime _ _ hcop hpv hm_ih
      _ = n.totient ^ 2 := by rw [hn_eq]

lemma pow_two_le_two_mul_totient_sq (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
  have h₁ : (2 ^ k).totient = 2 ^ (k - 1) := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 2)] <;> cases k with
    | zero => contradiction
    | succ k => simp [mul_comm]
  rw [h₁]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  nlinarith [pow_pos (by norm_num : (0 : ℕ) < 2) m]

lemma totient_sq_lower_bound (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * n.totient ^ 2 := by
  set v := n.factorization 2 with hv_def
  set m := n / 2 ^ v with hm_def
  have hn_eq : 2 ^ v * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hn0 : n ≠ 0 := by omega
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hm_pos : 1 ≤ m := by
    by_contra h
    push Not at h
    interval_cases m
    simp at hn_eq; omega
  rcases v.eq_zero_or_pos with hv0 | hv_pos
  · rw [hv0] at hn_eq
    simp only [pow_zero, one_mul] at hn_eq
    rw [← hn_eq]
    have := odd_le_totient_sq m hm_pos hm_odd
    linarith [Nat.totient_pos.mpr (by omega : 0 < m)]
  · have h2v := pow_two_le_two_mul_totient_sq v hv_pos
    have hm_bound := odd_le_totient_sq m hm_pos hm_odd
    have hsuper := Nat.totient_super_multiplicative (2 ^ v) m
    rw [hn_eq] at hsuper
    have : n = 2 ^ v * m := hn_eq.symm
    calc n = 2 ^ v * m := this
      _ ≤ (2 * (2 ^ v).totient ^ 2) * m.totient ^ 2 := by apply Nat.mul_le_mul h2v hm_bound
      _ = 2 * ((2 ^ v).totient * m.totient) ^ 2 := by ring
      _ ≤ 2 * n.totient ^ 2 := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left hsuper 2


noncomputable def gLocal (n : ℕ) : ℕ := {m : ℕ | Nat.totient m = n}.ncard

theorem fiber_finite (n : ℕ) : {m : ℕ | Nat.totient m = n}.Finite := by
  apply (Set.finite_Iic (2 * n ^ 2)).subset
  intro m hm
  change m ≤ 2 * n ^ 2
  change Nat.totient m = n at hm
  by_cases h : m = 0
  · simp [h]
  have hb := totient_sq_lower_bound m (by omega)
  simpa [hm] using hb

/-! ## A finite-family inverse-totient inequality -/

/-- Every finite subfamily of a totient fiber has cardinality at most `gLocal n`.
The finiteness of the *full* fiber is essential because `Set.ncard` is used. -/
theorem totient_fiber_card_le_gLocal (A : Finset ℕ) (n : ℕ) :
    (A.filter (fun m => Nat.totient m = n)).card ≤ gLocal n := by
  have hsub : (↑(A.filter (fun m => Nat.totient m = n)) : Set ℕ) ⊆
      {m : ℕ | Nat.totient m = n} := by
    intro m hm
    exact (Finset.mem_filter.mp hm).2
  simpa only [Set.ncard_coe_finset, gLocal] using
    Set.ncard_le_ncard hsub (fiber_finite n)

/-- Counting a finite family by its possible totients. -/
theorem card_le_sum_gLocal (A T : Finset ℕ)
    (hmap : ∀ m ∈ A, Nat.totient m ∈ T) :
    A.card ≤ ∑ n ∈ T, gLocal n := by
  calc
    A.card = ∑ n ∈ T, (A.filter (fun m => Nat.totient m = n)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ n ∈ T, gLocal n :=
      Finset.sum_le_sum (fun n _ => totient_fiber_card_le_gLocal A n)

/-- A finite pigeonhole bound, without any assumptions on the integers in `A`. -/
theorem exists_card_le_mul_gLocal (A T : Finset ℕ) (hT : T.Nonempty)
    (hmap : ∀ m ∈ A, Nat.totient m ∈ T) :
    ∃ n ∈ T, A.card ≤ T.card * gLocal n := by
  obtain ⟨n, hn, hmax⟩ := T.exists_max_image gLocal hT
  refine ⟨n, hn, ?_⟩
  calc
    A.card ≤ ∑ t ∈ T, gLocal t := card_le_sum_gLocal A T hmap
    _ ≤ ∑ _t ∈ T, gLocal n := Finset.sum_le_sum hmax
    _ = T.card * gLocal n := by simp

/-! ## Distinct squarefree prime products and their exact totients -/

/-- The product of the elements of a finite set. -/
def primeProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

/-- The totient formula for a product of distinct primes. -/
def totientProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p - 1)

/-- Recovering a finite set of primes from its product. -/
theorem primeFactors_primeProduct (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (primeProduct S).primeFactors = S := Nat.primeFactors_prod hS

/-- Two finite sets of primes have the same product exactly when they are equal. -/
theorem primeProduct_eq_iff {S T : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ p ∈ T, Nat.Prime p) :
    primeProduct S = primeProduct T ↔ S = T := by
  constructor
  · intro h
    calc
      S = (primeProduct S).primeFactors := (primeFactors_primeProduct S hS).symm
      _ = (primeProduct T).primeFactors := congrArg Nat.primeFactors h
      _ = T := primeFactors_primeProduct T hT
  · rintro rfl
    rfl

/-- Product is injective on all subsets of a fixed finite prime set. -/
theorem primeProduct_injOn_subsets (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn primeProduct {S : Finset ℕ | S ⊆ P} := by
  intro S hS T hT h
  exact (primeProduct_eq_iff (fun p hp => hP p (hS hp))
    (fun p hp => hP p (hT hp))).mp h

/-- A product of a finite set of primes is squarefree, including the empty product. -/
theorem squarefree_primeProduct (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (primeProduct S) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree

/-- Euler's totient of a product of distinct primes is the product of `p - 1`. -/
theorem totient_primeProduct (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Nat.totient (primeProduct S) = totientProduct S := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty => simp [primeProduct, totientProduct]
  | @insert p S hp ih =>
    intro hS
    have hprime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hsub : ∀ q ∈ S, Nat.Prime q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (primeProduct S) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes hprime (hsub q hq)).mpr
      intro heq
      exact hp (heq ▸ hq)
    change Nat.totient (∏ q ∈ insert p S, q) = ∏ q ∈ insert p S, (q - 1)
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    change Nat.totient (p * primeProduct S) = (p - 1) * totientProduct S
    rw [Nat.totient_mul hcop, Nat.totient_prime hprime, ih hsub]

theorem primeProduct_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < primeProduct S :=
  Finset.prod_pos (fun p hp => (hS p hp).pos)

theorem totientProduct_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < totientProduct S := by
  rw [← totient_primeProduct S hS]
  exact Nat.totient_pos.mpr (primeProduct_pos S hS)

theorem primeProduct_le_pow (S : Finset ℕ) (X : ℕ) (hX : ∀ p ∈ S, p ≤ X) :
    primeProduct S ≤ X ^ S.card :=
  Finset.prod_le_pow_card S (fun p => p) X hX

theorem totientProduct_le_pow (S : Finset ℕ) (X : ℕ) (hX : ∀ p ∈ S, p ≤ X) :
    totientProduct S ≤ X ^ S.card :=
  Finset.prod_le_pow_card S (fun p => p - 1) X
    (fun p hp => (Nat.sub_le p 1).trans (hX p hp))

/-! ## Exact counting for `k`-subsets -/

/-- The distinct products formed from the `k`-element subsets of `P`. -/
def primeProducts (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image primeProduct

/-- The possible totients of those products when the elements of `P` are prime. -/
def totientValues (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image totientProduct

/-- There are exactly `choose |P| k` distinct prime products. -/
theorem card_primeProducts (P : Finset ℕ) (k : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (primeProducts P k).card = P.card.choose k := by
  unfold primeProducts
  calc
    ((P.powersetCard k).image primeProduct).card = (P.powersetCard k).card := by
      apply Finset.card_image_of_injOn
      intro S hS T hT h
      exact primeProduct_injOn_subsets P hP (Finset.mem_powersetCard.mp hS).1
        (Finset.mem_powersetCard.mp hT).1 h
    _ = P.card.choose k := Finset.card_powersetCard k P

/-- Every counted product is a positive squarefree integer with the stated size bound. -/
theorem mem_primeProducts_properties (P : Finset ℕ) (k X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    {m : ℕ} (hm : m ∈ primeProducts P k) :
    0 < m ∧ Squarefree m ∧ m ≤ X ^ k := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
  have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p (hsub hp)
  refine ⟨primeProduct_pos S hprime, squarefree_primeProduct S hprime, ?_⟩
  simpa only [hcard] using primeProduct_le_pow S X (fun p hp => hX p (hsub hp))

/-- The finite set of possible totients is exactly the totient image of the products. -/
theorem image_totient_primeProducts (P : Finset ℕ) (k : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (primeProducts P k).image Nat.totient = totientValues P k := by
  unfold primeProducts totientValues
  rw [Finset.image_image]
  apply Finset.image_congr
  intro S hS
  exact totient_primeProduct S (fun p hp => hP p ((Finset.mem_powersetCard.mp hS).1 hp))

/-- Equality of the restricted fibers, via the injective prime-product map. -/
theorem primeProducts_totient_fiber (P : Finset ℕ) (k n : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (primeProducts P k).filter (fun m => Nat.totient m = n) =
      ((P.powersetCard k).filter (fun S => totientProduct S = n)).image primeProduct := by
  unfold primeProducts
  rw [Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro S hS
  rw [totient_primeProduct S (fun p hp => hP p ((Finset.mem_powersetCard.mp hS).1 hp))]

/-- The number of `k`-subsets with a fixed totient equals the number of their products
with that totient: there is no overcounting. -/
theorem card_primeProducts_totient_fiber (P : Finset ℕ) (k n : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ((primeProducts P k).filter (fun m => Nat.totient m = n)).card =
      ((P.powersetCard k).filter (fun S => totientProduct S = n)).card := by
  rw [primeProducts_totient_fiber P k n hP]
  apply Finset.card_image_of_injOn
  intro S hS T hT h
  exact primeProduct_injOn_subsets P hP
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1 h

/-- Every restricted subset-fiber count is bounded by the full inverse-totient count. -/
theorem subset_totient_fiber_le_gLocal (P : Finset ℕ) (k n : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ((P.powersetCard k).filter (fun S => totientProduct S = n)).card ≤ gLocal n := by
  rw [← card_primeProducts_totient_fiber P k n hP]
  exact totient_fiber_card_le_gLocal (primeProducts P k) n

/-- Exact partition of all `k`-subsets by their totient-product value. -/
theorem choose_eq_sum_subset_totient_fibers (P : Finset ℕ) (k : ℕ) :
    P.card.choose k = ∑ n ∈ totientValues P k,
      ((P.powersetCard k).filter (fun S => totientProduct S = n)).card := by
  simpa only [totientValues, Finset.card_powersetCard] using
    Finset.card_eq_sum_card_image totientProduct (P.powersetCard k)

/-- Any occurring totient is positive and at most `X ^ k`. -/
theorem mem_totientValues_bounds (P : Finset ℕ) (k X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    {n : ℕ} (hn : n ∈ totientValues P k) :
    0 < n ∧ n ≤ X ^ k := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
  refine ⟨totientProduct_pos S (fun p hp => hP p (hsub hp)), ?_⟩
  simpa only [hcard] using totientProduct_le_pow S X (fun p hp => hX p (hsub hp))

/-! ## The inverse-totient pigeonhole bound -/

/-- A bound using the exact number of possible totient values. -/
theorem exists_choose_le_card_mul_gLocal (P : Finset ℕ) (k : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hk : k ≤ P.card) :
    ∃ n ∈ totientValues P k,
      P.card.choose k ≤ (totientValues P k).card * gLocal n := by
  have hT : (totientValues P k).Nonempty :=
    (Finset.powersetCard_nonempty.mpr hk).image totientProduct
  have hmap : ∀ m ∈ primeProducts P k, Nat.totient m ∈ totientValues P k := by
    intro m hm
    rw [← image_totient_primeProducts P k hP]
    exact Finset.mem_image_of_mem Nat.totient hm
  obtain ⟨n, hn, hcount⟩ :=
    exists_card_le_mul_gLocal (primeProducts P k) (totientValues P k) hT hmap
  rw [card_primeProducts P k hP] at hcount
  exact ⟨n, hn, hcount⟩

/-- If at most `D` totients occur among the `k`-subsets of primes at most `X`,
one occurring positive `n ≤ X ^ k` has at least `choose |P| k / D` preimages.
The multiplied form avoids division and is stronger than rounded-down division. -/
theorem exists_large_inverse_totient (P : Finset ℕ) (k X D : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hk : k ≤ P.card) (hD : (totientValues P k).card ≤ D) :
    ∃ n ∈ totientValues P k,
      0 < n ∧ n ≤ X ^ k ∧ P.card.choose k ≤ D * gLocal n := by
  obtain ⟨n, hn, hcount⟩ := exists_choose_le_card_mul_gLocal P k hP hk
  obtain ⟨hpos, hbound⟩ := mem_totientValues_bounds P k X hP hX hn
  exact ⟨n, hn, hpos, hbound, hcount.trans (Nat.mul_le_mul_right (gLocal n) hD)⟩

/-- Natural-division version of `exists_large_inverse_totient`. -/
theorem exists_large_inverse_totient_div (P : Finset ℕ) (k X D : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hk : k ≤ P.card) (hD : (totientValues P k).card ≤ D) :
    ∃ n ∈ totientValues P k,
      0 < n ∧ n ≤ X ^ k ∧ P.card.choose k / D ≤ gLocal n := by
  obtain ⟨n, hn, hpos, hbound, hcount⟩ := exists_large_inverse_totient P k X D hP hX hk hD
  exact ⟨n, hn, hpos, hbound, Nat.div_le_of_le_mul hcount⟩

/-! ## Axiom audit -/


end Erdos821Finite
