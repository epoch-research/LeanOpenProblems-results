import Submission.Common

/-!
# Choosing a prime for every row

Chebyshev's lower bound gives a large pool of primes above the word length.
For the finite union of the rows occurring in the words, we count *all* functions
into this pool. Thus choices at distinct rows are independent, but need not be
distinct primes. A witness consists of a word, a height, and `n^7` distinct rows.
-/

namespace E138
open Finset

/-- A dyadic specialization of Chebyshev's lower bound. The numerical condition
pays for both the logarithmic denominator and the subtracted logarithm. -/
private theorem le_pi_two_pow {j L : ℕ} (hj : 0 < j)
    (h : L * j + (j + 1) ≤ 2 ^ j) : L ≤ Nat.primeCounting (2 ^ j) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hlog : Real.log ((2 : ℝ) ^ j + 1) ≤ ((j : ℝ) + 1) * Real.log 2 := calc
    _ ≤ Real.log ((2 : ℝ) ^ (j + 1)) := by
      apply Real.log_le_log (by positivity)
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    _ = _ := by rw [Real.log_pow]; push_cast; rfl
  have hπ := Chebyshev.pi_ge (2 ^ j)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hπ
  have h' : (L : ℝ) * j + (j + 1) ≤ (2 : ℝ) ^ j := by exact_mod_cast h
  suffices (L : ℝ) ≤ (Nat.primeCounting (2 ^ j) : ℝ) by exact_mod_cast this
  refine le_trans ((le_div_iff₀ (mul_pos hj' hl)).2 ?_) hπ
  nlinarith only [mul_le_mul_of_nonneg_right h' hl.le, hlog]

private theorem poly_le_two_pow_fifth {n j : ℕ} (hn : 64 ≤ n) (hj : j ≤ 31) :
    n ^ j ≤ 2 ^ (n ^ 5) := by
  have h₄ : 31 ≤ n ^ 4 := (by norm_num : 31 ≤ 64 ^ 4).trans (Nat.pow_le_pow_left hn _)
  calc
    n ^ j ≤ (2 ^ n) ^ j := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * j) := (pow_mul ..).symm
    _ ≤ 2 ^ (n * n ^ 4) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hj.trans h₄))
    _ = _ := by rw [← pow_succ']

/-- At least `2^(2*n^5)` primes in the required interval. -/
theorem prime_pool_of_ge {n : ℕ} (hn : 64 ≤ n) :
    ∃ P : Finset ℕ, 2 ^ (2 * n ^ 5) ≤ P.card ∧
      ∀ p ∈ P, Nat.Prime p ∧ n ^ 20 < p ∧ p ≤ 2 ^ (4 * n ^ 5) := by
  let d := n ^ 5
  let s := 2 ^ (2 * d)
  have hd : 4 ≤ d := (by norm_num : 4 ≤ 64 ^ 5).trans (Nat.pow_le_pow_left hn _)
  have hs : 8 * d + 1 ≤ s := calc
    _ ≤ 2 * d ^ 2 + 1 := by nlinarith only [Nat.mul_le_mul_right d hd]
    _ ≤ _ := Nat.two_mul_sq_add_one_le_two_pow_two_mul d
  have hπ : 2 * s ≤ Nat.primeCounting (2 ^ (4 * d)) := by
    apply le_pi_two_pow (by omega)
    calc
      2 * s * (4 * d) + (4 * d + 1) ≤ (8 * d + 1) * s := by
        nlinarith only [show 4 * d + 1 ≤ s by omega]
      _ ≤ s * s := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (4 * d) := by dsimp only [s]; rw [← pow_add]; congr 1; omega
  have hsmall : (Nat.primesLE (n ^ 20)).card ≤ n ^ 20 := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact (card_filter_le _ _).trans (by simp)
  have hk : n ^ 20 ≤ s := (poly_le_two_pow_fifth hn (by decide : 20 ≤ 31)).trans
    (Nat.pow_le_pow_right (by decide) (show d ≤ 2 * d by omega))
  refine ⟨Nat.primesLE (2 ^ (4 * d)) \ Nat.primesLE (n ^ 20), ?_, ?_⟩
  · have hcard := card_le_card_sdiff_add_card (s := Nat.primesLE (2 ^ (4 * d)))
        (t := Nat.primesLE (n ^ 20))
    rw [Nat.primesLE_card_eq_primeCounting] at hcard
    change s ≤ _
    omega
  · intro p hp
    obtain ⟨hpX, hpk⟩ := mem_sdiff.mp hp
    obtain ⟨hX, hprime⟩ := Nat.mem_primesLE.mp hpX
    exact ⟨hprime, lt_of_not_ge fun h => hpk (Nat.mem_primesLE.mpr ⟨h, hprime⟩), hX⟩

/-- Each prime factor contributes a factor of at least two to a product dividing `H`. -/
private theorem card_primeFactors_le {H m : ℕ} (hH : 0 < H) (hm : H ≤ 2 ^ m) :
    H.primeFactors.card ≤ m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ H.primeFactors.card = ∏ _p ∈ H.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ H.primeFactors, p := prod_le_prod' fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ H := Nat.le_of_dvd hH (Nat.prod_primeFactors_dvd H)
    _ ≤ _ := hm

/-- The union over words and heights costs at most `2^(2*n^11)`. The choice of
`n^7` rows, together with a divisor at each of them, costs at most `(2^(n^5))^(n^7)`. -/
private theorem prime_selection_budget {n A R M : ℕ} (hn : 64 ≤ n)
    (hA : A ≤ 2 ^ (n ^ 11)) (hR : R ≤ 2 ^ (n ^ 11)) (hM : 2 ^ (2 * n ^ 5) ≤ M) :
    A * R * (n ^ 20 * n ^ 11) ^ (n ^ 7) < M ^ (n ^ 7) := by
  have hprod : n ^ 20 * n ^ 11 ≤ 2 ^ (n ^ 5) := by
    rw [← pow_add]; exact poly_le_two_pow_fifth hn (by decide)
  have he : n ^ 11 + n ^ 11 < n ^ 5 * n ^ 7 := calc
    _ = 2 * n ^ 11 := by ring
    _ < n * n ^ 11 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = _ := by ring
  calc
    _ ≤ (2 ^ (n ^ 11) * 2 ^ (n ^ 11)) * (2 ^ (n ^ 5)) ^ (n ^ 7) :=
      Nat.mul_le_mul (Nat.mul_le_mul hA hR) (Nat.pow_le_pow_left hprod _)
    _ = 2 ^ ((n ^ 11 + n ^ 11) + n ^ 5 * n ^ 7) := by rw [← pow_add, ← pow_mul, ← pow_add]
    _ < 2 ^ ((2 * n ^ 5) * n ^ 7) := Nat.pow_lt_pow_right (by decide) (by nlinarith only [he])
    _ = (2 ^ (2 * n ^ 5)) ^ (n ^ 7) := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left hM _

/-- Fixing the set `s` of distinct rows, count all assignments whose values on
`s` are in `B` and whose other values are in `P`. Multiply by `|P|^|s|` to
keep the estimate in natural numbers, without any probability division. -/
private theorem cylinder_card_mul {Z : Type*} [DecidableEq Z] (S s : Finset Z)
    (P B : Finset ℕ) (hs : s ⊆ S) :
    (S.pi fun z => if z ∈ s then B else P).card * P.card ^ s.card =
      B.card ^ s.card * P.card ^ S.card := by
  rw [card_pi]
  simp_rw [apply_ite Finset.card]
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hs, filter_notMem_eq_sdiff]
  simp only [prod_const]
  rw [mul_assoc, ← pow_add, card_sdiff_add_card_eq_card hs]

/-- A union bound with a common scaling factor. -/
private theorem card_biUnion_mul_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) {a b : ℕ} (h : ∀ x ∈ s, (f x).card * a ≤ b) :
    (s.biUnion f).card * a ≤ s.card * b := by
  calc
    _ ≤ (∑ x ∈ s, (f x).card) * a := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ x ∈ s, (f x).card * a := sum_mul ..
    _ ≤ _ := by simpa using sum_le_card_nsmul s _ b h

/-- Simultaneous avoidance on a family of finite row sets. For each index and
height, a failure has a witness in `(rows w).powersetCard u`, of cardinality
at most `k^u`. No enumeration of arbitrary subsets of the `k` rows is used. -/
private theorem exists_few_prime_hits {ι Z : Type*} {k m u : ℕ} (W : Finset ι)
    (rows : ι → Finset Z) (I P : Finset ℕ) (B : ℕ → Finset ℕ) (hP : P.Nonempty)
    (hrows : ∀ w ∈ W, (rows w).card ≤ k) (hB : ∀ H ∈ I, (B H).card ≤ m)
    (hbudget : W.card * I.card * (k * m) ^ u < P.card ^ u) :
    ∃ ell : Z → ℕ, (∀ z, ell z ∈ P) ∧
      ∀ w ∈ W, ∀ H ∈ I, ((rows w).filter fun z => ell z ∈ B H).card < u := by
  classical
  let S := W.biUnion rows
  let E (H : ℕ) (s : Finset Z) := S.pi fun z => if z ∈ s then B H else P
  let E₁ (w : ι) (H : ℕ) := ((rows w).powersetCard u).biUnion (E H)
  let E₂ (w : ι) := I.biUnion (E₁ w)
  let bad := W.biUnion E₂
  let all := S.pi fun _ => P
  have hall : all.card = P.card ^ S.card := by simp [all, card_pi]
  have h₁ (w : ι) (hw : w ∈ W) (H : ℕ) (hH : H ∈ I) :
      (E₁ w H).card * P.card ^ u ≤ k ^ u * (m ^ u * P.card ^ S.card) := calc
    _ ≤ ((rows w).powersetCard u).card * (m ^ u * P.card ^ S.card) := by
      apply card_biUnion_mul_le
      intro s hs
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
      have hsS : s ⊆ S := hsub.trans (subset_biUnion_of_mem rows hw)
      calc
        (E H s).card * P.card ^ u = (B H).card ^ u * P.card ^ S.card := by
          rw [← hc]
          exact cylinder_card_mul S s P (B H) hsS
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hB H hH) _)
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hrows w hw) _)
  have hbad : bad.card * P.card ^ u ≤ W.card * (I.card * (k ^ u * (m ^ u * P.card ^ S.card))) :=
    card_biUnion_mul_le W E₂ fun w hw => card_biUnion_mul_le I (E₁ w) (h₁ w hw)
  have hlt : bad.card < all.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := P.card ^ u)
    calc
      _ ≤ _ := hbad
      _ = (W.card * I.card * (k * m) ^ u) * P.card ^ S.card := by rw [mul_pow]; ring
      _ < P.card ^ u * P.card ^ S.card :=
        Nat.mul_lt_mul_of_pos_right hbudget (pow_pos (card_pos.mpr hP) _)
      _ = _ := by rw [hall, mul_comm]
  obtain ⟨f, hf, hf'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, hp⟩ := hP
  let ell (z : Z) := if h : z ∈ S then f z h else p
  have hon (z : Z) (hz : z ∈ S) : ell z = f z hz := by simp [ell, hz]
  refine ⟨ell, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ S
    · rw [hon _ hz]; exact mem_pi.mp hf z hz
    · simpa [ell, hz] using hp
  · intro w hw H hH
    by_contra! hu
    obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq hu
    have hsr : s ⊆ rows w := hsub.trans (filter_subset ..)
    have hmem : f ∈ E H s := by
      apply mem_pi.mpr
      intro z hz
      by_cases hzs : z ∈ s
      · simp only [hzs, if_true]
        rw [← hon z hz]
        exact (mem_filter.mp (hsub hzs)).2
      · simp only [hzs, if_false]
        exact mem_pi.mp hf z hz
    exact hf' (mem_biUnion.mpr ⟨w, hw, mem_biUnion.mpr ⟨H, hH,
      mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨hsr, hcard⟩, hmem⟩⟩⟩)

/-- Restricted to light rows in `D`, the total number of positions is at most
`|D| * T`, by summing fiber sizes. -/
private theorem light_count_le {k T : ℕ} {Z : Type*} (w : Fin k → Z) (D : Finset Z) :
    ct (fun t => freq w (w t) < T ∧ w t ∈ D) ≤ D.card * T := by
  classical
  let L := D.filter fun z => freq w z < T
  calc
    _ ≤ ct (fun t => w t ∈ L) := ct_mono fun _ h => mem_filter.mpr ⟨h.2, h.1⟩
    _ = (univ.filter fun t => w t ∈ L).card := by unfold ct; congr 1; ext; simp
    _ = ∑ z ∈ L, freq w z := by rw [← sum_card_fiberwise_eq_card_filter univ L w]; rfl
    _ ≤ L.card * T := by
      apply (sum_le_card_nsmul L (freq w) T _ : _ ≤ _)
      exact fun z hz => (mem_filter.mp hz).2.le
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- With `n ≥ 64`, one assignment of primes works simultaneously for all words
and heights. The row type need not be finite. -/
theorem exists_prime_select_of_ge {n R : ℕ} (hn : 64 ≤ n) {Z : Type*}
    (W : Finset (Fin (n ^ 20) → Z)) (hW : W.card ≤ 2 ^ (n ^ 11)) (hR : R ≤ 2 ^ (n ^ 11)) :
    ∃ ell : Z → ℕ,
      (∀ z, Nat.Prime (ell z) ∧ n ^ 20 < ell z ∧ ell z ≤ 2 ^ (4 * n ^ 5)) ∧
      ∀ w ∈ W, ∀ H ∈ Icc 1 R,
        64 * ct (fun t => freq w (w t) < n ^ 12 ∧ ell (w t) ∣ H) ≤ n ^ 20 := by
  classical
  obtain ⟨P, hM, hp⟩ := prime_pool_of_ge hn
  have hP : P.Nonempty := card_pos.mp ((pow_pos (by decide) _).trans_le hM)
  let rows (w : Fin (n ^ 20) → Z) := univ.image w
  have hrows (w : Fin (n ^ 20) → Z) (_ : w ∈ W) : (rows w).card ≤ n ^ 20 := by
    simpa [rows] using card_image_le (f := w) (s := univ)
  have hB (H : ℕ) (hH : H ∈ Icc 1 R) : H.primeFactors.card ≤ n ^ 11 :=
    card_primeFactors_le (mem_Icc.mp hH).1 ((mem_Icc.mp hH).2.trans hR)
  have hb : W.card * (Icc 1 R).card * (n ^ 20 * n ^ 11) ^ (n ^ 7) < P.card ^ (n ^ 7) := by
    simpa using prime_selection_budget hn hW hR hM
  obtain ⟨ell, hell, hfew⟩ := exists_few_prime_hits W rows (Icc 1 R) P Nat.primeFactors
    hP hrows hB hb
  refine ⟨ell, fun z => hp _ (hell z), ?_⟩
  intro w hw H hH
  let D := (rows w).filter fun z => ell z ∈ H.primeFactors
  have hcount : ct (fun t => freq w (w t) < n ^ 12 ∧ ell (w t) ∣ H) ≤ D.card * n ^ 12 := by
    refine (ct_mono (Q := fun t => freq w (w t) < n ^ 12 ∧ w t ∈ D) ?_).trans (light_count_le w D)
    intro t ht
    refine ⟨ht.1, mem_filter.mpr ⟨mem_image_of_mem w (mem_univ t), ?_⟩⟩
    exact (hp _ (hell _)).1.mem_primeFactors ht.2 (Nat.ne_of_gt (mem_Icc.mp hH).1)
  have hD : D.card < n ^ 7 := hfew w hw H hH
  calc
    _ ≤ 64 * (D.card * n ^ 12) := Nat.mul_le_mul_left _ hcount
    _ ≤ 64 * (n ^ 7 * n ^ 12) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD.le)
    _ ≤ n * (n ^ 7 * n ^ 12) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

universe u

/-- The threshold for prime selection is uniform in the row type, the word
family, and the upper limit on the heights. -/
theorem eventually_exists_prime_select : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (Z : Type u) (W : Finset (Fin (n ^ 20) → Z)) (R : ℕ),
      W.card ≤ 2 ^ (n ^ 11) → R ≤ 2 ^ (n ^ 11) →
        ∃ ell : Z → ℕ,
          (∀ z, Nat.Prime (ell z) ∧ n ^ 20 < ell z ∧ ell z ≤ 2 ^ (4 * n ^ 5)) ∧
          ∀ w ∈ W, ∀ H ∈ Icc 1 R,
            64 * ct (fun t => freq w (w t) < n ^ 12 ∧ ell (w t) ∣ H) ≤ n ^ 20 := by
  filter_upwards [Filter.eventually_ge_atTop (64 : ℕ)] with n hn
  intro Z W R hW hR
  exact exists_prime_select_of_ge hn W hW hR

end E138
