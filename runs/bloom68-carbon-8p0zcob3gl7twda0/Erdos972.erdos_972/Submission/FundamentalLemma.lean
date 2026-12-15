import FormalConjecturesUtil

/-!
# Fundamental Lemma of Sieve Theory and Mertens' Estimates

This file establishes:
1. The alternating binomial identity and Brun's pure sieve upper/lower bounds on `S.powerset`
   for any finite set of primes `S`.
2. The 4-line pointwise telescoping inequality for products of block indicators.
3. The elementary symmetric polynomial bound `∑_{|T| = k} ∏_{p ∈ T} f(p) ≤ (∑_{p ∈ S} f(p))^k / k!`.
4. Mertens' first theorem `∑_{m ≤ t} Λ(m)/m = log t + O(1)` and prime reciprocal / Euler product
   bounds.
-/

open scoped BigOperators ArithmeticFunction

namespace Erdos972

/- ### Part 1: Alternating binomial identity and Brun's pure sieve -/

/-- Pascal telescoping identity: for `1 ≤ s`,
`∑_{j = 0}^k (-1)^j * s.choose j = (-1)^k * (s - 1).choose k`. -/
lemma sum_alternating_choose {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (s.choose j : ℝ)) =
      (-1 : ℝ) ^ k * ((s - 1).choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hs_eq : (s - 1) + 1 = s := Nat.sub_add_cancel hs
    have hchoose : s.choose (k + 1) = (s - 1).choose k + (s - 1).choose (k + 1) := by
      conv_lhs => rw [← hs_eq]
      exact Nat.choose_succ_succ (s - 1) k
    push_cast [hchoose]
    ring

/-- For a finite set of primes `S`, `(∏ p ∈ S, p) ∣ n` iff every `p ∈ S` divides `n`. -/
lemma prod_primes_dvd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  classical
  refine ⟨fun hdvd p hp ↦ dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd, ?_⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hqT ih =>
    intro hall
    rw [Finset.prod_insert hqT]
    have hq_prime : Nat.Prime q := hS q (Finset.mem_insert_self q T)
    have hT_primes : ∀ p ∈ T, Nat.Prime p := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact (hq_prime.coprime_iff_not_dvd).mpr fun hqp ↦
        hqT ((Nat.prime_dvd_prime_iff_eq hq_prime (hT_primes p hp)).mp hqp ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hall q (Finset.mem_insert_self q T))
      (ih hT_primes fun p hp ↦ hall p (Finset.mem_insert_of_mem hp))

/-- Truncated inclusion-exclusion sieve weight over subsets of `S` of size at most `k`. -/
def brunSum (S : Finset ℕ) (k : ℕ) (n : ℕ) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ k),
    if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0

/-- Evaluation of `brunSum S k n` in terms of `Sn = S.filter (· ∣ n)`. -/
lemma brunSum_eq_sum_choose {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (k n : ℕ) :
    brunSum S k n =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((S.filter (fun p ↦ p ∣ n)).card.choose j : ℝ) := by
  classical
  set Sn : Finset ℕ := S.filter (fun p ↦ p ∣ n)
  have hiff : ∀ T ∈ S.powerset, ((∏ p ∈ T, p) ∣ n ↔ T ∈ Sn.powerset) := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    rw [prod_primes_dvd_iff (fun p hp ↦ hS p (hTS hp)), Finset.mem_powerset]
    constructor
    · intro hdvd p hp
      exact Finset.mem_filter.mpr ⟨hTS hp, hdvd p hp⟩
    · intro hsub p hp
      exact (Finset.mem_filter.mp (hsub hp)).2
  unfold brunSum
  have hsub_eq :
      (∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ k),
        if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0) =
      ∑ T ∈ Sn.powerset.filter (fun T ↦ T.card ≤ k), (-1 : ℝ) ^ T.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hTS, hcard⟩, hdvd⟩
      exact ⟨(Finset.mem_powerset.mp ((hiff T (Finset.mem_powerset.mpr hTS)).mp hdvd)), hcard⟩
    · rintro ⟨hTSn, hcard⟩
      have hTS : T ⊆ S := fun p hp ↦ (Finset.mem_filter.mp (hTSn hp)).1
      exact ⟨⟨hTS, hcard⟩, (hiff T (Finset.mem_powerset.mpr hTS)).mpr (Finset.mem_powerset.mpr hTSn)⟩
  rw [hsub_eq]
  have hpart : Sn.powerset.filter (fun T ↦ T.card ≤ k) =
      (Finset.range (k + 1)).biUnion (fun j ↦ Sn.powersetCard j) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hsub, hle⟩
      exact ⟨T.card, hle, hsub, rfl⟩
    · rintro ⟨j, hj, hsub, rfl⟩
      exact ⟨hsub, hj⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (∑ T ∈ Sn.powersetCard j, (-1 : ℝ) ^ T.card)
        = ∑ _T ∈ Sn.powersetCard j, (-1 : ℝ) ^ j := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [(Finset.mem_powersetCard.mp hT).2]
      _ = (Sn.powersetCard j).card * (-1 : ℝ) ^ j := by simp
      _ = (-1 : ℝ) ^ j * (Sn.card.choose j : ℝ) := by
          rw [Finset.card_powersetCard, mul_comm]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun T hTi hTj ↦
      hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

/-- When no prime in `S` divides `n`, `brunSum S k n = 1` for every `k`. -/
lemma brunSum_eq_one_of_forall_not_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (k : ℕ) {n : ℕ} (hn : ∀ p ∈ S, ¬ p ∣ n) :
    brunSum S k n = 1 := by
  rw [brunSum_eq_sum_choose hS k n]
  have hemp : S.filter (fun p ↦ p ∣ n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact hn
  rw [hemp, Finset.card_empty, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨m, rfl⟩
    simp
  · simp

/-- Brun's pure upper bound (`k = 2 * r` even) and lower bound (`k = 2 * r + 1` odd). -/
lemma brunSum_even_ge_indicator {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (r n : ℕ) :
    (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) ≤ brunSum S (2 * r) n := by
  by_cases hn : ∀ p ∈ S, ¬ p ∣ n
  · rw [if_pos hn, brunSum_eq_one_of_forall_not_dvd hS (2 * r) hn]
  · rw [if_neg hn, brunSum_eq_sum_choose hS (2 * r) n]
    push Not at hn
    obtain ⟨p, hpS, hpn⟩ := hn
    have hcard_pos : 1 ≤ (S.filter (fun q ↦ q ∣ n)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpn⟩⟩
    rw [sum_alternating_choose hcard_pos (2 * r)]
    have heven : (-1 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven, one_mul]
    positivity

lemma brunSum_odd_le_indicator {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (r n : ℕ) :
    brunSum S (2 * r + 1) n ≤ (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) := by
  by_cases hn : ∀ p ∈ S, ¬ p ∣ n
  · rw [if_pos hn, brunSum_eq_one_of_forall_not_dvd hS (2 * r + 1) hn]
  · rw [if_neg hn, brunSum_eq_sum_choose hS (2 * r + 1) n]
    push Not at hn
    obtain ⟨p, hpS, hpn⟩ := hn
    have hcard_pos : 1 ≤ (S.filter (fun q ↦ q ∣ n)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpn⟩⟩
    rw [sum_alternating_choose hcard_pos (2 * r + 1)]
    have hodd : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd]
    have hnn : (0 : ℝ) ≤ (((S.filter (fun q ↦ q ∣ n)).card - 1).choose (2 * r + 1) : ℝ) :=
      Nat.cast_nonneg _
    linarith

/-- Difference between consecutive even and odd Brun sums (`2 * r + 2` vs `2 * r + 1`). -/
lemma brunSum_even_sub_odd {S : Finset ℕ} (r n : ℕ) :
    brunSum S (2 * r + 2) n - brunSum S (2 * r + 1) n =
      ∑ T ∈ S.powersetCard (2 * r + 2), if (∏ p ∈ T, p) ∣ n then (1 : ℝ) else 0 := by
  classical
  unfold brunSum
  have hsplit : S.powerset.filter (fun T ↦ T.card ≤ 2 * r + 2) =
      (S.powerset.filter (fun T ↦ T.card ≤ 2 * r + 1)) ∪ S.powersetCard (2 * r + 2) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTS, hle⟩
      by_cases h : T.card ≤ 2 * r + 1
      · exact Or.inl ⟨hTS, h⟩
      · exact Or.inr ⟨hTS, by omega⟩
    · rintro (⟨hTS, h⟩ | ⟨hTS, h⟩) <;> exact ⟨hTS, by omega⟩
  have hdisj : Disjoint (S.powerset.filter (fun T ↦ T.card ≤ 2 * r + 1))
      (S.powersetCard (2 * r + 2)) := by
    refine Finset.disjoint_left.mpr fun T h1 h2 ↦ ?_
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [(Finset.mem_powersetCard.mp hT).2]
  have heven : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
    rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]
    norm_num
  rw [heven]

/- ### Part 2: The 4-line pointwise telescoping block inequality -/

/-- **Pointwise Fundamental Lemma Block Inequality**:
If `x j ∈ {0, 1}`, `xMinus j ≤ x j ≤ xPlus j`, and `x j = 1 → xPlus j = 1` for all `j ∈ J`, then
`∏ j ∈ J, x j ≤ ∏ j ∈ J, xPlus j` and
`∏ j ∈ J, xPlus j - ∏ j ∈ J, x j ≤ ∑ r ∈ J, (xPlus r - xMinus r) * ∏ j ∈ J.erase r, xPlus j`. -/
theorem prod_block_sieve_bounds {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (x xPlus xMinus : ι → ℝ)
    (hx : ∀ j ∈ J, x j = 0 ∨ x j = 1)
    (hlo : ∀ j ∈ J, xMinus j ≤ x j)
    (hhi : ∀ j ∈ J, x j ≤ xPlus j)
    (hone : ∀ j ∈ J, x j = 1 → xPlus j = 1) :
    (∏ j ∈ J, x j) ≤ (∏ j ∈ J, xPlus j) ∧
      (∏ j ∈ J, xPlus j) - (∏ j ∈ J, x j) ≤
        ∑ r ∈ J, (xPlus r - xMinus r) * ∏ j ∈ J.erase r, xPlus j := by
  have hx0 : ∀ j ∈ J, 0 ≤ x j := by
    intro j hj
    rcases hx j hj with h0 | h1 <;> linarith
  have hxP0 : ∀ j ∈ J, 0 ≤ xPlus j := fun j hj ↦ (hx0 j hj).trans (hhi j hj)
  refine ⟨Finset.prod_le_prod hx0 hhi, ?_⟩
  by_cases hall : ∀ j ∈ J, x j = 1
  · have hp1 : (∏ j ∈ J, x j) = 1 := Finset.prod_eq_one hall
    have hp2 : (∏ j ∈ J, xPlus j) = 1 := Finset.prod_eq_one fun j hj ↦ hone j hj (hall j hj)
    rw [hp1, hp2, sub_self]
    refine Finset.sum_nonneg fun r hr ↦ mul_nonneg ?_ ?_
    · linarith [hlo r hr, hhi r hr]
    · exact Finset.prod_nonneg fun j hj ↦ hxP0 j (Finset.mem_of_mem_erase hj)
  · push Not at hall
    obtain ⟨r₀, hr₀J, hr₀_ne1⟩ := hall
    have hr₀0 : x r₀ = 0 := (hx r₀ hr₀J).resolve_right hr₀_ne1
    have hp0 : (∏ j ∈ J, x j) = 0 := Finset.prod_eq_zero hr₀J hr₀0
    rw [hp0, sub_zero, ← Finset.mul_prod_erase J xPlus hr₀J]
    have hsub_le : xPlus r₀ ≤ xPlus r₀ - xMinus r₀ := by linarith [hlo r₀ hr₀J]
    have hprod_nn : 0 ≤ ∏ j ∈ J.erase r₀, xPlus j :=
      Finset.prod_nonneg fun j hj ↦ hxP0 j (Finset.mem_of_mem_erase hj)
    calc
      xPlus r₀ * (∏ j ∈ J.erase r₀, xPlus j)
        ≤ (xPlus r₀ - xMinus r₀) * (∏ j ∈ J.erase r₀, xPlus j) :=
          mul_le_mul_of_nonneg_right hsub_le hprod_nn
      _ ≤ ∑ r ∈ J, (xPlus r - xMinus r) * ∏ j ∈ J.erase r, xPlus j := by
          refine Finset.single_le_sum
            (f := fun r ↦ (xPlus r - xMinus r) * ∏ j ∈ J.erase r, xPlus j)
            (fun r hr ↦ mul_nonneg ?_ ?_) hr₀J
          · linarith [hlo r hr, hhi r hr]
          · exact Finset.prod_nonneg fun j hj ↦ hxP0 j (Finset.mem_of_mem_erase hj)

/- ### Part 3: Elementary symmetric polynomial & Euler product bounds -/

/-- Exact subset expansion of `∏ p ∈ S, (1 - f p)`. -/
lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    (∏ p ∈ S, (1 - f p)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · have himg :
          (∑ T ∈ S.powerset.image (insert a), (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) =
            ∑ T ∈ S.powerset, (-1 : ℝ) ^ (T.card + 1) * (f a * ∏ p ∈ T, f p) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have haT : a ∉ T := fun hmem ↦ ha (Finset.mem_powerset.mp hT hmem)
          rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hT₁ hmem)
          have ha₂ : a ∉ T₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hT₂ hmem)
          have h1 := congr_arg (fun U ↦ U.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
      rw [himg]
      calc
        (1 - f a) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p
          = (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) +
              (-f a) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p := by ring
        _ = (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) +
              ∑ T ∈ S.powerset, (-f a) * ((-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) := by
            rw [Finset.mul_sum]
        _ = (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, f p) +
              ∑ T ∈ S.powerset, (-1 : ℝ) ^ (T.card + 1) * (f a * ∏ p ∈ T, f p) := by
            congr 1
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [pow_succ]
            ring
    · refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
      rcases Finset.mem_image.mp hT₂ with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a U))

/-- Elementary symmetric polynomial upper bound: for `f ≥ 0`,
`k! * ∑_{T ∈ S.powersetCard k} ∏_{p ∈ T} f p ≤ (∑_{p ∈ S} f p) ^ k`. -/
lemma factorial_mul_sum_powersetCard_le {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p) (k : ℕ) :
    (Nat.factorial k : ℝ) * (∑ T ∈ S.powersetCard k, ∏ p ∈ T, f p) ≤
      (∑ p ∈ S, f p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        ((k + 1 : ℕ) : ℝ) * (∑ T ∈ S.powersetCard (k + 1), ∏ p ∈ T, f p) ≤
          (∑ T' ∈ S.powersetCard k, ∏ p ∈ T', f p) * (∑ p ∈ S, f p) := by
      calc
        ((k + 1 : ℕ) : ℝ) * (∑ T ∈ S.powersetCard (k + 1), ∏ p ∈ T, f p)
          = ∑ T ∈ S.powersetCard (k + 1), ((k + 1 : ℕ) : ℝ) * ∏ p ∈ T, f p := by
            rw [Finset.mul_sum]
        _ = ∑ T ∈ S.powersetCard (k + 1), ∑ q ∈ T, f q * ∏ p ∈ T.erase q, f p := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
            have heq : ∀ q ∈ T, f q * (∏ p ∈ T.erase q, f p) = ∏ p ∈ T, f p :=
              fun q hq ↦ Finset.mul_prod_erase T f hq
            rw [Finset.sum_congr rfl heq, Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ∑ q ∈ S, ∑ T ∈ (S.powersetCard (k + 1)).filter (fun T ↦ q ∈ T),
              f q * ∏ p ∈ T.erase q, f p := by
            rw [Finset.sum_sigma']
            symm
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun ⟨q, T⟩ _ ↦ ⟨T, q⟩) ?_ ?_ ?_ ?_
            · rintro ⟨q, T⟩ hmem
              simp only [Finset.mem_sigma, Finset.mem_filter] at hmem ⊢
              exact ⟨hmem.2.1, hmem.2.2⟩
            · rintro ⟨q₁, T₁⟩ _ ⟨q₂, T₂⟩ _ h
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              rcases h with ⟨rfl, rfl⟩
              rfl
            · rintro ⟨T, q⟩ hmem
              simp only [Finset.mem_sigma, Finset.mem_filter] at hmem ⊢
              exact ⟨⟨q, T⟩, ⟨(Finset.mem_powersetCard.mp hmem.1).1 hmem.2, hmem.1, hmem.2⟩, rfl⟩
            · rintro ⟨q, T⟩ _
              rfl
        _ ≤ ∑ q ∈ S, ∑ T' ∈ S.powersetCard k, f q * ∏ p ∈ T', f p := by
            refine Finset.sum_le_sum fun q hqS ↦ ?_
            have hsub :
                (∑ T ∈ (S.powersetCard (k + 1)).filter (fun T ↦ q ∈ T),
                  f q * ∏ p ∈ T.erase q, f p) =
                ∑ T' ∈ (S.erase q).powersetCard k, f q * ∏ p ∈ T', f p := by
              refine Finset.sum_bij (fun T _ ↦ T.erase q) ?_ ?_ ?_ ?_
              · intro T hT
                obtain ⟨hTc, hqT⟩ := Finset.mem_filter.mp hT
                obtain ⟨hTS, hcard⟩ := Finset.mem_powersetCard.mp hTc
                refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
                · intro x hx
                  exact Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp hx).1, hTS (Finset.mem_of_mem_erase hx)⟩
                · rw [Finset.card_erase_of_mem hqT, hcard]
                  omega
              · intro T₁ hT₁ T₂ hT₂ heq
                have hq₁ := (Finset.mem_filter.mp hT₁).2
                have hq₂ := (Finset.mem_filter.mp hT₂).2
                rw [← Finset.insert_erase hq₁, ← Finset.insert_erase hq₂, heq]
              · intro T' hT'
                obtain ⟨hT'S, hcard'⟩ := Finset.mem_powersetCard.mp hT'
                have hqT' : q ∉ T' := fun h ↦ (Finset.mem_erase.mp (hT'S h)).1 rfl
                refine ⟨insert q T', ?_, Finset.erase_insert hqT'⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
                  Finset.mem_insert_self q T'⟩
                · intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact hqS
                  · exact Finset.mem_of_mem_erase (hT'S hx')
                · rw [Finset.card_insert_of_notMem hqT', hcard']
              · intro _ _
                rfl
            rw [hsub]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun T' hT' _ ↦ ?_
            · intro T' hT'
              obtain ⟨hsub', hcard'⟩ := Finset.mem_powersetCard.mp hT'
              exact Finset.mem_powersetCard.mpr
                ⟨fun x hx ↦ Finset.mem_of_mem_erase (hsub' hx), hcard'⟩
            · exact mul_nonneg (hf q hqS)
                (Finset.prod_nonneg fun p hp ↦ hf p ((Finset.mem_powersetCard.mp hT').1 hp))
        _ = (∑ T' ∈ S.powersetCard k, ∏ p ∈ T', f p) * (∑ p ∈ S, f p) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun T' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    have hfac : (Nat.factorial (k + 1) : ℝ) = (Nat.factorial k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk_nn : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have hsum_nn : 0 ≤ ∑ p ∈ S, f p := Finset.sum_nonneg hf
    calc
      (Nat.factorial (k + 1) : ℝ) * (∑ T ∈ S.powersetCard (k + 1), ∏ p ∈ T, f p)
        = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ p ∈ T, f p) := by
          rw [hfac, mul_assoc]
      _ ≤ (Nat.factorial k : ℝ) * ((∑ T' ∈ S.powersetCard k, ∏ p ∈ T', f p) * (∑ p ∈ S, f p)) :=
          mul_le_mul_of_nonneg_left hstep hk_nn
      _ = ((Nat.factorial k : ℝ) * ∑ T' ∈ S.powersetCard k, ∏ p ∈ T', f p) * (∑ p ∈ S, f p) := by
          ring
      _ ≤ ((∑ p ∈ S, f p) ^ k) * (∑ p ∈ S, f p) :=
          mul_le_mul_of_nonneg_right ih hsum_nn
      _ = (∑ p ∈ S, f p) ^ (k + 1) := by rw [pow_succ]

/- ### Part 4: Mertens' first estimate `∑_{m ≤ t} Λ(m)/m = log t + O(1)` -/

/-- Partial sum `∑_{m = 1}^t Λ(m) / m`. -/
noncomputable def mertensPartialSum (t : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 t, (Λ m) / (m : ℝ)

private noncomputable def mertensFractErr (t : ℕ) : ℝ :=
  (1 / (t : ℝ)) * ∑ m ∈ Finset.Icc 1 t, (Λ m) * ((t : ℝ) / (m : ℝ) - ((t / m : ℕ) : ℝ))

private lemma sum_vonMangoldt_mul_div_eq_log_factorial (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (Λ m) * ((N / m : ℕ) : ℝ)) = Real.log (Nat.factorial N : ℝ) := by
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hprod : (∏ n ∈ Finset.Icc 1 N, (n : ℝ)) = (Nat.factorial N : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc 1 N, Finset.prod_Ico_eq_prod_range]
    simpa [Nat.succ_eq_add_one, add_comm] using
      show (∏ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)) = (Nat.factorial N : ℝ) from by
        exact_mod_cast Finset.prod_range_add_one_eq_factorial N
  calc
    (∑ m ∈ Finset.Icc 1 N, (Λ m) * ((N / m : ℕ) : ℝ))
      = ∑ n ∈ Finset.Ioc 0 N, (Λ n) * ((N / n : ℕ) : ℝ) := by rw [hI]
    _ = ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) n := by
          simpa using
            (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt N).symm
    _ = ∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ) := by
          simp [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log]
    _ = Real.log (Nat.factorial N : ℝ) := by
          rw [← hI, ← Real.log_prod (fun n hn ↦ Nat.cast_ne_zero.mpr
            (Nat.ne_of_gt (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hn).1))), hprod]

/-- Lower bound on `log (k!)`: `(k : ℝ) * log k - k + 1 ≤ log (k!)` for `1 ≤ k`. -/
lemma mul_log_sub_add_one_le_log_factorial {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1 ≤ Real.log (Nat.factorial k : ℝ) := by
  have hmono : MonotoneOn Real.log (Set.Icc ((1 : ℕ) : ℝ) (k : ℝ)) :=
    fun x hx _ _ hxy ↦ Real.log_le_log (lt_of_lt_of_le (by norm_num) hx.1) hxy
  have hint : ∫ x in ((1 : ℕ) : ℝ)..(k : ℝ), Real.log x = (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1 := by
    simp [integral_log]
  have hle : ∫ x in ((1 : ℕ) : ℝ)..(k : ℝ), Real.log x ≤
      ∑ i ∈ Finset.Ico 1 k, Real.log ((i + 1 : ℕ) : ℝ) :=
    MonotoneOn.integral_le_sum_Ico (f := Real.log) hk hmono
  have hfac : Real.log (Nat.factorial k : ℝ) = ∑ i ∈ Finset.range k, Real.log ((i + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      Real.log_prod fun i _ ↦ by positivity]
  have hsum_eq : (∑ i ∈ Finset.Ico 1 k, Real.log ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range k, Real.log ((i + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, ← Nat.sub_add_cancel hk, Finset.sum_range_succ']
    simp [Nat.cast_add, add_left_comm, add_comm]
  linarith

private lemma abs_log_factorial_div_sub_log_le_one {N : ℕ} (hN : 1 ≤ N) :
    |Real.log (Nat.factorial N : ℝ) / (N : ℝ) - Real.log (N : ℝ)| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlo : Real.log (N : ℝ) - 1 ≤ Real.log (Nat.factorial N : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    linarith [mul_log_sub_add_one_le_log_factorial hN]
  have hmono : MonotoneOn Real.log (Set.Icc ((1 : ℕ) : ℝ) (N : ℝ)) :=
    fun x hx _ _ hxy ↦ Real.log_le_log (lt_of_lt_of_le (by norm_num) hx.1) hxy
  have hsum : (∑ i ∈ Finset.Ico 1 N, Real.log (i : ℝ)) ≤
      ∫ x in ((1 : ℕ) : ℝ)..(N : ℝ), Real.log x :=
    MonotoneOn.sum_le_integral_Ico (f := Real.log) hN hmono
  have hint : ∫ x in ((1 : ℕ) : ℝ)..(N : ℝ), Real.log x =
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
    simp [integral_log]
  have hfac_pred : Real.log (Nat.factorial (N - 1) : ℝ) =
      ∑ i ∈ Finset.Ico 1 N, Real.log (i : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      Real.log_prod fun i _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [add_comm]
  have hfac_split : Real.log (Nat.factorial N : ℝ) =
      Real.log (N : ℝ) + Real.log (Nat.factorial (N - 1) : ℝ) := by
    have hN_eq : Nat.factorial N = N * Nat.factorial (N - 1) := by
      have h1 := Nat.factorial_succ (N - 1)
      rwa [Nat.sub_add_cancel hN] at h1
    rw [hN_eq, Nat.cast_mul, Real.log_mul hNpos.ne' (by positivity)]
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hNpos
  have hhi : Real.log (Nat.factorial N : ℝ) / (N : ℝ) ≤ Real.log (N : ℝ) := by
    rw [div_le_iff₀ hNpos]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Mertens' First Theorem**: `|∑_{m ≤ t} Λ(m)/m - log t| ≤ log 4 + 5` for all `t ≥ 2`. -/
theorem abs_mertensPartialSum_sub_log_le {t : ℕ} (ht : 2 ≤ t) :
    |mertensPartialSum t - Real.log (t : ℝ)| ≤ Real.log 4 + 5 := by
  have ht1 : 1 ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hsplit : mertensPartialSum t =
      Real.log (Nat.factorial t : ℝ) / (t : ℝ) + mertensFractErr t := by
    unfold mertensPartialSum mertensFractErr
    calc
      (∑ m ∈ Finset.Icc 1 t, (Λ m) / (m : ℝ))
        = ∑ m ∈ Finset.Icc 1 t,
            ((1 / (t : ℝ)) * ((Λ m) * ((t / m : ℕ) : ℝ)) +
              (1 / (t : ℝ)) * ((Λ m) * ((t : ℝ) / (m : ℝ) - ((t / m : ℕ) : ℝ)))) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          field_simp
          ring
      _ = (1 / (t : ℝ)) * (∑ m ∈ Finset.Icc 1 t, (Λ m) * ((t / m : ℕ) : ℝ)) +
            (1 / (t : ℝ)) * ∑ m ∈ Finset.Icc 1 t, (Λ m) * ((t : ℝ) / (m : ℝ) - ((t / m : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = Real.log (Nat.factorial t : ℝ) / (t : ℝ) +
            (1 / (t : ℝ)) * ∑ m ∈ Finset.Icc 1 t, (Λ m) * ((t : ℝ) / (m : ℝ) - ((t / m : ℕ) : ℝ)) := by
          rw [sum_vonMangoldt_mul_div_eq_log_factorial]
          ring
  have hfract_eq : ∀ m : ℕ, (t : ℝ) / (m : ℝ) - ((t / m : ℕ) : ℝ) = Int.fract ((t : ℝ) / (m : ℝ)) := by
    intro m
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · rw [Int.fract_div_natCast_eq_div_natCast_mod]
      have hmR : (m : ℝ) ≠ 0 := by positivity
      have hdiv : (t % m + m * (t / m) : ℕ) = t := Nat.mod_add_div t m
      have hdivR : ((t % m : ℕ) : ℝ) + (m : ℝ) * ((t / m : ℕ) : ℝ) = (t : ℝ) := by
        exact_mod_cast hdiv
      field_simp
      linarith
  have herr_nn : 0 ≤ mertensFractErr t := by
    unfold mertensFractErr
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ?_)
    rw [hfract_eq m]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Int.fract_nonneg _)
  have herr_le : mertensFractErr t ≤ Real.log 4 + 4 := by
    unfold mertensFractErr
    have hsum_le :
        (∑ m ∈ Finset.Icc 1 t, (Λ m) * ((t : ℝ) / (m : ℝ) - ((t / m : ℕ) : ℝ))) ≤
          ∑ m ∈ Finset.Icc 1 t, Λ m := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [hfract_eq m]
      have hlt1 : Int.fract ((t : ℝ) / (m : ℝ)) ≤ 1 := (Int.fract_lt_one _).le
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := m)]
    have hcheb : Chebyshev.psi (t : ℝ) ≤ (Real.log 4 + 4) * (t : ℝ) :=
      Chebyshev.psi_le_const_mul_self (by positivity)
    have hpsi_eq : (∑ m ∈ Finset.Icc 1 t, Λ m) = Chebyshev.psi (t : ℝ) := by
      have hI : Finset.Icc 1 t = Finset.Ioc 0 ⌊(t : ℝ)⌋₊ := by
        rw [Nat.floor_natCast]
        ext n
        simp [Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hI, Chebyshev.psi]
    calc
      (1 / (t : ℝ)) * ∑ m ∈ Finset.Icc 1 t, (Λ m) * ((t : ℝ) / (m : ℝ) - ((t / m : ℕ) : ℝ))
        ≤ (1 / (t : ℝ)) * Chebyshev.psi (t : ℝ) := by
          rw [← hpsi_eq]
          gcongr
      _ ≤ (1 / (t : ℝ)) * ((Real.log 4 + 4) * (t : ℝ)) := by gcongr
      _ = Real.log 4 + 4 := by field_simp
  rw [hsplit]
  calc
    |Real.log (Nat.factorial t : ℝ) / (t : ℝ) + mertensFractErr t - Real.log (t : ℝ)|
      = |(Real.log (Nat.factorial t : ℝ) / (t : ℝ) - Real.log (t : ℝ)) + mertensFractErr t| := by
        congr 1
        ring
    _ ≤ |Real.log (Nat.factorial t : ℝ) / (t : ℝ) - Real.log (t : ℝ)| + |mertensFractErr t| :=
        abs_add_le _ _
    _ = |Real.log (Nat.factorial t : ℝ) / (t : ℝ) - Real.log (t : ℝ)| + mertensFractErr t := by
        rw [abs_of_nonneg herr_nn]
    _ ≤ 1 + (Real.log 4 + 4) := add_le_add (abs_log_factorial_div_sub_log_le_one ht1) herr_le
    _ = Real.log 4 + 5 := by ring

/- ### Part 5: Mertens' second theorem and Euler product over prime intervals -/

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (f k - f (k + 1))) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Finset.sum_Ico_succ_top ham, ih]
    ring

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (f (k + 1) - f k)) = f b - f a := by
  have h := sum_Ico_sub_succ (fun k ↦ -f k) hab
  calc
    (∑ k ∈ Finset.Ico a b, (f (k + 1) - f k))
      = ∑ k ∈ Finset.Ico a b, (-f k - -f (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = -f a - -f b := h
    _ = f b - f a := by ring

/-- Prime-only weighted logarithmic sum `∑_{p ≤ t, p prime} log p / p`. -/
noncomputable def primeLogSum (t : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 t).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Bound on prime-power contribution `mertensPartialSum t - primeLogSum t ≤ 8`. -/
lemma mertensPartialSum_sub_primeLogSum_bounds (t : ℕ) :
    0 ≤ mertensPartialSum t - primeLogSum t ∧ mertensPartialSum t - primeLogSum t ≤ 8 := by
  classical
  have hsub_eq :
      mertensPartialSum t - primeLogSum t =
        ∑ m ∈ (Finset.Icc 1 t).filter (fun m ↦ ¬ Nat.Prime m), (Λ m) / (m : ℝ) := by
    unfold mertensPartialSum primeLogSum
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 t) Nat.Prime
      (fun m ↦ (Λ m) / (m : ℝ))
    have hpr : (∑ p ∈ (Finset.Icc 1 t).filter Nat.Prime, (Λ p) / (p : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 t).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    linarith
  rw [hsub_eq]
  refine ⟨Finset.sum_nonneg fun m _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity), ?_⟩
  by_cases ht2 : t < 2
  · have hemp : (Finset.Icc 1 t).filter (fun m ↦ ¬ Nat.Prime m) ⊆ {1} := by
      intro m hm
      have hmI := (Finset.mem_filter.mp hm).1
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmI
      exact Finset.mem_singleton.mpr (by omega)
    calc
      (∑ m ∈ (Finset.Icc 1 t).filter (fun m ↦ ¬ Nat.Prime m), (Λ m) / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), (Λ m) / (m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hemp fun m _ _ ↦
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      _ = 0 := by simp
      _ ≤ 8 := by norm_num
  push Not at ht2
  set S_pp : Finset ℕ := (Finset.Icc 1 t).filter (fun m ↦ ¬ Nat.Prime m ∧ Λ m ≠ 0)
  have hdrop0 :
      (∑ m ∈ (Finset.Icc 1 t).filter (fun m ↦ ¬ Nat.Prime m), (Λ m) / (m : ℝ)) =
        ∑ m ∈ S_pp, (Λ m) / (m : ℝ) := by
    have heq_f : S_pp = ((Finset.Icc 1 t).filter (fun m ↦ ¬ Nat.Prime m)).filter (fun m ↦ Λ m ≠ 0) := by
      ext m
      simp [S_pp, and_assoc]
    rw [heq_f, Finset.sum_filter (s := (Finset.Icc 1 t).filter (fun m ↦ ¬ Nat.Prime m))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      simp [h]
  rw [hdrop0]
  have hpp_repr : ∀ m ∈ S_pp,
      Nat.Prime m.minFac ∧ 2 ≤ m.factorization m.minFac ∧
        m.minFac ∈ Finset.Ico 2 (t + 1) ∧ m.factorization m.minFac ∈ Finset.Ico 2 (t + 1) ∧
        m = m.minFac ^ (m.factorization m.minFac) ∧ Λ m = Real.log (m.minFac : ℝ) := by
    intro m hm
    obtain ⟨hmI, hnotp, hLne⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmt⟩ := Finset.mem_Icc.mp hmI
    have hm_pp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLne
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := hm_pp
    have hp_nat : Nat.Prime p := hp.nat_prime
    have hk2 : 2 ≤ k := by
      by_contra hk_lt
      have hk1 : k = 1 := by omega
      subst hk1
      exact hnotp (by simpa using hp_nat)
    have hmin : (p ^ k).minFac = p := by
      have hm_ne1 : p ^ k ≠ 1 := ( hp_nat.one_lt.trans_le (Nat.le_self_pow hk_pos.ne' p) ).ne'
      have hmf_pr : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hm_ne1
      have hmf_dvd : (p ^ k).minFac ∣ p := hmf_pr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact (Nat.prime_dvd_prime_iff_eq hmf_pr hp_nat).mp hmf_dvd
    have hfact : (p ^ k).factorization p = k := by
      simp [Nat.Prime.factorization_pow hp_nat]
    have hp_le_t : p ≤ t := (Nat.le_self_pow hk_pos.ne' p).trans hmt
    have hk_le_t : k ≤ t := by
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
      omega
    rw [hmin, hfact]
    refine ⟨hp_nat, hk2, Finset.mem_Ico.mpr ⟨hp_nat.two_le, by omega⟩,
      Finset.mem_Ico.mpr ⟨hk2, by omega⟩, rfl, ?_⟩
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp_nat]
  let pairMap : ℕ → ℕ × ℕ := fun m ↦ (m.minFac, m.factorization m.minFac)
  have hle_grid :
      (∑ m ∈ S_pp, (Λ m) / (m : ℝ)) ≤
        ∑ x ∈ Finset.Ico 2 (t + 1) ×ˢ Finset.Ico 2 (t + 1),
          Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2) := by
    have hinj : Set.InjOn pairMap (S_pp : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      obtain ⟨_, _, _, _, h1, _⟩ := hpp_repr m₁ hm₁
      obtain ⟨_, _, _, _, h2, _⟩ := hpp_repr m₂ hm₂
      have hp_eq : m₁.minFac = m₂.minFac := (Prod.mk.inj heq).1
      have hk_eq : m₁.factorization m₁.minFac = m₂.factorization m₂.minFac := (Prod.mk.inj heq).2
      have hk_eq' : m₁.factorization m₂.minFac = m₂.factorization m₂.minFac := by
        rwa [hp_eq] at hk_eq
      calc
        m₁ = m₁.minFac ^ m₁.factorization m₁.minFac := h1
        _ = m₂.minFac ^ m₁.factorization m₂.minFac := by rw [hp_eq]
        _ = m₂.minFac ^ m₂.factorization m₂.minFac := by rw [hk_eq']
        _ = m₂ := h2.symm
    have himg_eq :
        (∑ m ∈ S_pp, (Λ m) / (m : ℝ)) =
          ∑ x ∈ S_pp.image pairMap, Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨_, _, _, _, hm_eq, hL_eq⟩ := hpp_repr m hm
      dsimp only [pairMap]
      rw [hL_eq]
      congr 1
      conv_lhs => rw [hm_eq]
      push_cast
      rfl
    rw [himg_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ ↦ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      obtain ⟨_, _, hpI, hkI, _, _⟩ := hpp_repr m hm
      exact Finset.mem_product.mpr ⟨hpI, hkI⟩
    · have hp2 : 2 ≤ x.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hx).1).1
      exact div_nonneg (Real.log_nonneg (by norm_cast; omega)) (by positivity)
  calc
    (∑ m ∈ S_pp, (Λ m) / (m : ℝ))
      ≤ ∑ p ∈ Finset.Ico 2 (t + 1), ∑ k ∈ Finset.Ico 2 (t + 1),
          Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
        simpa [Finset.sum_product] using hle_grid
    _ ≤ ∑ p ∈ Finset.Ico 2 (t + 1), Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp2 : 2 ≤ p := (Finset.mem_Ico.mp hp).1
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have hgeom : (∑ k ∈ Finset.Ico 2 (t + 1), 1 / ((p : ℝ) ^ k)) ≤ 2 / (p : ℝ) ^ 2 := by
          have hterm : ∀ k ∈ Finset.Ico 2 (t + 1),
              1 / ((p : ℝ) ^ k) ≤ 2 * (1 / ((p : ℝ) ^ k) - 1 / ((p : ℝ) ^ (k + 1))) := by
            intro k _
            have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
            have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
            rw [pow_succ]
            field_simp
            linarith
          calc
            (∑ k ∈ Finset.Ico 2 (t + 1), 1 / ((p : ℝ) ^ k))
              ≤ ∑ k ∈ Finset.Ico 2 (t + 1), 2 * (1 / ((p : ℝ) ^ k) - 1 / ((p : ℝ) ^ (k + 1))) :=
                Finset.sum_le_sum hterm
            _ = 2 * ∑ k ∈ Finset.Ico 2 (t + 1), (1 / ((p : ℝ) ^ k) - 1 / ((p : ℝ) ^ (k + 1))) := by
                rw [← Finset.mul_sum]
            _ = 2 * (1 / (p : ℝ) ^ 2 - 1 / ((p : ℝ) ^ (t + 1))) := by
                rw [sum_Ico_sub_succ (fun k ↦ 1 / ((p : ℝ) ^ k)) (by omega)]
            _ ≤ 2 / (p : ℝ) ^ 2 := by
                have hnn : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ (t + 1)) := by positivity
                have h2 : 2 * (1 / (p : ℝ) ^ 2) = 2 / (p : ℝ) ^ 2 := by ring
                linarith
        have hpull : (∑ k ∈ Finset.Ico 2 (t + 1), Real.log (p : ℝ) / ((p : ℝ) ^ k)) =
            Real.log (p : ℝ) * ∑ k ∈ Finset.Ico 2 (t + 1), 1 / ((p : ℝ) ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left hgeom (Real.log_nonneg (by linarith))
    _ ≤ ∑ p ∈ Finset.Ico 2 (t + 1), 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp2 : 2 ≤ p := (Finset.mem_Ico.mp hp).1
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        set x : ℝ := Real.sqrt ((p - 1 : ℕ) : ℝ)
        set y : ℝ := Real.sqrt (p : ℝ)
        have hx_sq : x ^ 2 = (p : ℝ) - 1 := by
          have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hsub]
          exact Real.sq_sqrt (by positivity)
        have hy_sq : y ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
        have hx_pos : 0 < x := by
          have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
            have : 1 ≤ p - 1 := by omega
            exact_mod_cast this
          exact Real.sqrt_pos.mpr this
        have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
        have hxy_le : x ≤ y := by
          refine Real.sqrt_le_sqrt ?_
          exact_mod_cast Nat.sub_le p 1
        have hlog_p : Real.log (p : ℝ) ≤ 2 * y := by
          have hlog_sq : Real.log (p : ℝ) = 2 * Real.log y := by
            rw [← hy_sq, Real.log_pow]
            ring
          have hly : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
          linarith
        have hstep1 : Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) ≤ 4 / (y ^ 3) := by
          calc
            Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2)
              ≤ (2 * y) * (2 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hlog_p (by positivity)
            _ = (2 * y) * (2 / (y ^ 2) ^ 2) := by rw [hy_sq]
            _ = 4 / (y ^ 3) := by field_simp; norm_num
        have hstep2 : 4 / (y ^ 3) ≤ 8 * (1 / x - 1 / y) := by
          have hdiff : (y - x) * (y + x) = 1 := by nlinarith
          have hprod : x * y * (y + x) ≤ 2 * y ^ 3 := by
            have h1 : x * (y + x) ≤ 2 * y ^ 2 := by nlinarith
            calc
              x * y * (y + x) = y * (x * (y + x)) := by ring
              _ ≤ y * (2 * y ^ 2) := mul_le_mul_of_nonneg_left h1 hy_pos.le
              _ = 2 * y ^ 3 := by ring
          have hkey : x * y ≤ 2 * (y - x) * y ^ 3 := by
            calc
              x * y = x * y * ((y - x) * (y + x)) := by rw [hdiff, mul_one]
              _ = (y - x) * (x * y * (y + x)) := by ring
              _ ≤ (y - x) * (2 * y ^ 3) := mul_le_mul_of_nonneg_left hprod (by linarith)
              _ = 2 * (y - x) * y ^ 3 := by ring
          have hsub_div : 8 * (1 / x - 1 / y) = (8 * (y - x)) / (x * y) := by field_simp
          rw [hsub_div, div_le_div_iff₀ (by positivity) (mul_pos hx_pos hy_pos)]
          linarith
        exact hstep1.trans hstep2
    _ = 8 * ∑ p ∈ Finset.Ico 2 (t + 1), (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = 8 * (1 / Real.sqrt ((1 : ℕ) : ℝ) - 1 / Real.sqrt (t : ℝ)) := by
        have htel :
            (∑ p ∈ Finset.Ico 2 (t + 1), (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) =
              ∑ k ∈ Finset.Ico 1 t, (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
          · intro p hp
            have := Finset.mem_Ico.mp hp
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have := Finset.mem_Ico.mp hp₁
            have := Finset.mem_Ico.mp hp₂
            omega
          · intro k hk
            have := Finset.mem_Ico.mp hk
            exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro p hp
            have hp2 : 2 ≤ p := (Finset.mem_Ico.mp hp).1
            have hp_eq : p - 1 + 1 = p := by omega
            simp [hp_eq]
        rw [htel, sum_Ico_sub_succ (fun k ↦ 1 / Real.sqrt (k : ℝ)) (by omega)]
    _ ≤ 8 := by
        simp only [Nat.cast_one, Real.sqrt_one, div_one]
        have : 0 ≤ 1 / Real.sqrt (t : ℝ) := by positivity
        linarith

/-- Prime-only Mertens first theorem: `|primeLogSum t - log t| ≤ log 4 + 13` for `2 ≤ t`. -/
lemma abs_primeLogSum_sub_log_le {t : ℕ} (ht : 2 ≤ t) :
    |primeLogSum t - Real.log (t : ℝ)| ≤ Real.log 4 + 13 := by
  have hm := abs_mertensPartialSum_sub_log_le ht
  obtain ⟨h0, h8⟩ := mertensPartialSum_sub_primeLogSum_bounds t
  rw [abs_le] at hm ⊢
  constructor <;> linarith

private lemma log_mul_inv_log_diff_approx {k : ℕ} (hk3 : 3 ≤ k) :
    |Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))| ≤
      (2 / (Real.log 2) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
  have hkR3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by
    have : (4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ k + 1 by omega)
    exact Real.log_pos (by linarith)
  set a : ℝ := 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)
  have ha_eq1 : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) = a := by
    dsimp [a]
    field_simp
  have ha_nn : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, div_le_one hlk1_pos]
    exact Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ k)
  have hlk1_ge : 2 * Real.log 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ k + 1 by omega)
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    linarith [Real.log_le_log (by norm_num) h4]
  have hdiff_log : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div (by positivity) (by linarith)]
    have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
      push_cast
      field_simp
    rw [h1]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (k : ℝ) by positivity)]
  have ha_le_k : a ≤ 1 / (2 * (k : ℝ) * Real.log 2) := by
    have ha_num : a = (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
        Real.log ((k + 1 : ℕ) : ℝ) := by
      dsimp [a]
      field_simp
    rw [ha_num, div_le_div_iff₀ hlk1_pos (by positivity)]
    calc
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (2 * (k : ℝ) * Real.log 2)
        ≤ (1 / (k : ℝ)) * (2 * (k : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right hdiff_log (by positivity)
      _ = 2 * Real.log 2 := by field_simp
      _ ≤ Real.log ((k + 1 : ℕ) : ℝ) := hlk1_ge
      _ = 1 * Real.log ((k + 1 : ℕ) : ℝ) := by ring
  have ha_half : a ≤ 1 / 2 := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
      have hle := Real.log_lt_log (Real.exp_pos 1) this
      rw [Real.log_exp, Real.log_pow] at hle
      push_cast at hle
      linarith
    have hden_ge : (2 : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by nlinarith
    exact ha_le_k.trans (one_div_le_one_div_of_le (by norm_num) hden_ge)
  have hb_eq : Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) =
      -Real.log (1 - a) := by
    have h1ma : 1 - a = Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      dsimp [a]
      ring
    rw [h1ma, Real.log_div hlk_pos.ne' hlk1_pos.ne']
    ring
  have h1ma_pos : 0 < 1 - a := by linarith
  have hba_nn : 0 ≤ -Real.log (1 - a) - a := by
    linarith [Real.log_le_sub_one_of_pos h1ma_pos]
  have hba_hi : -Real.log (1 - a) - a ≤ 2 * a ^ 2 := by
    have hinv : -Real.log (1 - a) = Real.log ((1 - a)⁻¹) := (Real.log_inv (1 - a)).symm
    have hle_inv : Real.log ((1 - a)⁻¹) ≤ (1 - a)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1ma_pos)
    have halg : (1 - a)⁻¹ - 1 - a ≤ 2 * a ^ 2 := by
      rw [inv_eq_one_div]
      field_simp
      nlinarith
    linarith
  rw [ha_eq1, hb_eq, abs_sub_comm, abs_of_nonneg hba_nn]
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsq_le : a ^ 2 ≤ (1 / (2 * (k : ℝ) * Real.log 2)) ^ 2 :=
    pow_le_pow_left₀ ha_nn ha_le_k 2
  have h1 : 1 / (k : ℝ) ^ 2 ≤ 1 / (((k : ℝ) - 1) * (k : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hk_sub_pos hk_pos) (by nlinarith)
  have h2 : 1 / (((k : ℝ) - 1) * (k : ℝ)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    field_simp
    ring
  have h3 : 2 * (1 / (2 * (k : ℝ) * Real.log 2)) ^ 2 =
      (1 / (2 * (Real.log 2) ^ 2)) * (1 / (k : ℝ) ^ 2) := by ring
  have h4 : 1 / (2 * (Real.log 2) ^ 2) ≤ 2 / (Real.log 2) ^ 2 := by
    have hsq_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2_pos
    rw [div_le_div_iff₀ (by positivity) hsq_pos]
    linarith
  calc
    -Real.log (1 - a) - a ≤ 2 * a ^ 2 := hba_hi
    _ ≤ 2 * (1 / (2 * (k : ℝ) * Real.log 2)) ^ 2 := by linarith
    _ = (1 / (2 * (Real.log 2) ^ 2)) * (1 / (k : ℝ) ^ 2) := h3
    _ ≤ (2 / (Real.log 2) ^ 2) * (1 / (((k : ℝ) - 1) * (k : ℝ))) :=
        mul_le_mul h4 h1 (by positivity) (by positivity)
    _ = (2 / (Real.log 2) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by rw [h2]

/-- **Mertens' Second Theorem** over prime intervals `(z₁, z₂]`:
`|(∑_{z₁ < p ≤ z₂, p prime} 1 / p) - log (log z₂ / log z₁)| ≤ 60 / log z₁` for `3 ≤ z₁ ≤ z₂`. -/
theorem abs_sum_prime_inv_Ioc_sub_log_log_le {z₁ z₂ : ℕ} (hz₁ : 3 ≤ z₁) (hz : z₁ ≤ z₂) :
    |(∑ p ∈ (Finset.Ioc z₁ z₂).filter Nat.Prime, 1 / (p : ℝ)) -
        Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))| ≤
      60 / Real.log (z₁ : ℝ) := by
  classical
  have hz₁_pos : (0 : ℝ) < (z₁ : ℝ) := by positivity
  have hz₁_gt1 : (1 : ℝ) < (z₁ : ℝ) := by exact_mod_cast (show 1 < z₁ by omega)
  have hlog_z₁_pos : 0 < Real.log (z₁ : ℝ) := Real.log_pos hz₁_gt1
  have hz₂_gt1 : (1 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (show 1 < z₂ by omega)
  have hlog_z₂_pos : 0 < Real.log (z₂ : ℝ) := Real.log_pos hz₂_gt1
  set g : ℕ → ℝ := fun k ↦ 1 / Real.log (k : ℝ)
  have hstep_diff : ∀ k ∈ Finset.Ico z₁ z₂,
      primeLogSum (k + 1) - primeLogSum k =
        if Nat.Prime (k + 1) then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
    intro k _
    unfold primeLogSum
    have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hI, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.sum_insert (fun h ↦ hnot (Finset.mem_filter.mp h).1)]
      ring
    · ring
  have hsum_repr :
      (∑ p ∈ (Finset.Ioc z₁ z₂).filter Nat.Prime, 1 / (p : ℝ)) =
        ∑ k ∈ Finset.Ico z₁ z₂, (primeLogSum (k + 1) - primeLogSum k) * g (k + 1) := by
    rw [Finset.sum_filter]
    have hbij :
        (∑ p ∈ Finset.Ioc z₁ z₂, if Nat.Prime p then 1 / (p : ℝ) else 0) =
          ∑ k ∈ Finset.Ico z₁ z₂, if Nat.Prime (k + 1) then 1 / ((k + 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
      · intro p hp
        have := Finset.mem_Ioc.mp hp
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have := Finset.mem_Ioc.mp hp₁
        have := Finset.mem_Ioc.mp hp₂
        omega
      · intro k hk
        have := Finset.mem_Ico.mp hk
        exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        have hp_pos : 1 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
        have hp_eq : p - 1 + 1 = p := by omega
        simp [hp_eq]
    rw [hbij]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hstep_diff k hk]
    split_ifs with hp
    · have hk1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        have := (Finset.mem_Ico.mp hk).1
        exact_mod_cast (show 1 < k + 1 by omega)
      have hlk : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
      dsimp [g]
      field_simp
    · ring
  have habp :
      (∑ k ∈ Finset.Ico z₁ z₂, (primeLogSum (k + 1) - primeLogSum k) * g (k + 1)) =
        primeLogSum z₂ * g z₂ - primeLogSum z₁ * g z₁ +
          ∑ k ∈ Finset.Ico z₁ z₂, primeLogSum k * (g k - g (k + 1)) := by
    have hpt : ∀ k : ℕ,
        (primeLogSum (k + 1) - primeLogSum k) * g (k + 1) =
          (primeLogSum (k + 1) * g (k + 1) - primeLogSum k * g k) +
            primeLogSum k * (g k - g (k + 1)) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, sum_Ico_succ_sub (fun k ↦ primeLogSum k * g k) hz]
  set E : ℕ → ℝ := fun k ↦ primeLogSum k - Real.log (k : ℝ)
  set C₁ : ℝ := Real.log 4 + 13
  have hE_le : ∀ k : ℕ, 2 ≤ k → |E k| ≤ C₁ := fun _ hk ↦ abs_primeLogSum_sub_log_le hk
  have hg_pos : ∀ k : ℕ, 2 ≤ k → 0 < g k := by
    intro k hk
    dsimp [g]
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    exact one_div_pos.mpr (Real.log_pos hk1)
  have hg_anti : ∀ k : ℕ, 2 ≤ k → 0 ≤ g k - g (k + 1) := by
    intro k hk
    dsimp [g]
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    have hle_log : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hlk hle_log)
  have hdecomp :
      (∑ p ∈ (Finset.Ioc z₁ z₂).filter Nat.Prime, 1 / (p : ℝ)) -
          Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ)) =
        (E z₂ * g z₂ - E z₁ * g z₁) +
          (∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1))) +
          ((∑ k ∈ Finset.Ico z₁ z₂, Real.log (k : ℝ) * (g k - g (k + 1))) -
            Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))) := by
    rw [hsum_repr, habp]
    have hz₁_lg : Real.log (z₁ : ℝ) * g z₁ = 1 := mul_one_div_cancel hlog_z₁_pos.ne'
    have hz₂_lg : Real.log (z₂ : ℝ) * g z₂ = 1 := mul_one_div_cancel hlog_z₂_pos.ne'
    have hP_z₁ : primeLogSum z₁ = Real.log (z₁ : ℝ) + E z₁ := by simp [E]
    have hP_z₂ : primeLogSum z₂ = Real.log (z₂ : ℝ) + E z₂ := by simp [E]
    have hsum_split :
        (∑ k ∈ Finset.Ico z₁ z₂, primeLogSum k * (g k - g (k + 1))) =
          (∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1))) +
            ∑ k ∈ Finset.Ico z₁ z₂, Real.log (k : ℝ) * (g k - g (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [E]
      ring
    rw [hP_z₁, hP_z₂, hsum_split]
    linarith
  have hbnd1 : |E z₂ * g z₂ - E z₁ * g z₁| ≤ 2 * C₁ * g z₁ := by
    have hgz₂_le : g z₂ ≤ g z₁ := by
      dsimp [g]
      exact one_div_le_one_div_of_le hlog_z₁_pos
        (Real.log_le_log hz₁_pos (by exact_mod_cast hz))
    have hgz₁_nn : 0 ≤ g z₁ := (hg_pos z₁ (by omega)).le
    have hgz₂_nn : 0 ≤ g z₂ := (hg_pos z₂ (by omega)).le
    calc
      |E z₂ * g z₂ - E z₁ * g z₁| ≤ |E z₂ * g z₂| + |E z₁ * g z₁| := abs_sub _ _
      _ = |E z₂| * g z₂ + |E z₁| * g z₁ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hgz₂_nn, abs_of_nonneg hgz₁_nn]
      _ ≤ C₁ * g z₂ + C₁ * g z₁ :=
          add_le_add (mul_le_mul_of_nonneg_right (hE_le z₂ (by omega)) hgz₂_nn)
            (mul_le_mul_of_nonneg_right (hE_le z₁ (by omega)) hgz₁_nn)
      _ ≤ C₁ * g z₁ + C₁ * g z₁ := by
          have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
          linarith [mul_le_mul_of_nonneg_left hgz₂_le hC₁_nn]
      _ = 2 * C₁ * g z₁ := by ring
  have hbnd2 : |∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1))| ≤ C₁ * g z₁ := by
    calc
      |∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1))|
        ≤ ∑ k ∈ Finset.Ico z₁ z₂, |E k * (g k - g (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico z₁ z₂, C₁ * (g k - g (k + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
          rw [abs_mul, abs_of_nonneg (hg_anti k hk2)]
          exact mul_le_mul_of_nonneg_right (hE_le k hk2) (hg_anti k hk2)
      _ = C₁ * ∑ k ∈ Finset.Ico z₁ z₂, (g k - g (k + 1)) := by rw [← Finset.mul_sum]
      _ = C₁ * (g z₁ - g z₂) := by rw [sum_Ico_sub_succ g hz]
      _ ≤ C₁ * g z₁ := by
          have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
          have hgz₂_nn : 0 ≤ g z₂ := (hg_pos z₂ (by omega)).le
          nlinarith
  have hbnd3 :
      |(∑ k ∈ Finset.Ico z₁ z₂, Real.log (k : ℝ) * (g k - g (k + 1))) -
          Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))| ≤
        (4 / (Real.log 2) ^ 2) * g z₁ := by
    have hll_tel :
        Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ)) =
          ∑ k ∈ Finset.Ico z₁ z₂,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) := by
      rw [Real.log_div hlog_z₂_pos.ne' hlog_z₁_pos.ne',
        sum_Ico_succ_sub (fun k ↦ Real.log (Real.log (k : ℝ))) hz]
    rw [hll_tel, ← Finset.sum_sub_distrib]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm_bnd : ∀ k ∈ Finset.Ico z₁ z₂,
        |Real.log (k : ℝ) * (g k - g (k + 1)) -
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))| ≤
          (2 / (Real.log 2) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
      fun k hk ↦ log_mul_inv_log_diff_approx (le_trans hz₁ (Finset.mem_Ico.mp hk).1)
    calc
      |∑ k ∈ Finset.Ico z₁ z₂,
          (Real.log (k : ℝ) * (g k - g (k + 1)) -
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))))|
        ≤ ∑ k ∈ Finset.Ico z₁ z₂,
            |Real.log (k : ℝ) * (g k - g (k + 1)) -
              (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico z₁ z₂,
            (2 / (Real.log 2) ^ 2) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hterm_bnd
      _ = (2 / (Real.log 2) ^ 2) *
            ∑ k ∈ Finset.Ico z₁ z₂, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (2 / (Real.log 2) ^ 2) * (1 / ((z₁ : ℝ) - 1) - 1 / ((z₂ : ℝ) - 1)) := by
          have htel :
              (∑ k ∈ Finset.Ico z₁ z₂, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
                1 / ((z₁ : ℝ) - 1) - 1 / ((z₂ : ℝ) - 1) := by
            have h := sum_Ico_sub_succ (fun k : ℕ ↦ 1 / ((k : ℝ) - 1)) hz
            refine Eq.trans ?_ h
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast
            ring_nf
          rw [htel]
      _ ≤ (4 / (Real.log 2) ^ 2) * g z₁ := by
          dsimp [g]
          have hz₁R : (3 : ℝ) ≤ (z₁ : ℝ) := by exact_mod_cast hz₁
          have hz₂_nn : 0 ≤ 1 / ((z₂ : ℝ) - 1) := by
            have : (3 : ℝ) ≤ (z₂ : ℝ) := by exact_mod_cast (le_trans hz₁ hz)
            positivity
          have hlog_le_z : Real.log (z₁ : ℝ) ≤ 2 * ((z₁ : ℝ) - 1) := by
            linarith [Real.log_le_sub_one_of_pos hz₁_pos]
          have hinv_le : 1 / ((z₁ : ℝ) - 1) ≤ 2 * (1 / Real.log (z₁ : ℝ)) := by
            rw [mul_one_div, div_le_div_iff₀ (by linarith) hlog_z₁_pos]
            linarith
          calc
            (2 / (Real.log 2) ^ 2) * (1 / ((z₁ : ℝ) - 1) - 1 / ((z₂ : ℝ) - 1))
              ≤ (2 / (Real.log 2) ^ 2) * (2 * (1 / Real.log (z₁ : ℝ))) := by
                refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (4 / (Real.log 2) ^ 2) * (1 / Real.log (z₁ : ℝ)) := by ring
  have hconst_le : 3 * C₁ + 4 / (Real.log 2) ^ 2 ≤ 60 := by
    dsimp [C₁]
    have hl4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hlog2_gt : (3 / 5 : ℝ) < Real.log 2 := by
      have hexp : Real.exp 3 < (2 : ℝ) ^ 5 := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h13 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [h3]
        linarith
      have hlt := Real.log_lt_log (Real.exp_pos 3) hexp
      rw [Real.log_exp, Real.log_pow] at hlt
      push_cast at hlt
      linarith
    have hdiv_le : 4 / (Real.log 2) ^ 2 ≤ 4 / (3 / 5 : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      nlinarith
    linarith
  have hgz₁_nn : 0 ≤ g z₁ := (hg_pos z₁ (by omega)).le
  rw [hdecomp]
  calc
    |(E z₂ * g z₂ - E z₁ * g z₁) +
        (∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1))) +
        ((∑ k ∈ Finset.Ico z₁ z₂, Real.log (k : ℝ) * (g k - g (k + 1))) -
          Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ)))|
      ≤ |E z₂ * g z₂ - E z₁ * g z₁| +
          |∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1))| +
          |(∑ k ∈ Finset.Ico z₁ z₂, Real.log (k : ℝ) * (g k - g (k + 1))) -
            Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))| := by
        linarith [abs_add_le (E z₂ * g z₂ - E z₁ * g z₁)
          (∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1))),
          abs_add_le ((E z₂ * g z₂ - E z₁ * g z₁) +
            ∑ k ∈ Finset.Ico z₁ z₂, E k * (g k - g (k + 1)))
          ((∑ k ∈ Finset.Ico z₁ z₂, Real.log (k : ℝ) * (g k - g (k + 1))) -
            Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ)))]
    _ ≤ (3 * C₁ + 4 / (Real.log 2) ^ 2) * g z₁ := by linarith
    _ ≤ 60 * g z₁ := mul_le_mul_of_nonneg_right hconst_le hgz₁_nn
    _ = 60 / Real.log (z₁ : ℝ) := by simp [g, div_eq_mul_inv]

/-- **Euler Product Ratio Estimate** over prime intervals `(z₁, z₂]`:
`|log (∏_{z₁ < p ≤ z₂, p prime} (1 - 1 / p)) - log (log z₁ / log z₂)| ≤ 64 / log z₁` for `3 ≤ z₁ ≤ z₂`. -/
theorem abs_log_eulerProd_Ioc_sub_log_log_le {z₁ z₂ : ℕ} (hz₁ : 3 ≤ z₁) (hz : z₁ ≤ z₂) :
    |Real.log (∏ p ∈ (Finset.Ioc z₁ z₂).filter Nat.Prime, (1 - 1 / (p : ℝ))) -
        Real.log (Real.log (z₁ : ℝ) / Real.log (z₂ : ℝ))| ≤
      64 / Real.log (z₁ : ℝ) := by
  classical
  set Pset : Finset ℕ := (Finset.Ioc z₁ z₂).filter Nat.Prime
  have hz₁_gt1 : (1 : ℝ) < (z₁ : ℝ) := by exact_mod_cast (show 1 < z₁ by omega)
  have hlog_z₁_pos : 0 < Real.log (z₁ : ℝ) := Real.log_pos hz₁_gt1
  have hz₂_gt1 : (1 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (show 1 < z₂ by omega)
  have hlog_z₂_pos : 0 < Real.log (z₂ : ℝ) := Real.log_pos hz₂_gt1
  have hlog_prod :
      Real.log (∏ p ∈ Pset, (1 - 1 / (p : ℝ))) =
        ∑ p ∈ Pset, Real.log (1 - 1 / (p : ℝ)) := by
    refine Real.log_prod fun p hp ↦ ?_
    have hp3 : 3 ≤ p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hquad_err :
      |(∑ p ∈ Pset, Real.log (1 - 1 / (p : ℝ))) + (∑ p ∈ Pset, 1 / (p : ℝ))| ≤
        4 / Real.log (z₁ : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ p ∈ Pset,
        |Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| ≤
          2 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      intro p hp
      have hp4 : 4 ≤ p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
      have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
      set x : ℝ := 1 / (p : ℝ)
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpR
      have h1mx_pos : 0 < 1 - x := by linarith
      have hlo : Real.log (1 - x) + x ≤ 0 := by
        linarith [Real.log_le_sub_one_of_pos h1mx_pos]
      have hhi : -2 * x ^ 2 ≤ Real.log (1 - x) + x := by
        have hinv : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := (Real.log_inv (1 - x)).symm
        have hle_inv : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
        have halg : (1 - x)⁻¹ - 1 - x ≤ 2 * x ^ 2 := by
          rw [inv_eq_one_div]
          field_simp
          nlinarith
        linarith
      rw [abs_of_nonpos hlo, neg_add]
      calc
        -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by linarith
        _ = 2 / (p : ℝ) ^ 2 := by dsimp [x]; ring
        _ ≤ 2 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
            have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
            have h1 : 1 / (p : ℝ) ^ 2 ≤ 1 / (((p : ℝ) - 1) * (p : ℝ)) :=
              one_div_le_one_div_of_le (mul_pos hp1_pos hp_pos) (by nlinarith)
            have h2 : 1 / (((p : ℝ) - 1) * (p : ℝ)) = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
              field_simp
              ring
            have h3 : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
            linarith
    calc
      |∑ p ∈ Pset, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))|
        ≤ ∑ p ∈ Pset, |Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Pset, 2 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ Finset.Ioc z₁ z₂, 2 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ ?_
          have hp4 : 4 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
          have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
          have : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
      _ = 2 * ∑ k ∈ Finset.Ico z₁ z₂, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
          · intro p hp
            have := Finset.mem_Ioc.mp hp
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have := Finset.mem_Ioc.mp hp₁
            have := Finset.mem_Ioc.mp hp₂
            omega
          · intro k hk
            have := Finset.mem_Ico.mp hk
            exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro p hp
            have hp4 : 4 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
            have hp_eq : p - 1 + 1 = p := by omega
            have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hcast, hp_eq]
      _ = 2 * (1 / (z₁ : ℝ) - 1 / (z₂ : ℝ)) := by
          rw [sum_Ico_sub_succ (fun k : ℕ ↦ 1 / (k : ℝ)) hz]
      _ ≤ 4 / Real.log (z₁ : ℝ) := by
          have hz₂_nn : 0 ≤ 1 / (z₂ : ℝ) := by positivity
          have hlog_le : Real.log (z₁ : ℝ) ≤ (z₁ : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < z₁ by positivity)]
          have hinv : 1 / (z₁ : ℝ) ≤ 1 / Real.log (z₁ : ℝ) :=
            one_div_le_one_div_of_le hlog_z₁_pos hlog_le
          have hlg_nn : 0 ≤ 1 / Real.log (z₁ : ℝ) := by positivity
          have h4 : 4 / Real.log (z₁ : ℝ) = 4 * (1 / Real.log (z₁ : ℝ)) := by ring
          linarith
  have hmert := abs_sum_prime_inv_Ioc_sub_log_log_le hz₁ hz
  have hlog_swap : Real.log (Real.log (z₁ : ℝ) / Real.log (z₂ : ℝ)) =
      -Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ)) := by
    rw [Real.log_div hlog_z₁_pos.ne' hlog_z₂_pos.ne',
      Real.log_div hlog_z₂_pos.ne' hlog_z₁_pos.ne']
    ring
  rw [hlog_prod, hlog_swap]
  have htri :
      |(∑ p ∈ Pset, Real.log (1 - 1 / (p : ℝ))) -
          -Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))| ≤
        |(∑ p ∈ Pset, Real.log (1 - 1 / (p : ℝ))) + (∑ p ∈ Pset, 1 / (p : ℝ))| +
          |(∑ p ∈ Pset, 1 / (p : ℝ)) - Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))| := by
    have h := abs_sub_le
      (∑ p ∈ Pset, Real.log (1 - 1 / (p : ℝ)))
      (-(∑ p ∈ Pset, 1 / (p : ℝ)))
      (-Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ)))
    have h1 : (∑ p ∈ Pset, Real.log (1 - 1 / (p : ℝ))) - -(∑ p ∈ Pset, 1 / (p : ℝ)) =
        (∑ p ∈ Pset, Real.log (1 - 1 / (p : ℝ))) + (∑ p ∈ Pset, 1 / (p : ℝ)) := by ring
    have h2 : |-(∑ p ∈ Pset, 1 / (p : ℝ)) - -Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))| =
        |(∑ p ∈ Pset, 1 / (p : ℝ)) - Real.log (Real.log (z₂ : ℝ) / Real.log (z₁ : ℝ))| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [h1, h2] at h
    exact h
  dsimp only [Pset] at htri hquad_err
  have h64 : 4 / Real.log (z₁ : ℝ) + 60 / Real.log (z₁ : ℝ) = 64 / Real.log (z₁ : ℝ) := by ring
  linarith

end Erdos972
