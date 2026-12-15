import FormalConjecturesUtil

/-!
# Elementary Sieve Reduction for Erdős Problem 208
-/

open Filter Real Finset

namespace Erdos208

/-- The sequence of squarefree numbers, denoted by `s` as in Erdős problem 208. -/
noncomputable abbrev sSeq : ℕ → ℕ := Nat.nth Squarefree

lemma squarefree_infinite_set : {n : ℕ | Squarefree n}.Infinite :=
  Nat.squarefree_infinite

lemma sSeq_strictMono : StrictMono sSeq :=
  Nat.nth_strictMono squarefree_infinite_set

lemma sSeq_squarefree (n : ℕ) : Squarefree (sSeq n) :=
  Nat.nth_mem_of_infinite squarefree_infinite_set n

lemma sSeq_pos (n : ℕ) : 0 < sSeq n := by
  by_contra h
  have h0 : sSeq n = 0 := Nat.le_zero.1 (not_lt.1 h)
  have hsq : Squarefree 0 := h0 ▸ sSeq_squarefree n
  exact not_squarefree_zero hsq

lemma not_squarefree_of_between {n m : ℕ} (h1 : sSeq n < m) (h2 : m < sSeq (n + 1)) :
    ¬ Squarefree m := by
  intro hm
  have h_eq : sSeq (Nat.count Squarefree m) = m := Nat.nth_count hm
  rw [← h_eq] at h1 h2
  have hc1 : n < Nat.count Squarefree m := sSeq_strictMono.lt_iff_lt.1 h1
  have hc2 : Nat.count Squarefree m < n + 1 := sSeq_strictMono.lt_iff_lt.1 h2
  omega

/-- Every non-squarefree number `m` is divisible by `p^2` for some prime `p`. -/
lemma exists_prime_sq_dvd_of_not_squarefree {m : ℕ} (hm : ¬ Squarefree m) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hm
  push Not at hm
  obtain ⟨p, hp, hdvd⟩ := hm
  exact ⟨p, hp, by simpa [sq] using hdvd⟩

/-- If `d > h`, then at most one element of `Ioc x (x + h)` is divisible by `d`. -/
lemma eq_of_dvd_Ioc {x h d m₁ m₂ : ℕ} (hd : h < d)
    (hm₁ : m₁ ∈ Ioc x (x + h)) (hm₂ : m₂ ∈ Ioc x (x + h))
    (hd₁ : d ∣ m₁) (hd₂ : d ∣ m₂) : m₁ = m₂ := by
  rw [mem_Ioc] at hm₁ hm₂
  obtain ⟨k₁, rfl⟩ := hd₁
  obtain ⟨k₂, rfl⟩ := hd₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle : d * (k₁ + 1) ≤ d * k₂ := Nat.mul_le_mul_left d hlt
    nlinarith
  · rfl
  · have hle : d * (k₂ + 1) ≤ d * k₁ := Nat.mul_le_mul_left d hgt
    nlinarith

/-- Any element `m ∈ Ioc x (x + h)` divisible by `d` has quotient `m / d ∈ Icc (x / d + 1) ((x + h) / d)`. -/
lemma div_mem_Icc_of_dvd {x h d m : ℕ} (hd : 0 < d) (hm : m ∈ Ioc x (x + h)) (hdvd : d ∣ m) :
    m / d ∈ Icc (x / d + 1) ((x + h) / d) := by
  rw [mem_Ioc] at hm
  rw [mem_Icc]
  obtain ⟨k, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left k hd]
  constructor
  · have hlt : x / d < k := Nat.div_lt_of_lt_mul (by linarith)
    omega
  · exact (Nat.le_div_iff_mul_le hd).2 (by linarith)

/-- The number of multiples of `d > 0` in `Ioc x (x + h)` is at most `h / d + 1`. -/
lemma card_multiples_Ioc_le (x h d : ℕ) (hd : 0 < d) :
    ((Ioc x (x + h)).filter (fun m => d ∣ m)).card ≤ h / d + 1 := by
  have hinj : Set.InjOn (fun m => m / d) ((Ioc x (x + h)).filter (fun m => d ∣ m)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    rw [mem_coe, mem_filter] at hm₁ hm₂
    rw [← Nat.mul_div_cancel' hm₁.2, heq, Nat.mul_div_cancel' hm₂.2]
  have hmaps : ∀ m ∈ (Ioc x (x + h)).filter (fun m => d ∣ m),
      m / d ∈ Icc (x / d + 1) ((x + h) / d) := by
    intro m hm
    rw [mem_filter] at hm
    exact div_mem_Icc_of_dvd hd hm.1 hm.2
  have hcard := card_le_card_of_injOn (fun m => m / d) hmaps hinj
  rw [Nat.card_Icc] at hcard
  have hx : x < d * (x / d + 1) := Nat.lt_mul_div_succ x hd
  have hh : h < d * (h / d + 1) := Nat.lt_mul_div_succ h hd
  have hxh : (x + h) / d < x / d + h / d + 2 :=
    Nat.div_lt_of_lt_mul (by linarith)
  have hpos : 0 ≤ h / d := Nat.zero_le _
  omega

/-- Every prime `p ≤ M` belongs to `{2, 3, 5} ∪ Icc 7 M`. -/
lemma prime_mem_small_or_Icc {p M : ℕ} (hp : p.Prime) (hpM : p ≤ M) :
    p ∈ ({2, 3, 5} : Finset ℕ) ∪ Icc 7 M := by
  rw [mem_union, mem_insert, mem_insert, mem_singleton, mem_Icc]
  have hp2 : 2 ≤ p := hp.two_le
  by_cases h7 : 7 ≤ p
  · exact Or.inr ⟨h7, hpM⟩
  · interval_cases p
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exfalso; revert hp; decide
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exfalso; revert hp; decide

/-- Exact telescoping identity `∑ k ∈ Ico 7 n, (1 / (k - 1) - 1 / k) ≤ 1 / 6`. -/
lemma sum_telescope_Ico_seven (n : ℕ) (hn : 7 ≤ n) :
    ∑ k ∈ Ico 7 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 6 - 1 / ((n : ℝ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, ih]
    push_cast
    ring

/-- Telescoping bound `∑ k ∈ Ico 7 n, 1 / (k : ℝ)^2 ≤ 1 / 6`. -/
lemma sum_inv_sq_Ico_seven_le (n : ℕ) :
    ∑ k ∈ Ico 7 n, (1 / (k : ℝ) ^ 2) ≤ 1 / 6 := by
  by_cases hn : 7 ≤ n
  · calc ∑ k ∈ Ico 7 n, (1 / (k : ℝ) ^ 2)
      _ ≤ ∑ k ∈ Ico 7 n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          rw [mem_Ico] at hk
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (7 : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk.1
            linarith
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          rw [div_sub_div _ _ (ne_of_gt hk1) (ne_of_gt hk0)]
          have hnum : (1 : ℝ) * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 := by ring
          rw [hnum]
          refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk0) ?_
          nlinarith
      _ = 1 / 6 - 1 / ((n : ℝ) - 1) := sum_telescope_Ico_seven n hn
      _ ≤ 1 / 6 := by
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
            linarith
          have : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := div_nonneg zero_le_one (le_of_lt hn1)
          linarith
  · have hlt : ¬ 7 < n := by omega
    rw [Ico_eq_empty hlt, sum_empty]
    norm_num

/-- Telescoping bound on `Icc 7 M`: `∑ k ∈ Icc 7 M, 1 / (k : ℝ)^2 ≤ 1 / 6`. -/
lemma sum_inv_sq_Icc_seven_le (M : ℕ) :
    ∑ k ∈ Icc 7 M, (1 / (k : ℝ) ^ 2) ≤ 1 / 6 := by
  rw [← Ico_add_one_right_eq_Icc]
  exact sum_inv_sq_Ico_seven_le (M + 1)

/-- The set of small prime-square candidates `{2, 3, 5} ∪ Icc 7 (h / 5)`. -/
def smallPrimeCandidates (h : ℕ) : Finset ℕ :=
  ({2, 3, 5} : Finset ℕ) ∪ Icc 7 (h / 5)

/-- The subset of `Ioc x (x + h)` not divisible by `p^2` for any `p ∈ smallPrimeCandidates h`. -/
def goodIntervalElements (x h : ℕ) : Finset ℕ :=
  (Ioc x (x + h)).filter (fun m => ∀ p ∈ smallPrimeCandidates h, ¬ (p ^ 2 ∣ m))

lemma card_badIntervalElements_le (x h : ℕ) (hh : 100 ≤ h) :
    ((Ioc x (x + h)).filter (fun m => ∃ p ∈ smallPrimeCandidates h, p ^ 2 ∣ m)).card ≤ 4 * h / 5 := by
  have hsub : (Ioc x (x + h)).filter (fun m => ∃ p ∈ smallPrimeCandidates h, p ^ 2 ∣ m) ⊆
      (smallPrimeCandidates h).biUnion (fun p => (Ioc x (x + h)).filter (fun m => p ^ 2 ∣ m)) := by
    intro m hm
    rw [mem_filter] at hm
    rw [mem_biUnion]
    obtain ⟨p, hp, hdvd⟩ := hm.2
    exact ⟨p, hp, mem_filter.2 ⟨hm.1, hdvd⟩⟩
  have hcard1 := card_le_card hsub
  have hcard2 := card_biUnion_le (s := smallPrimeCandidates h)
    (t := fun p => (Ioc x (x + h)).filter (fun m => p ^ 2 ∣ m))
  have hpos : ∀ p ∈ smallPrimeCandidates h, 0 < p ^ 2 := by
    intro p hp
    rw [smallPrimeCandidates, mem_union, mem_insert, mem_insert, mem_singleton, mem_Icc] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨h7, _⟩ <;> positivity
  have hsum : ∑ p ∈ smallPrimeCandidates h, ((Ioc x (x + h)).filter (fun m => p ^ 2 ∣ m)).card ≤
      ∑ p ∈ smallPrimeCandidates h, (h / p ^ 2 + 1) :=
    sum_le_sum fun p hp => card_multiples_Ioc_le x h (p ^ 2) (hpos p hp)
  have hreal : ((∑ p ∈ smallPrimeCandidates h, (h / p ^ 2 + 1) : ℕ) : ℝ) ≤ 4 * (h : ℝ) / 5 := by
    push_cast
    have hsplit : ∑ p ∈ smallPrimeCandidates h, (((h / p ^ 2 : ℕ) : ℝ) + 1) ≤
        ∑ p ∈ ({2, 3, 5} : Finset ℕ), ((h : ℝ) / (p : ℝ) ^ 2 + 1) +
        ∑ p ∈ Icc 7 (h / 5), ((h : ℝ) / (p : ℝ) ^ 2 + 1) := by
      calc ∑ p ∈ smallPrimeCandidates h, (((h / p ^ 2 : ℕ) : ℝ) + 1)
        _ ≤ ∑ p ∈ smallPrimeCandidates h, ((h : ℝ) / (p : ℝ) ^ 2 + 1) := by
            refine sum_le_sum fun p _ => add_le_add ?_ le_rfl
            exact (Nat.cast_div_le (m := h) (n := p ^ 2)).trans (by simp)
        _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), ((h : ℝ) / (p : ℝ) ^ 2 + 1) +
            ∑ p ∈ Icc 7 (h / 5), ((h : ℝ) / (p : ℝ) ^ 2 + 1) := by
            rw [smallPrimeCandidates, sum_union]
            rw [disjoint_left]
            intro p hp1 hp2
            rw [mem_insert, mem_insert, mem_singleton] at hp1
            rw [mem_Icc] at hp2
            omega
    have hsmall : ∑ p ∈ ({2, 3, 5} : Finset ℕ), ((h : ℝ) / (p : ℝ) ^ 2 + 1) =
        (h : ℝ) * (1 / 4 + 1 / 9 + 1 / 25) + 3 := by
      simp [sum_insert, sum_singleton]
      ring
    have hlarge : ∑ p ∈ Icc 7 (h / 5), ((h : ℝ) / (p : ℝ) ^ 2 + 1) ≤
        (h : ℝ) * (1 / 6) + (h : ℝ) / 5 := by
      rw [sum_add_distrib]
      have h1 : ∑ p ∈ Icc 7 (h / 5), (h : ℝ) / (p : ℝ) ^ 2 =
          (h : ℝ) * ∑ p ∈ Icc 7 (h / 5), (1 / (p : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => by ring
      rw [h1]
      have h2 : (h : ℝ) * ∑ p ∈ Icc 7 (h / 5), (1 / (p : ℝ) ^ 2) ≤ (h : ℝ) * (1 / 6) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_seven_le (h / 5)) (Nat.cast_nonneg h)
      have h3 : ∑ p ∈ Icc 7 (h / 5), (1 : ℝ) ≤ (h : ℝ) / 5 := by
        simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        have hdiv : ((h / 5 : ℕ) : ℝ) ≤ (h : ℝ) / 5 := Nat.cast_div_le
        have hsub_le : ((h / 5 + 1 - 7 : ℕ) : ℝ) ≤ ((h / 5 : ℕ) : ℝ) := by
          exact Nat.cast_le.2 (by omega)
        linarith
      linarith
    have hh_real : (100 : ℝ) ≤ (h : ℝ) := Nat.cast_le.2 hh
    linarith
  have hnat : ∑ p ∈ smallPrimeCandidates h, (h / p ^ 2 + 1) ≤ 4 * h / 5 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    have hmul : (((∑ p ∈ smallPrimeCandidates h, (h / p ^ 2 + 1) : ℕ) : ℝ)) * 5 ≤ 4 * (h : ℝ) := by
      linarith
    exact_mod_cast hmul
  omega

lemma card_goodIntervalElements_ge (x h : ℕ) (hh : 100 ≤ h) :
    h / 5 ≤ (goodIntervalElements x h).card := by
  have hpart := card_filter_add_card_filter_not
    (s := Ioc x (x + h)) (p := fun m => ∀ p ∈ smallPrimeCandidates h, ¬ (p ^ 2 ∣ m))
  have hneg : (Ioc x (x + h)).filter (fun m => ¬ ∀ p ∈ smallPrimeCandidates h, ¬ (p ^ 2 ∣ m)) =
      (Ioc x (x + h)).filter (fun m => ∃ p ∈ smallPrimeCandidates h, p ^ 2 ∣ m) := by
    ext m
    simp [mem_filter]
  rw [hneg, Nat.card_Ioc, add_tsub_cancel_left] at hpart
  have hbad := card_badIntervalElements_le x h hh
  unfold goodIntervalElements
  omega

lemma exists_large_prime_sq_of_mem_good {x h m : ℕ}
    (hnsq : ∀ k ∈ Ioc x (x + h), ¬ Squarefree k)
    (hm : m ∈ goodIntervalElements x h) :
    ∃ p : ℕ, p.Prime ∧ h / 5 < p ∧ p ^ 2 ∣ m ∧ p ^ 2 ≤ x + h := by
  rw [goodIntervalElements, mem_filter] at hm
  obtain ⟨p, hp, hdvd⟩ := exists_prime_sq_dvd_of_not_squarefree (hnsq m hm.1)
  have hp_gt : h / 5 < p := by
    by_contra hle
    push Not at hle
    exact hm.2 p (prime_mem_small_or_Icc hp hle) hdvd
  rw [mem_Ioc] at hm
  have hm_pos : 0 < m := by omega
  have hp_le : p ^ 2 ≤ x + h := le_trans (Nat.le_of_dvd hm_pos hdvd) hm.1.2
  exact ⟨p, hp, hp_gt, hdvd, hp_le⟩

/-- **Prime-Square Sieve Extraction Theorem**:
If `Ioc x (x + h)` (`100 ≤ h`) contains no squarefree integers, then there exists a finite set `P`
of at least `h / 5` distinct primes `p > h / 5` with `p^2 ≤ x + h`, each having a multiple of `p^2`
in `Ioc x (x + h)`. -/
theorem extract_large_prime_divisors (x h : ℕ) (hh : 100 ≤ h)
    (hnsq : ∀ k ∈ Ioc x (x + h), ¬ Squarefree k) :
    ∃ P : Finset ℕ, h / 5 ≤ P.card ∧
      (∀ p ∈ P, p.Prime ∧ h / 5 < p ∧ p ^ 2 ≤ x + h) ∧
      (∀ p ∈ P, ∃ m ∈ Ioc x (x + h), p ^ 2 ∣ m) := by
  classical
  let f : ℕ → ℕ := fun m =>
    if hm : m ∈ goodIntervalElements x h then
      (exists_large_prime_sq_of_mem_good hnsq hm).choose
    else 0
  have hf_spec : ∀ m (hm : m ∈ goodIntervalElements x h),
      (f m).Prime ∧ h / 5 < f m ∧ (f m) ^ 2 ∣ m ∧ (f m) ^ 2 ≤ x + h := by
    intro m hm
    dsimp [f]
    rw [dif_pos hm]
    exact (exists_large_prime_sq_of_mem_good hnsq hm).choose_spec
  have hinj : Set.InjOn f (goodIntervalElements x h) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [mem_coe] at hm₁ hm₂
    have h₁ := hf_spec m₁ hm₁
    have h₂ := hf_spec m₂ hm₂
    rw [← heq] at h₂
    have hsq_gt : h < (f m₁) ^ 2 := by
      have : 20 ≤ h / 5 := by omega
      nlinarith [h₁.2.1, Nat.div_add_mod h 5, Nat.mod_lt h (by norm_num : 0 < 5)]
    rw [goodIntervalElements, mem_filter] at hm₁ hm₂
    exact eq_of_dvd_Ioc hsq_gt hm₁.1 hm₂.1 h₁.2.2.1 h₂.2.2.1
  refine ⟨(goodIntervalElements x h).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact card_goodIntervalElements_ge x h hh
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have hspec := hf_spec m hm
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have hspec := hf_spec m hm
    rw [goodIntervalElements, mem_filter] at hm
    exact ⟨m, hm.1, hspec.2.2.1⟩

/-- **Dyadic Pigeonhole Lemma**:
Any finite set `P ⊆ Icc 1 M` can be covered by `K = Nat.log 2 M + 1` dyadic intervals
`[2^k, 2^(k+1))`, so some dyadic interval `[N, 2N)` contains at least `P.card / K` elements of `P`. -/
lemma extract_dyadic_subset (P : Finset ℕ) (M : ℕ) (hPM : ∀ p ∈ P, 1 ≤ p ∧ p ≤ M) :
    ∃ k ∈ range (Nat.log 2 M + 1),
      P.card ≤ (Nat.log 2 M + 1) * (P.filter (fun p => 2 ^ k ≤ p ∧ p < 2 ^ (k + 1))).card := by
  let K := Nat.log 2 M + 1
  have hsub : P ⊆ (range K).biUnion (fun k => P.filter (fun p => 2 ^ k ≤ p ∧ p < 2 ^ (k + 1))) := by
    intro p hp
    rw [mem_biUnion]
    have hp_bounds := hPM p hp
    refine ⟨Nat.log 2 p, ?_, ?_⟩
    · rw [mem_range]
      have hlog : Nat.log 2 p ≤ Nat.log 2 M := Nat.log_mono_right hp_bounds.2
      omega
    · rw [mem_filter]
      refine ⟨hp, ?_, ?_⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) p
  have hcard : P.card ≤ ∑ k ∈ range K, (P.filter (fun p => 2 ^ k ≤ p ∧ p < 2 ^ (k + 1))).card :=
    le_trans (card_le_card hsub) (card_biUnion_le)
  by_contra hcontra
  push Not at hcontra
  have hsum_lt : ∑ k ∈ range K, K * (P.filter (fun p => 2 ^ k ≤ p ∧ p < 2 ^ (k + 1))).card <
      ∑ k ∈ range K, P.card := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun k hk => hcontra k hk
  rw [← mul_sum, sum_const, card_range, smul_eq_mul] at hsum_lt
  nlinarith

end Erdos208
