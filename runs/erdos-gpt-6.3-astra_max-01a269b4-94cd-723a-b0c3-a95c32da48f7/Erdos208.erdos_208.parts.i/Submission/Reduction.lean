import FormalConjecturesUtil

/-!
# A finite counting problem sufficient for squarefree gaps

`hits X H` counts the elements of `(X, X + H]` divisible by `p^2` with
`p > H / 16` prime. The smaller squares cost at most `13 H / 16`.
-/

open Finset Filter Asymptotics

namespace Erdos208

noncomputable def hits (X H : ℕ) : Finset ℕ := by
  classical
  exact (Ioc X (X + H)).filter fun y => ∃ p : ℕ, p.Prime ∧ H / 16 < p ∧ p * p ∣ y

theorem mem_hits {X H y : ℕ} :
    y ∈ hits X H ↔ X < y ∧ y ≤ X + H ∧ ∃ p : ℕ, p.Prime ∧ H / 16 < p ∧ p * p ∣ y := by
  simp only [hits, mem_filter, mem_Ioc, and_assoc]

private lemma multiples (X H q : ℕ) :
    #{y ∈ Ioc X (X + H) | q ∣ y} ≤ H / q + 1 := by
  have hsum : #{y ∈ Ioc 0 X | q ∣ y} + #{y ∈ Ioc X (X + H) | q ∣ y} =
      #{y ∈ Ioc 0 (X + H) | q ∣ y} := by
    rw [← card_union_of_disjoint, ← filter_union,
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) (Nat.le_add_right X H)]
    apply disjoint_filter_filter
    simp
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hsum
  have := Nat.add_div_le_div_add_div_add_one X H q
  omega

/-- A telescoping majorant after the term with divisor 2. -/
private lemma sq_term (H n : ℕ) :
    H / ((n + 2) * (n + 2)) + H / (n + 2) ≤ H / (n + 1) := by
  have h : H / ((n + 2) * (n + 2)) * (n + 1) ≤ H / (n + 2) := by
    rw [← Nat.div_div_eq_div_mul]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ (n + 1))) (Nat.div_mul_le_self _ _)
  rw [Nat.le_div_iff_mul_le (by omega : 0 < n + 1), add_mul]
  apply le_trans (Nat.add_le_add_right h _)
  refine le_trans (le_of_eq ?_) (Nat.div_mul_le_self H (n + 2))
  ring

private lemma sq_sum (H D : ℕ) :
    4 * (∑ i ∈ range D, H / ((i + 2) * (i + 2))) ≤ 3 * H := by
  cases D with
  | zero => simp
  | succ D =>
    suffices 4 * (∑ i ∈ range (D + 1), H / ((i + 2) * (i + 2))) +
        4 * (H / (D + 2)) ≤ 3 * H by omega
    induction D with
    | zero => simp; omega
    | succ D ih =>
      rw [sum_range_succ]
      have h := sq_term H (D + 1)
      rw [show D + 1 + 1 = D + 2 from rfl] at h
      omega

/-- Any interval of length `H` containing no squarefree has at least `3H/16`
large-square hits. This does not require any lower bound on `X`. -/
theorem le_hits {X H : ℕ} (h : ∀ y ∈ Ioc X (X + H), ¬ Squarefree y) :
    3 * H ≤ 16 * #(hits X H) := by
  let D := H / 16
  let F (i : ℕ) := (Ioc X (X + H)).filter (fun y => (i + 2) * (i + 2) ∣ y)
  have cover : Ioc X (X + H) ⊆ (range D).biUnion F ∪ hits X H := by
    intro y hy
    have hh := h y hy
    rw [Nat.squarefree_iff_prime_squarefree] at hh
    push Not at hh
    obtain ⟨p, hp, hpy⟩ := hh
    rcases le_or_gt p D with hsmall | hlarge
    · have hp2 := hp.two_le
      apply mem_union.mpr ∘ Or.inl
      refine mem_biUnion.mpr ⟨p - 2, mem_range.mpr (by omega), ?_⟩
      exact mem_filter.mpr ⟨hy, by rwa [Nat.sub_add_cancel hp2]⟩
    · exact mem_union.mpr <| Or.inr <| mem_hits.mpr
        ⟨(mem_Ioc.mp hy).1, (mem_Ioc.mp hy).2, p, hp, hlarge, hpy⟩
  have hcard : H ≤ (∑ i ∈ range D, (H / ((i + 2) * (i + 2)) + 1)) + #(hits X H) := calc
    H = #(Ioc X (X + H)) := by simp
    _ ≤ #((range D).biUnion F ∪ hits X H) := card_le_card cover
    _ ≤ #((range D).biUnion F) + #(hits X H) := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_biUnion_le.trans <|
      sum_le_sum fun i _ => multiples X H ((i + 2) * (i + 2))) _
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at hcard
  have := sq_sum H D
  omega

theorem sqfree_in_interval {X H : ℕ} (h : 16 * #(hits X H) < 3 * H) :
    ∃ y ∈ Ioc X (X + H), Squarefree y := by
  by_contra! hc
  exact h.not_ge (le_hits hc)

theorem infinite_squarefree : (Set.ofPred (Squarefree : ℕ → Prop)).Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp => Nat.Prime.prime hp |>.squarefree

/-- Convert finite interval existence to a bound on consecutive values of `Nat.nth`. -/
theorem gap_bound_of_intervals {ε : ℝ} (hε : 0 < ε) {k C H₀ : ℕ}
    (hk : 1 ≤ ε * k)
    (h : ∀ H ≥ H₀, ∀ X ≤ H ^ k, ∃ y ∈ Ioc X (X + C * H), Squarefree y) :
    (fun n => (Nat.nth Squarefree (n + 1) - Nat.nth Squarefree n : ℝ))
      =O[atTop] (fun n => (Nat.nth Squarefree n : ℝ) ^ ε) := by
  apply IsBigO.of_bound (2 * C)
  have hmono := Nat.nth_strictMono infinite_squarefree
  filter_upwards [hmono.tendsto_atTop.eventually (eventually_gt_atTop (H₀ ^ k))] with n hn
  let X := Nat.nth (Squarefree : ℕ → Prop) n
  have hx : H₀ ^ k < X := hn
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  let H := ⌈(X : ℝ) ^ ε⌉₊
  have hX : X ≤ H ^ k := by
    have h' : (X : ℝ) ≤ (H : ℝ) ^ k := calc
      (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (X : ℝ) ^ (ε * k) := Real.rpow_le_rpow_of_exponent_le hx' hk
      _ = ((X : ℝ) ^ ε) ^ k := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) k
    exact_mod_cast h'
  have hH : H₀ ≤ H := by
    by_contra! hlt
    exact hx.not_ge (hX.trans (Nat.pow_le_pow_left hlt.le k))
  obtain ⟨y, hy, hy'⟩ := h H hH X hX
  have hnext : Nat.nth Squarefree (n + 1) ≤ X + C * H := by
    refine le_trans (le_of_not_gt fun hylt => ?_) (mem_Ioc.mp hy).2
    exact (mem_Ioc.mp hy).1.not_ge (Nat.le_nth_of_lt_nth_succ hylt hy')
  have hl : (X : ℝ) ≤ Nat.nth Squarefree (n + 1) := by
    exact_mod_cast (hmono (Nat.lt_succ_self n)).le
  have hr : (Nat.nth Squarefree (n + 1) : ℝ) ≤ (X : ℝ) + (C : ℝ) * H := by
    exact_mod_cast hnext
  have hceil : (H : ℝ) ≤ 2 * (X : ℝ) ^ ε := by
    have h1 := Real.one_le_rpow hx' hε.le
    have h2 : (H : ℝ) < (X : ℝ) ^ ε + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact (sub_le_iff_le_add'.mpr hr).trans (by
    simpa only [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg C))

/-- It suffices to rule out a positive proportion of large-square hits when `X`
is bounded by an arbitrary fixed power of the length. -/
theorem gaps_of_few_hits
    (h : ∀ k : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ X ≤ H ^ k, 16 * #(hits X H) < 3 * H) :
    ∀ ε > (0 : ℝ),
      (fun n => (Nat.nth Squarefree (n + 1) - Nat.nth Squarefree n : ℝ))
        =O[atTop] (fun n => (Nat.nth Squarefree n : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨H₀, h₀⟩ := h k
  refine gap_bound_of_intervals (k := k) (C := 1) (H₀ := H₀) hε ?_ ?_
  · rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hk).le
  intro H hH X hX
  rw [one_mul]
  exact sqfree_in_interval (h₀ H hH X hX)

end Erdos208
