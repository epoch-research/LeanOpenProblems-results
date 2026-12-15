import FormalConjecturesUtil

/-!
# Counting for diagonal Ramsey numbers

The first-moment bound by counting restrictions of colourings on `Finset (Fin n)`.
-/

open Combinatorics Finset Filter
open scoped Topology

namespace Erdos812

local notation "R" => hypergraphRamsey 2

/-- The defining predicate for the graph case, with the order as final argument. -/
def Forces (k m : ℕ) : Prop :=
  ∀ c : Finset (Fin m) → Bool, ∃ S : Finset (Fin m), S.card = k ∧
    ∃ b : Bool, ∀ e ⊆ S, e.card = 2 → c e = b

theorem forces_nonempty (k : ℕ) : {m | Forces k m}.Nonempty := by
  refine ⟨(k+k).choose k, ?_⟩
  intro c
  rcases Diagonal.hasRamseyProperty_choose k k c univ (by simp) with
    ⟨S, _, hs, he⟩ | ⟨S, _, hs, he⟩
  · exact ⟨S, hs, false, he⟩
  · exact ⟨S, hs, true, he⟩

theorem forces_R (k : ℕ) : Forces k (R k) := Nat.sInf_mem (forces_nonempty k)

theorem self_le_R (k : ℕ) : k ≤ R k := le_hypergraphRamsey 2 k (forces_nonempty k)

theorem not_forces_of_lt_R {k m : ℕ} (h : m < R k) : ¬Forces k m :=
  fun hm => (Nat.not_le_of_lt h) (Nat.sInf_le (s := {m | Forces k m}) hm)

theorem forces_mono {k m n : ℕ} (h : Forces k m) (hmn : m ≤ n) : Forces k n := by
  intro c
  let i := Fin.castLEEmb hmn
  obtain ⟨s, hs, b, hb⟩ := h (fun e => c (e.map i))
  refine ⟨s.map i, by simpa, b, ?_⟩
  intro e he hc
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp he
  exact hb u hu (by simpa using hc)

theorem lt_R_of_not_forces {k m : ℕ} (h : ¬Forces k m) : m < R k :=
  lt_of_not_ge fun hle => h (forces_mono (forces_R k) hle)

/-- For a prescribed value on a set of inputs, the number of admissible
functions to `Bool` is at most the number of ways of filling in the rest. -/
private theorem count_restriction {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : Bool) :
    #{f : α → Bool | ∀ a ∈ s, f a = b} ≤ 2 ^ (Fintype.card α - s.card) := by
  let t := univ \ s
  have hc : t.card = Fintype.card α - s.card := by
    rw [show t = univ \ s from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
  have ht : #(univ : Finset (↥t → Bool)) = 2 ^ (Fintype.card α - s.card) := by
    simp [hc]
  rw [← ht]
  refine card_le_card_of_injOn (fun f (a : ↥t) => f a) (fun f _ => mem_univ _) ?_
  intro f hf g hg hfg
  funext a
  by_cases ha : a ∈ s
  · exact ((mem_filter.mp hf).2 a ha).trans ((mem_filter.mp hg).2 a ha).symm
  · exact congrFun hfg (⟨a, by simp [t, ha]⟩ : ↥t)

/-- Counting pairs of a colour and a monochromatic set covers all colourings. -/
theorem ramsey_count (k : ℕ) : 2 ^ k.choose 2 ≤ 2 * (R k).choose k := by
  classical
  let V := Fin (R k)
  let n := Fintype.card (Finset V)
  let U := (univ : Finset V).powersetCard k
  let A (s : Finset V) (b : Bool) : Finset (Finset V → Bool) :=
    {c : Finset V → Bool | ∀ e ∈ s.powersetCard 2, c e = b}
  have hcov : (univ : Finset (Finset V → Bool)) ⊆ U.biUnion (fun s => univ.biUnion (A s)) := by
    intro c _
    obtain ⟨s, hs, b, hb⟩ := forces_R k c
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs⟩,
      mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
    intro e he
    exact hb e (mem_powersetCard.mp he).1 (mem_powersetCard.mp he).2
  have hc : U.card = (R k).choose k := by simp [V, U]
  have aux : 2^n ≤ 2 * (R k).choose k * 2^(n - k.choose 2) := calc
    2^n = #(univ : Finset (Finset V → Bool)) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    _ ≤ _ := card_le_card hcov
    _ ≤ ∑ s ∈ U, #(univ.biUnion (A s)) := card_biUnion_le
    _ ≤ ∑ _s ∈ U, ∑ _b : Bool, 2^(n - k.choose 2) := by
      refine sum_le_sum fun s hs => card_biUnion_le.trans (sum_le_sum fun b _ => ?_)
      have hsc := (mem_powersetCard.mp hs).2
      simpa only [A, n, card_powersetCard, hsc] using count_restriction (s.powersetCard 2) b
    _ = 2 * (R k).choose k * 2^(n - k.choose 2) := by simp [hc]; ring
  have hkn : k.choose 2 ≤ n := by
    obtain ⟨s, hs, _⟩ := forces_R k (fun _ => true)
    simpa only [card_powersetCard, hs] using card_le_univ (s.powersetCard 2)
  have h : 2^n = (2^k.choose 2 : ℕ) * 2^(n - k.choose 2) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [h] at aux
  exact le_of_mul_le_mul_right aux (by positivity)

private lemma choose2_exp (k : ℕ) : 2 * k.choose 2 + k = k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- In a convenient form for comparison with geometric progressions. -/
theorem factorial_bound (k : ℕ) :
    (k.factorial : ℝ) * (2:ℝ)^k.choose 2 ≤ 2 * (R k : ℝ)^k := by
  have h : k.factorial * 2^k.choose 2 ≤ 2 * (R k)^k := calc
    _ ≤ k.factorial * (2 * (R k).choose k) := Nat.mul_le_mul_left _ (ramsey_count k)
    _ = 2 * (R k).descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow _ _)
  exact_mod_cast h

/-- The multiplicative factor in the elementary lower bound grows without bound. -/
theorem eventual_geometric (C : ℝ) (_hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, C * (Real.sqrt 2)^k < (R k : ℝ) := by
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (C * Real.sqrt 2)
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with k hk
  have hfact : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hs : 2 * (C * Real.sqrt 2) ^ k < (k.factorial : ℝ) := by
    linarith [(div_lt_iff₀ hfact).mp hk]
  have hpow : (Real.sqrt 2 ^ k) ^ k = Real.sqrt 2 ^ k * 2 ^ k.choose 2 := by
    rw [← pow_mul, ← choose2_exp, pow_add, pow_mul, Real.sq_sqrt (by norm_num)]
    ring
  by_contra! h
  have hcmp := pow_le_pow_left₀ (Nat.cast_nonneg (R k) : (0 : ℝ) ≤ R k) h k
  have hbad : (k.factorial : ℝ) * 2^k.choose 2 ≤
      (2 * (C * Real.sqrt 2)^k) * 2^k.choose 2 := calc
    _ ≤ 2 * (R k : ℝ)^k := factorial_bound k
    _ ≤ 2 * (C * Real.sqrt 2 ^ k)^k := mul_le_mul_of_nonneg_left hcmp (by norm_num)
    _ = _ := by rw [mul_pow, hpow, mul_pow]; ring
  exact (not_lt.mpr hbad) (mul_lt_mul_of_pos_right hs (by positivity))

/-- Consecutive ratios exceed √2 at arbitrarily large indices. -/
theorem frequently_ratio_gt_sqrt_two :
    ∃ᶠ k : ℕ in atTop, Real.sqrt 2 < (R (k+1) : ℝ) / (R k : ℝ) := by
  by_contra h
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((not_frequently.mp h).and (eventually_ge_atTop 1))
  have hbound : ∀ k ≥ k₀, (R k : ℝ) ≤ (R k₀ : ℝ) * Real.sqrt 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      apply le_mul_of_one_le_right (by positivity)
      apply one_le_pow₀
      exact Real.one_le_sqrt.mpr (by norm_num)
    | succ k hk ih =>
      have hp : (0 : ℝ) < R k := by
        exact_mod_cast (show 0 < R k from ((hk₀ k hk).2.trans (self_le_R k)))
      calc
        (R (k+1) : ℝ) ≤ Real.sqrt 2 * R k := (div_le_iff₀ hp).mp (le_of_not_gt (hk₀ k hk).1)
        _ ≤ _ := by
          rw [pow_succ, ← mul_assoc, mul_comm _ (Real.sqrt 2)]
          exact mul_le_mul_of_nonneg_left ih (by positivity)
  obtain ⟨k, hk, hlt⟩ := ((eventually_ge_atTop k₀).and
      (eventual_geometric (R k₀) (by positivity))).exists
  exact hlt.not_ge (hbound k hk)

end Erdos812
