import Submission.Reduction

/-!
# Local bounds for a hypothetical counterexample to Erdős 3

Use a record over *all* interval lengths, with a logarithmic weight of
exponent `1 + 1/r`. This avoids any rounding loss in the local estimate:
it holds for every progression length between `1` and `N`, not just powers
of four. The final density increment criterion uses only natural numbers.
-/

namespace Erdos3

open Set.IsAPOfLengthFree

/-- Indices (starting at one) of the hits of a progression in `S`. -/
def hits (S : Finset ℕ) (a d m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter fun j ↦ a + (j - 1) * d ∈ S

/-- Restricting to any nonconstant progression preserves `k`-AP-freeness. -/
theorem hits_free {S : Finset ℕ} {k d : ℕ} (hk : 1 < k)
    (hf : ¬ Run S k) (hd : 0 < d) (a m : ℕ) :
    (hits S a d m : Set ℕ).IsAPOfLengthFree k := by
  rw [free_iff hk]
  rintro ⟨b, e, he, h⟩
  have hb : 1 ≤ b := by
    have h0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (h 0 (by omega))).1).1
    simpa using h0
  refine hf ⟨a + (b-1)*d, e*d, Nat.mul_pos he hd, ?_⟩
  intro i hi
  have h1 := (Finset.mem_filter.mp (h i hi)).2
  rw [show b + i * e - 1 = (b-1) + i * e by omega, add_mul, mul_assoc, ← add_assoc] at h1
  exact h1

/-- Logarithmic weight raised to the `r`-th power. -/
def logWeight (r N : ℕ) : ℕ := (Nat.log 4 N + 1) ^ (r+1)

/-- In terms of densities the bound is
`|S ∩ P| / m ≤ (|S| / N) * ((1 + log₄ N) / (1 + log₄ m))^(1+1/r)`,
where the logarithms are rounded down. -/
def Spread (r N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d m : ℕ, 0 < d → 0 < m → m ≤ N →
    logWeight r m * (N * (hits S a d m).card)^r ≤ logWeight r N * (m * S.card)^r

private noncomputable def score (k r N : ℕ) : ℝ :=
  (logWeight r N : ℝ) * ((maxCard k N : ℝ) / N)^r

private theorem unbounded_score {k r : ℕ} (hr : 0 < r)
    (h : ¬ Summable (extremal k)) : ¬ BddAbove (Set.range (score k r)) := by
  rintro ⟨c, hc⟩
  let p := ((r+1 : ℕ) : ℝ) / r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hp : 1 < p := by
    unfold p
    rw [lt_div_iff₀ hr', one_mul]
    exact_mod_cast Nat.lt_succ_self r
  have hs : Summable fun n : ℕ ↦ (1 : ℝ) / ((n+1 : ℕ) : ℝ)^p :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  let C := max 1 c
  have hC : 1 ≤ C := le_max_left _ _
  have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine h (.of_nonneg_of_le (extremal_nonneg k) ?_ (hs.mul_left C))
  intro n
  have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hpow : (((n+1 : ℕ) : ℝ)^p)^r = ((n+1 : ℕ) : ℝ)^(r+1) := by
    rw [← Real.rpow_mul_natCast hn.le, show p * (r:ℝ) = ((r+1 : ℕ) : ℝ) from
      div_mul_cancel₀ _ hr'.ne', Real.rpow_natCast]
  have hle : score k r (4^n) ≤ C^r :=
    le_trans (hc (Set.mem_range_self _))
      (le_trans (le_max_right 1 c) (le_self_pow₀ hC hr.ne'))
  unfold score logWeight at hle
  rw [Nat.log_pow (by decide : 1 < 4)] at hle
  push_cast at hle
  apply le_of_pow_le_pow_left₀ hr.ne' (by positivity)
  rw [← mul_div_assoc, mul_one, div_pow, hpow, le_div_iff₀ (by positivity), mul_comm]
  unfold extremal
  push_cast
  exact hle

/-- At a record of the logarithmically weighted extremal density, all
smaller extremal densities satisfy this inequality. -/
def BestBelow (k r N t : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ N →
    logWeight r m * (N * maxCard k m)^r ≤ logWeight r N * (m * t)^r

theorem BestBelow.bound {k r N t m : ℕ} (h : BestBelow k r N t)
    (hm : 0 < m) (hm' : m ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    logWeight r m * (N * S.card)^r ≤ logWeight r N * (m * t)^r := by
  refine le_trans ?_ (h m hm hm')
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (card_le_maxCard hS hf)) _)

theorem BestBelow.spread {k r N : ℕ} {S : Finset ℕ} (h : BestBelow k r N S.card)
    (hk : 1 < k) (hf : ¬ Run S k) : Spread r N S := by
  intro a d m hd hm hm'
  exact h.bound hm hm' (Finset.filter_subset _ _) (hits_free hk hf hd a m)

/-- Every divergent extremal series yields arbitrarily large records,
even for exponents arbitrarily close to one. -/
theorem best_examples {k r : ℕ} (hk : 1 < k) (hr : 0 < r)
    (h : ¬ Summable (extremal k)) (b : ℕ) :
    ∃ N > b, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ ¬ Run S k ∧
      S.card = maxCard k N ∧ N^r < logWeight r N * S.card^r ∧ BestBelow k r N S.card := by
  have ne (b : ℕ) : (Finset.range (b+1)).Nonempty :=
    ⟨b, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image _ (score k r) (ne b)
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp (unbounded_score hr h)
    (max 1 (score k r s))
  obtain ⟨N, hn, hmax⟩ := Finset.exists_max_image _ (score k r) (ne j)
  have hh := max_lt_iff.mp
    (hj.trans_le (hmax j (Finset.mem_range.mpr (Nat.lt_succ_self _))))
  have hb : b < N := lt_of_not_ge fun hb' ↦ hh.2.not_ge
    (hs N (Finset.mem_range.mpr (by omega)))
  have hn' : 0 < N := by omega
  obtain ⟨S, hS, hf, hc⟩ := exists_maxCard hk N
  have hf' := (free_iff hk).mp hf
  refine ⟨N, hb, S, hS, hf', hc, ?_, ?_⟩
  · have hh' := hh.1
    unfold score at hh'
    rw [← hc, div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul] at hh'
    exact_mod_cast hh'
  · intro m hm hm'
    have hmN := hmax m (Finset.mem_range.mpr (hm'.trans_lt (Finset.mem_range.mp hn)))
    unfold score at hmN
    rw [← hc, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)] at hmN
    have ht : logWeight r m * (maxCard k m)^r * N^r ≤
        logWeight r N * S.card^r * m^r := by exact_mod_cast hmN
    rw [mul_pow, mul_pow m, mul_comm (N^r), mul_comm (m^r), ← mul_assoc, ← mul_assoc]
    exact ht

/-- For a fixed exponent, nonsummability gives arbitrarily large dense,
locally spread out `k`-AP-free sets. They can be chosen to be extremizers. -/
theorem spread_examples {k r : ℕ} (hk : 1 < k) (hr : 0 < r)
    (h : ¬ Summable (extremal k)) (b : ℕ) :
    ∃ N > b, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ ¬ Run S k ∧
      S.card = maxCard k N ∧ N^r < logWeight r N * S.card^r ∧ Spread r N S := by
  obtain ⟨N, hb, S, hS, hf, hc, ht, hbest⟩ := best_examples hk hr h b
  exact ⟨N, hb, S, hS, hf, hc, ht, hbest.spread hk hf⟩

/-- It suffices to establish a finite density increment on *some*
progression that beats the loss from its logarithmic length. -/
theorem of_local_increments
    (h : ∀ k : ℕ, 3 ≤ k → ∃ r : ℕ, 0 < r ∧ ∃ b : ℕ, ∀ N > b,
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → ¬ Run S k →
        N^r < logWeight r N * S.card^r →
        ∃ a d m : ℕ, 0 < d ∧ 0 < m ∧ m ≤ N ∧
          logWeight r N * (m * S.card)^r < logWeight r m * (N * (hits S a d m).card)^r) :
    ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ T ⊆ A, T.IsAPOfLength k := by
  apply of_summable_extremal
  intro k hk
  obtain ⟨r, hr, b, hinc⟩ := h k hk
  by_contra hns
  obtain ⟨N, hn, S, hS, hf, _, ht, hs⟩ := spread_examples (by omega : 1 < k) hr hns b
  obtain ⟨a, d, m, hd, hm, hm', hi⟩ := hinc N hn S hS hf ht
  exact hi.not_ge (hs a d m hd hm hm')

end Erdos3
