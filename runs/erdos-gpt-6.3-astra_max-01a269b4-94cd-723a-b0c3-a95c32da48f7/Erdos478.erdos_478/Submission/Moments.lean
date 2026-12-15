import Submission.Energy

/-!
# Sufficient counting estimates for the density of factorial residues

The `k`th collision count is the number of *ordered distinct* `k`-tuples of
positions with a common label. For each fixed pair of consecutive truncation
orders we bound the missing fraction on either side. This allows sending the
prime to infinity first, and the truncation order to infinity second.
-/

namespace Erdos478
noncomputable section
open Finset Filter Topology

/-- Number of ordered collisions of distinct positions; order `0` counts labels. -/
def counts (p k : ℕ) := ∑ b ∈ range p, (hits p b).descFactorial k

/-- The set of labels absent from `1!,..., (p-1)!` (including `0`). -/
def absent (p : ℕ) := (range p).filter fun b => hits p b = 0

lemma absent_card (p : ℕ) :
    #(absent p) + #((Ico 1 p).image (value p)) = p := by
  have he : (range p).filter (fun b => ¬hits p b = 0) = (Ico 1 p).image (value p) := by
    ext b
    rw [mem_filter,mem_range, hits, ← ne_eq, ← Nat.pos_iff_ne_zero, card_pos]
    constructor
    · rintro ⟨_,n,hn⟩
      exact mem_image.mpr ⟨n,mem_filter.mp hn⟩
    · intro hb
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
      exact ⟨Nat.mod_lt _ ((Nat.zero_le n).trans_lt (mem_Ico.mp hn).2),
        n,mem_filter.mpr ⟨hn,rfl⟩⟩
  rw [absent, ← he, card_filter_add_card_filter_not, card_range]

lemma counts_zero (p : ℕ) : counts p 0 = p := by simp [counts]

lemma counts_one (p : ℕ) : counts p 1 = p-1 := by
  have hm : Set.MapsTo (value p) (Ico 1 p) (range p) :=
    fun n hn => mem_range.mpr (Nat.mod_lt _ ((Nat.zero_le n).trans_lt (mem_Ico.mp hn).2))
  simpa [counts, hits, positions, Nat.card_Ico] using (card_eq_sum_card_fiberwise hm).symm

lemma counts_two (p : ℕ) : counts p 2 + (p-1) = pairEnergy p := by
  conv_lhs => rhs; rw [← counts_one p]
  rw [counts,counts,pairEnergy,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro b _
  cases hits p b with
  | zero => simp
  | succ m => simp [Nat.descFactorial]; ring

def altern (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1:ℝ)^j * (n.choose j : ℝ)

lemma altern_pos (n k : ℕ) : altern (n+1) k = (-1:ℝ)^k * (n.choose k : ℝ) := by
  unfold altern
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := k))

lemma altern_zero (k : ℕ) : altern 0 k = 1 := by
  rw [altern, sum_range_succ']
  simp

lemma altern_bounds (n k : ℕ) :
    altern n (2*k+1) ≤ (if n = 0 then (1:ℝ) else 0) ∧
    (if n = 0 then (1:ℝ) else 0) ≤ altern n (2*k) := by
  cases n with
  | zero => simp [altern_zero]
  | succ n => simp [altern_pos, pow_succ, pow_mul]

/-- Truncated expansion for the missing proportion. -/
def trunc (p k : ℕ) : ℝ := ∑ j ∈ range (k+1),
  ((-1:ℝ)^j / j.factorial) * ((counts p j : ℝ) / p)

lemma trunc_eq (p k : ℕ) : trunc p k = (∑ b ∈ range p, altern (hits p b) k) / p := by
  unfold trunc altern
  rw [Finset.sum_comm (s := range p), Finset.sum_div]
  refine sum_congr rfl ?_
  intro j _
  rw [← Finset.mul_sum, counts]
  simp only [Nat.descFactorial_eq_factorial_mul_choose, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_sum]
  have hj : (j.factorial:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hj]

lemma trunc_sandwich (p k : ℕ) :
    trunc p (2*k+1) ≤ (#(absent p) : ℝ)/p ∧ (#(absent p) : ℝ)/p ≤ trunc p (2*k) := by
  rw [trunc_eq, trunc_eq, absent, ← Finset.sum_boole]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum (fun b _ => (altern_bounds (hits p b) k).1))
      (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (sum_le_sum (fun b _ => (altern_bounds (hits p b) k).2))
      (Nat.cast_nonneg _)⟩

/-- The filter used in the statement of Problem 478. -/
def alongPrimes : Filter ℕ := atTop ⊓ principal {p | p.Prime}

lemma primes_eventually : ∀ᶠ p in alongPrimes, p.Prime :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

lemma moment_small {k : ℕ} (hk : k < 2) :
    Tendsto (fun p => (counts p k : ℝ) / p) alongPrimes (𝓝 1) := by
  interval_cases k
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [primes_eventually] with p hp
    rw [counts_zero,div_self (by exact_mod_cast hp.ne_zero)]
  · have ht : Tendsto (fun p : ℕ => (p:ℝ)) alongPrimes atTop :=
      tendsto_natCast_atTop_atTop.mono_left inf_le_left
    have he := (tendsto_const_nhds (x := (1:ℝ))).sub ht.inv_tendsto_atTop
    rw [sub_zero] at he
    refine he.congr' ?_
    filter_upwards [primes_eventually] with p hp
    have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [counts_one, Nat.cast_sub hp.one_le, Nat.cast_one, Pi.inv_apply]
    field_simp

def partialExp (n : ℕ) : ℝ := ∑ j ∈ range (n+1), (-1:ℝ)^j / j.factorial

lemma trunc_limit (h : ∀ k ≥ 2,
    Tendsto (fun p => (counts p k : ℝ) / p) alongPrimes (𝓝 1)) (n : ℕ) :
    Tendsto (fun p => trunc p n) alongPrimes (𝓝 (partialExp n)) := by
  unfold trunc partialExp
  refine tendsto_finsetSum _ ?_
  intro j _
  have ht := (lt_or_ge j 2).elim (fun h' => moment_small h') (fun h' => h j h')
  simpa only [mul_one] using ht.const_mul ((-1:ℝ)^j / j.factorial)

lemma partialExp_limit : Tendsto partialExp atTop (𝓝 (1 / Real.exp 1)) := by
  rw [one_div, ← Real.exp_neg, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-1:ℝ)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

theorem absent_of_moments (h : ∀ k ≥ 2,
    Tendsto (fun p => (counts p k : ℝ) / p) alongPrimes (𝓝 1)) :
    Tendsto (fun p => (#(absent p):ℝ) / p) alongPrimes (𝓝 (1 / Real.exp 1)) := by
  apply tendsto_order.mpr
  have ht (c : ℕ) : Tendsto (fun k : ℕ => 2*k+c) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by dsimp; omega) tendsto_id
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := ((partialExp_limit.comp (ht 1)).eventually_const_lt ha).exists
    filter_upwards [(trunc_limit h (2*k+1)).eventually_const_lt hk] with p hp
    exact hp.trans_le (trunc_sandwich p k).1
  · intro a ha
    obtain ⟨k,hk⟩ := ((partialExp_limit.comp (ht 0)).eventually_lt_const ha).exists
    filter_upwards [(trunc_limit h (2*k)).eventually_lt_const hk] with p hp
    exact lt_of_le_of_lt (trunc_sandwich p k).2 hp

/-- It suffices to count ordered collisions, for every fixed order. -/
theorem density_of_moments (h : ∀ k ≥ 2,
    Tendsto (fun p => (counts p k : ℝ) / p) alongPrimes (𝓝 1)) :
    Tendsto
      (fun p : ℕ => (((Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime})
      (nhds (1 - 1 / Real.exp 1)) := by
  refine (tendsto_const_nhds.sub (absent_of_moments h)).congr' ?_
  filter_upwards [primes_eventually] with p hp
  change (1:ℝ) - (#(absent p):ℝ) / p = (#((Ico 1 p).image (value p)):ℝ) / p
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [sub_eq_iff_eq_add', ← add_div, ← Nat.cast_add, absent_card, div_self hn]

end
end Erdos478
