import Submission.Framework

/-! # One unrestricted input in an odd cyclic block -/

namespace Guarded

open Matrix

/-- Along the integral tail, each entry is zero or the negative of the next one.
Track the first entry, the prefix sum, and what happens when the last entry vanishes. -/
private lemma tail_prefix (v : ℕ → ℚ) (n : ℕ)
    (step : ∀ j < n, v j = 0 ∨ v j = -v (j + 1)) :
    (v 0 = 0 ∨ v 0 = (-1 : ℚ) ^ n * v n) ∧
    ((∑ j ∈ Finset.range (n + 1), v j) = 0 ∨ (∑ j ∈ Finset.range (n + 1), v j) = v n) ∧
    (v n = 0 → ∀ j ≤ n, v j = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hfirst, hsum, hzero⟩ := ih fun j hj => step j (by omega)
    have h := step n (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rcases hfirst with hz | he
      · exact Or.inl hz
      rcases h with hz | hn
      · left; simpa [hz] using he
      · right; rw [he, hn, pow_succ]; ring
    · rw [Finset.sum_range_succ]
      rcases hsum with hz | he
      · right; rw [hz, zero_add]
      rw [he]
      rcases h with hz | hn
      · right; rw [hz, zero_add]
      · left; rw [hn, neg_add_cancel]
    · intro hz j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact hz
      apply hzero _ j (by omega)
      rcases h with h | h
      · exact h
      · simpa [hz] using h

/-- The two rows adjoining the unrestricted entry close the alternating tail. -/
private lemma close_tail {a b c t : ℚ}
    (front : |a + 1 / 2 * b| < 1) (back : |c + 1 / 2 * a| < 1)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) (hb : b = 0 ∨ b = -c) (ht : t = 0 ∨ t = c) :
    |a + t| < 1 ∧ (a + t = 0 → a = 0 ∧ c = 0) := by
  obtain ⟨hf₁, hf₂⟩ := abs_lt.mp front
  obtain ⟨hb₁, hb₂⟩ := abs_lt.mp back
  rw [abs_lt]
  rcases ht with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    constructor
  all_goals first | (constructor <;> linarith) | (intro h; constructor <;> linarith)

open scoped Fin.NatCast

/-- In the open cube a block with only coordinate zero unrestricted has a short sum,
and that sum vanishes only on the zero input. -/
theorem cycle_guard (k : ℕ) (y : Fin (2*k+3) → ℚ)
    (hint : ∀ i, i ≠ 0 → ∃ z : ℤ, y i = z)
    (hsmall : ∀ i, |(cycleMat k *ᵥ y) i| < 1) :
    |∑ i, y i| < 1 ∧ ((∑ i, y i) = 0 → y = 0) := by
  have row (i) : |y i + (1/2 : ℚ) * y (i+1)| < 1 := by
    simpa only [cycleMat_apply_vec] using hsmall i
  -- Taking a coordinate of maximal magnitude gives M < 1 + M/2.
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) Finset.univ_nonempty
  have bound (i) : |y i| < 2 := by
    have tri := abs_sub (y p + (1/2 : ℚ) * y (p+1)) ((1/2 : ℚ) * y (p+1))
    rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 1/2)] at tri
    linarith [row p, hp (p+1) (Finset.mem_univ _), hp i (Finset.mem_univ _)]
  -- Unroll the tail at indices 1, ..., 2k+2. Its next coordinate is y 0.
  let v (j : ℕ) := y ((j + 1 : ℕ) : Fin (2*k+3))
  have between (j : ℕ) : |v j + (1/2 : ℚ) * v (j+1)| < 1 := by
    simpa only [v, Nat.cast_add_one] using row ((j + 1 : ℕ) : Fin (2*k+3))
  have digit (j : ℕ) (hj : j < 2*k+2) : v j = 0 ∨ v j = 1 ∨ v j = -1 := by
    have hne : ((j + 1 : ℕ) : Fin (2*k+3)) ≠ 0 := by
      rw [Fin.natCast_eq_mk (by omega : j+1 < 2*k+3)]
      exact Fin.succ_ne_zero (⟨j, hj⟩ : Fin (2*k+2))
    obtain ⟨z, hz⟩ := hint _ hne
    have h := abs_lt.mp (bound ((j + 1 : ℕ) : Fin (2*k+3)))
    change v j = (z : ℚ) at hz
    change -(2 : ℚ) < v j ∧ v j < 2 at h
    rw [hz] at h ⊢
    norm_cast at h ⊢
    omega
  have step (j : ℕ) (hj : j < 2*k+1) : v j = 0 ∨ v j = -v (j+1) := by
    have h := abs_lt.mp (between j)
    have h₁ := digit j (by omega)
    have h₂ := digit (j+1) (by omega)
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
      norm_num [h₁, h₂] at h <;> norm_num [h₁, h₂]
  obtain ⟨first, total, vanishes⟩ := tail_prefix v (2*k+1) step
  have front : |y 0 + (1/2 : ℚ) * v 0| < 1 := by simpa [v] using row 0
  have back : |v (2*k+1) + (1/2 : ℚ) * y 0| < 1 := by
    have wrap : v ((2*k+1)+1) = y 0 := by
      change y ((2*k+3 : ℕ) : Fin (2*k+3)) = y 0
      rw [Fin.natCast_self]
    simpa only [wrap] using between (2*k+1)
  have ends : v 0 = 0 ∨ v 0 = -v (2*k+1) := by simpa [pow_add, pow_mul] using first
  obtain ⟨short, eq_zero⟩ := close_tail front back (digit (2*k+1) (by omega)) ends total
  have split : (∑ i, y i) = y 0 + ∑ j ∈ Finset.range (2*k+2), v j := by
    rw [Fin.sum_univ_succ y, Finset.sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg y (Fin.natCast_eq_mk i.succ.isLt).symm
  rw [split]
  refine ⟨short, fun h => ?_⟩
  obtain ⟨h0, hl⟩ := eq_zero h
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  exact (congrArg y (Fin.natCast_eq_mk j.succ.isLt).symm).trans (vanishes hl j (by omega))

end Guarded
