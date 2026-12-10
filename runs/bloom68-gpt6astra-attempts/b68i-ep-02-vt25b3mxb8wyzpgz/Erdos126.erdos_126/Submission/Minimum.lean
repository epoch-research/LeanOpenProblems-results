import Submission.Bounds

/-!
The attained minimum of the pair-sum prime count, together with consequences
of the elementary prime-coloring bound. These declarations do not use either
of the admitted statements in `Submission.Spec`.
-/

open Filter

namespace Bounds126

/-- Number of distinct primes occurring in off-diagonal pair sums. -/
def pairCount (A : Finset ℕ) : ℕ := (pairProd A).primeFactors.card

/-- The defining maximality property, repeated here independently of Spec. -/
def IsMaximalCount (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ pairCount A} (f n)

lemma counts_nonempty (n : ℕ) :
    ∃ m, ∃ A : Finset ℕ, A.card = n ∧ pairCount A = m :=
  ⟨pairCount (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩

noncomputable def minCount (n : ℕ) : ℕ := by
  classical
  exact Nat.find (counts_nonempty n)

theorem minCount_isMaximal : IsMaximalCount minCount := by
  classical
  intro n
  change IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ pairCount A}
    (Nat.find (counts_nonempty n))
  constructor
  · intro A hA
    exact Nat.find_min' _ ⟨A, hA, rfl⟩
  · intro m hm
    obtain ⟨A, hA, heq⟩ := Nat.find_spec (counts_nonempty n)
    exact heq ▸ hm A hA

theorem maximal_unique {f g : ℕ → ℕ}
    (hf : IsMaximalCount f) (hg : IsMaximalCount g) : f = g := by
  funext n
  exact (hf n).unique (hg n)

theorem maximal_attained {f : ℕ → ℕ} (hf : IsMaximalCount f) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ pairCount A = f n := by
  classical
  rw [maximal_unique hf minCount_isMaximal]
  exact Nat.find_spec (counts_nonempty n)

theorem exists_unique_maximal : ∃! f, IsMaximalCount f := by
  refine ⟨minCount, minCount_isMaximal, ?_⟩
  intro f hf
  exact maximal_unique hf minCount_isMaximal

theorem maximal_card_bound {f : ℕ → ℕ} (hf : IsMaximalCount f) (n : ℕ) :
    n ≤ 2 ^ f n + 1 := by
  obtain ⟨A, hA, hcount⟩ := maximal_attained hf n
  have hbound := card_bound A
  change A.card ≤ 2 ^ pairCount A + 1 at hbound
  simpa only [hA, hcount] using hbound

theorem maximal_monotone {f : ℕ → ℕ} (hf : IsMaximalCount f) : Monotone f := by
  intro n m hnm
  obtain ⟨A, hA, hcount⟩ := maximal_attained hf m
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (hA ▸ hnm)
  calc
    f n ≤ pairCount B := (hf n).1 B hB
    _ ≤ pairCount A := primeFactors_card_mono hBA
    _ = f m := hcount

/-- The elementary bound already implies unbounded growth of the minimum. -/
theorem maximal_tendsto {f : ℕ → ℕ} (hf : IsMaximalCount f) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ b + 2)] with n hn
  have hbound := maximal_card_bound hf n
  by_contra h
  have hfb : f n ≤ b := by omega
  have hp : 2 ^ f n ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hfb
  omega

/-- A convenient real logarithmic form of the elementary bound. -/
theorem maximal_log_bound {f : ℕ → ℕ} (hf : IsMaximalCount f) (n : ℕ) :
    Real.log (n : ℝ) ≤ ((f n : ℝ) + 1) * Real.log 2 := by
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, Real.log_zero]
    positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : n ≤ 2 ^ (f n + 1) := by
    have hpow : 1 ≤ 2 ^ f n := Nat.one_le_pow _ _ (by decide)
    have hbound := maximal_card_bound hf n
    rw [pow_succ]
    omega
  have hb' : (n : ℝ) ≤ (2 : ℝ) ^ (f n + 1) := by exact_mod_cast hb
  have hlog := Real.log_le_log hnpos hb'
  simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using hlog

end Bounds126
