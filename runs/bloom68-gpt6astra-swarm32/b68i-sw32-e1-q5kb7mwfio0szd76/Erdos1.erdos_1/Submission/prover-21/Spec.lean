import FormalConjecturesUtil
import Submission.Codes
import Submission.ModularWeakLift

/-!
# Erdős Problem 1

*Reference:* [erdosproblems.com/1](https://www.erdosproblems.com/1)
-/

open Filter

open scoped Topology Real

namespace Erdos1

/--
A finite set of naturals $A$ is said to be a sum-distinct set for $N \in \mathbb{N}$ if
$A\subseteq\{1, ..., N\}$ and the sums $\sum_{a\in S}a$ are distinct for all $S\subseteq A$
-/
abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
    A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

/--
If $A\subseteq\{1, ..., N\}$ with $|A| = n$ is such that the subset sums $\sum_{a\in S}a$ are
distinct for all $S\subseteq A$ then
$$
  N \gg 2 ^ n.
$$
-/
theorem erdos_1 : ∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
    N ≠ 0 → C * 2 ^ A.card < N := by
  sorry

/--
A finite set of real numbers is said to be sum-distinct if all the subset sums differ by
at least $1$.
-/
abbrev IsSumDistinctRealSet (A : Finset ℝ) (N : ℕ) : Prop :=
  ↑A ⊆ Set.Ioc (0 : ℝ) N ∧ (A.powerset : Set (Finset ℝ)).Pairwise fun S₁ S₂ =>
    1 ≤ dist (S₁.sum id) (S₂.sum id)

end Erdos1

theorem Erdos1.erdos_1.disproof : ¬ (type_of% @Erdos1.erdos_1) := by
  classical
  rintro ⟨C, hC, hbound⟩
  obtain ⟨h, hh⟩ := exists_nat_gt (4 / C)
  have hhpos : 0 < (h : ℝ) := (div_pos (by norm_num) hC).trans hh
  have hCh : 4 < (h : ℝ) * C := (div_lt_iff₀ hC).mp hh
  obtain ⟨I, fi, q, w, _hn, hq, _hw, hr, hcode⟩ := Erdos1.Carry.modular_codes h
  letI : Fintype I := fi
  obtain ⟨N, A, hN, hcard, hNb, hsub, hinj⟩ :=
    ModularWeakLift.lift_quantitative hq w hcode
  have hmain := hbound N A ⟨hsub, hinj⟩ (ne_of_gt hN)
  rw [hcard, mul_comm 2 (Fintype.card I), pow_mul] at hmain
  let P : ℝ := 2 ^ Fintype.card I
  have hP : 0 < P := by dsimp [P]; positivity
  change C * P ^ 2 < (N : ℝ) at hmain
  have hr' : (h : ℝ) * (q : ℝ) ≤ 2 * P := by
    dsimp [P]
    exact_mod_cast hr
  have hNb' : (N : ℝ) ≤ 2 * (q : ℝ) * P := by
    dsimp [P]
    exact_mod_cast hNb
  have hu : (h : ℝ) * (N : ℝ) ≤ 4 * P ^ 2 := calc
    _ ≤ (h : ℝ) * (2 * (q : ℝ) * P) := mul_le_mul_of_nonneg_left hNb' hhpos.le
    _ = ((h : ℝ) * (q : ℝ)) * (2 * P) := by ring
    _ ≤ (2 * P) * (2 * P) := mul_le_mul_of_nonneg_right hr' (by positivity)
    _ = 4 * P ^ 2 := by ring
  have hl : 4 * P ^ 2 < (h : ℝ) * (N : ℝ) := calc
    _ < ((h : ℝ) * C) * P ^ 2 := mul_lt_mul_of_pos_right hCh (sq_pos_of_pos hP)
    _ = (h : ℝ) * (C * P ^ 2) := by ring
    _ < (h : ℝ) * (N : ℝ) := mul_lt_mul_of_pos_left hmain hhpos
  exact (not_lt_of_ge hu) hl
