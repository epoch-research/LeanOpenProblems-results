import FormalConjecturesUtil
import Submission.Construction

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
  rintro ⟨C, hC, hbound⟩
  obtain ⟨b, h, hsmall⟩ := RootReset.exists_small hC
  obtain ⟨A, hcard, hsub, hinj⟩ := RootReset.construction b h
  have hq := RootReset.q_pos b
  have hd := RootReset.d_pos b h
  have hm := RootReset.m_pos b h
  set N := (RootReset.q b * RootReset.m b h + RootReset.d b h).toNat
  have hpos : 0 < RootReset.q b * RootReset.m b h + RootReset.d b h :=
    add_pos (mul_pos hq hm) hd
  have hNz : (N : ℤ) = RootReset.q b * RootReset.m b h + RootReset.d b h :=
    Int.toNat_of_nonneg hpos.le
  have hN : N ≠ 0 := by omega
  have habsurd := hbound N A ⟨hsub, hinj⟩ hN
  have hQr : 0 < (RootReset.q b : ℝ) := by exact_mod_cast hq
  have hDr : 0 < (RootReset.d b h : ℝ) := by exact_mod_cast hd
  have hQeq : (2 : ℝ) ^ (b+2) = (RootReset.q b : ℝ) := by
    simp only [RootReset.q, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]; ring
  have hpow : (2 : ℝ)^A.card = (RootReset.q b : ℝ) * (RootReset.d b h : ℝ) := by
    rw [hcard, Nat.mul_comm, pow_mul, hQeq, pow_add, pow_one]
    simp only [RootReset.d, Int.cast_pow]
  have hNr : (N : ℝ) = (RootReset.q b : ℝ) * (RootReset.m b h : ℝ) + (RootReset.d b h : ℝ) := by
    exact_mod_cast hNz
  rw [hpow, hNr] at habsurd
  have heq : ((RootReset.m b h : ℝ)/(RootReset.d b h : ℝ) + 1/(RootReset.q b : ℝ)) *
      ((RootReset.q b : ℝ)*(RootReset.d b h : ℝ)) =
      (RootReset.q b : ℝ)*(RootReset.m b h : ℝ) + (RootReset.d b h : ℝ) := by
    field_simp
  exact (not_lt_of_ge ((heq ▸ mul_le_mul_of_nonneg_right hsmall (mul_pos hQr hDr).le))) habsurd
