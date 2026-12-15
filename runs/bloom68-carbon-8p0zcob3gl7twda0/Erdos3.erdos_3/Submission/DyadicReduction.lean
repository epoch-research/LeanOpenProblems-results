import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Dyadic Summability Reduction for Erdős Problem 3

This file reduces `Erdos3.erdos_3` unconditionally to the dyadic summability of maximal
$k$-AP-free subset densities:
$$\forall k \ge 3,\quad \sum_{m=0}^{\infty} \frac{\mathrm{maxCard}(k, 2^m)}{2^m} < \infty,$$
and provides sufficient quantitative upper-bound criteria (such as $C N / (\log N)^2$).
-/

namespace Erdos3

/-- Any $k$-AP-free subset of $\{1, \dots, N\}$ has cardinality at most `maxCard k N`. -/
theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  refine le_csSup ?_ ⟨S, hS, hfree, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨T, hT, -, rfl⟩
  exact (Finset.card_le_card hT).trans (by simp)

/-- Harmonic sum over a single dyadic block $[2^m, 2^{m+1} - 1]$ for a $k$-AP-free set. -/
theorem dyadic_block_sum_le {k : ℕ} {A' : Set ℕ}
    (hfree : A'.IsAPOfLengthFree k) (m : ℕ) :
    ∑ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1),
        A'.indicator (fun n : ℕ ↦ 1 / (n : ℝ)) n ≤
      2 * ((Set.IsAPOfLengthFree.maxCard k (2 ^ (m + 1)) : ℝ) / (2 ^ (m + 1) : ℝ)) := by
  open scoped Classical in
  let S : Finset ℕ := (Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1)).filter (· ∈ A')
  have hsum :
      ∑ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1),
        A'.indicator (fun n : ℕ ↦ 1 / (n : ℝ)) n =
      ∑ n ∈ S, (1 / (n : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n ∈ A' <;> simp [hn]
  rw [hsum]
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hterm : ∀ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 1 / (2 ^ m : ℝ) := by
    intro n hn
    have hmem : n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1) := (Finset.mem_filter.mp hn).1
    have hle : (2 ^ m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hmem).1
    exact one_div_le_one_div_of_le h2m_pos hle
  have hS_sub : S ⊆ Finset.Icc 1 (2 ^ (m + 1)) := by
    intro n hn
    have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_two_pow).trans hmem.1, hmem.2.trans (Nat.sub_le _ _)⟩
  have hS_free : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht
    refine hfree t (ht.trans ?_)
    intro n hn
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
  have hcard : (S.card : ℝ) ≤ (Set.IsAPOfLengthFree.maxCard k (2 ^ (m + 1)) : ℝ) := by
    exact_mod_cast card_le_maxCard hS_sub hS_free
  calc
    ∑ n ∈ S, (1 / (n : ℝ))
      ≤ ∑ _n ∈ S, (1 / (2 ^ m : ℝ)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (1 / (2 ^ m : ℝ)) := by simp
    _ ≤ (Set.IsAPOfLengthFree.maxCard k (2 ^ (m + 1)) : ℝ) * (1 / (2 ^ m : ℝ)) := by
        gcongr
    _ = 2 * ((Set.IsAPOfLengthFree.maxCard k (2 ^ (m + 1)) : ℝ) / (2 ^ (m + 1) : ℝ)) := by
        push_cast [pow_succ]
        ring

/-- Dyadic intervals `[2^m, 2^(m+1) - 1]` are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadic_Icc (s : Set ℕ) :
    s.PairwiseDisjoint fun m : ℕ ↦ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1) := by
  intro m₁ _ m₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro n hm₁ hm₂
  have h1 := Finset.mem_Icc.mp hm₁
  have h2 := Finset.mem_Icc.mp hm₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hlt
    have hpos : 1 ≤ 2 ^ (m₁ + 1) := Nat.one_le_two_pow
    omega
  · have hpow : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hgt
    have hpos : 1 ≤ 2 ^ (m₂ + 1) := Nat.one_le_two_pow
    omega

/-- If $\sum_m \mathrm{maxCard}(k, 2^m) / 2^m < \infty$ and $A \setminus \{0\}$ is $k$-AP-free,
then $\sum_{a \in A} 1/a < \infty$. -/
theorem summable_one_div_of_isAPOfLengthFree {k : ℕ}
    (h_sum : Summable fun m : ℕ ↦
      (Set.IsAPOfLengthFree.maxCard k (2 ^ m) : ℝ) / (2 ^ m : ℝ))
    {A : Set ℕ} (hfree : (A \ {0}).IsAPOfLengthFree k) :
    Summable fun a : A ↦ 1 / (a : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
  let A' : Set ℕ := A \ {0}
  have hind : A.indicator f = A'.indicator f := by
    ext n
    by_cases hn0 : n = 0
    · subst hn0
      simp [f, A']
    · by_cases hnA : n ∈ A <;> simp [A', hn0, hnA]
  change Summable (f ∘ (↑) : A → ℝ)
  rw [summable_subtype_iff_indicator, hind]
  let g : ℕ → ℝ := fun m ↦
    (Set.IsAPOfLengthFree.maxCard k (2 ^ (m + 1)) : ℝ) / (2 ^ (m + 1) : ℝ)
  have hg_sum : Summable g := h_sum.comp_injective (add_left_injective 1)
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by positivity
  have hf_nonneg : ∀ n : ℕ, 0 ≤ A'.indicator f n := by
    intro n
    by_cases hn : n ∈ A'
    · simp only [Set.indicator_of_mem hn, f]
      positivity
    · simp [hn]
  refine summable_of_sum_range_le hf_nonneg (c := 2 * ∑' m : ℕ, g m) fun N ↦ ?_
  let U : Finset ℕ :=
    (Finset.range N).biUnion fun m ↦ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1)
  have hzero_split :
      ∑ n ∈ Finset.range N, A'.indicator f n ≤ ∑ n ∈ U, A'.indicator f n := by
    have h0 : A'.indicator f 0 = 0 := by simp [A']
    have hsub : Finset.range N \ {0} ⊆ U := by
      intro n hn
      have hn_range : n < N := Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1
      have hn0 : n ≠ 0 := by simpa using (Finset.mem_sdiff.mp hn).2
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 n, ?_, ?_⟩
      · exact Finset.mem_range.mpr ((Nat.log_le_self 2 n).trans_lt hn_range)
      · refine Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 hn0, ?_⟩
        have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
        omega
    calc
      ∑ n ∈ Finset.range N, A'.indicator f n
        = ∑ n ∈ Finset.range N \ {0}, A'.indicator f n := by
            rcases Nat.eq_zero_or_pos N with rfl | hNpos
            · simp
            · have hmem0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hNpos
              symm
              rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hmem0)]
              simp [h0]
      _ ≤ ∑ n ∈ U, A'.indicator f n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hf_nonneg n
  calc
    ∑ n ∈ Finset.range N, A'.indicator f n
      ≤ ∑ n ∈ U, A'.indicator f n := hzero_split
    _ = ∑ m ∈ Finset.range N,
          ∑ n ∈ Finset.Icc (2 ^ m) (2 ^ (m + 1) - 1), A'.indicator f n :=
        Finset.sum_biUnion (pairwiseDisjoint_dyadic_Icc _)
    _ ≤ ∑ m ∈ Finset.range N, 2 * g m :=
        Finset.sum_le_sum fun m _ ↦ dyadic_block_sum_le hfree m
    _ = 2 * ∑ m ∈ Finset.range N, g m := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' m : ℕ, g m := by
        gcongr
        exact hg_sum.sum_le_tsum (Finset.range N) fun m _ ↦ hg_nonneg m

/-- Unconditional reduction of `Erdos3.erdos_3` to dyadic summability of `maxCard`. -/
theorem erdos_3_of_dyadic_summable
    (h_dyadic : ∀ k : ℕ, 3 ≤ k →
      Summable fun m : ℕ ↦ (Set.IsAPOfLengthFree.maxCard k (2 ^ m) : ℝ) / (2 ^ m : ℝ)) :
    ∀ A : Set ℕ,
      (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  intro A hA
  rw [Filter.frequently_atTop]
  intro k₀
  let k : ℕ := max k₀ 3
  refine ⟨k, le_max_left k₀ 3, ?_⟩
  by_contra hno
  have hfree : (A \ {0}).IsAPOfLengthFree k := by
    intro t ht htap
    exfalso
    exact hno ⟨t, ht.trans Set.sdiff_subset, htap⟩
  exact hA (summable_one_div_of_isAPOfLengthFree (h_dyadic k (le_max_right k₀ 3)) hfree)

/-- Sufficient quantitative bound: if $\mathrm{maxCard}(k, N) \le C N / (\log N)^2$ for all
sufficiently large $N$, then the dyadic series $\sum_m \mathrm{maxCard}(k, 2^m) / 2^m$ converges. -/
theorem dyadic_summable_of_log_sq_bound {k : ℕ} {C : ℝ} {N₀ : ℕ}
    (hbound : ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (Set.IsAPOfLengthFree.maxCard k N : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :
    Summable fun m : ℕ ↦ (Set.IsAPOfLengthFree.maxCard k (2 ^ m) : ℝ) / (2 ^ m : ℝ) := by
  let m₀ : ℕ := max N₀ 1
  rw [← summable_nat_add_iff m₀]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : Summable fun m : ℕ ↦ 1 / (m : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hp2 : Summable fun n : ℕ ↦ (C / (Real.log 2) ^ 2) * (1 / ((n + m₀ : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff m₀).mpr hbase).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hp2
  let m : ℕ := n + m₀
  have hm1 : 1 ≤ m := le_trans (le_max_right N₀ 1) (Nat.le_add_left m₀ n)
  have hmN₀ : N₀ ≤ 2 ^ m := by
    have hm0 : N₀ ≤ m := le_trans (le_max_left N₀ 1) (Nat.le_add_left m₀ n)
    exact hm0.trans (Nat.lt_two_pow_self.le)
  have h2le : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hb := hbound (2 ^ m) hmN₀ h2le
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hdiv :
      (Set.IsAPOfLengthFree.maxCard k (2 ^ m) : ℝ) / (2 ^ m : ℝ) ≤
        (C * ((2 ^ m : ℕ) : ℝ) / (Real.log ((2 ^ m : ℕ) : ℝ)) ^ 2) / (2 ^ m : ℝ) :=
    div_le_div_of_nonneg_right hb h2m_pos.le
  refine hdiv.trans_eq ?_
  have hlog_pow : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlog_pow]
  push_cast
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast ( Nat.one_le_iff_ne_zero.mp hm1 )
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := h2m_pos.ne'
  dsimp [m] at hm_ne ⊢
  push_cast at hm_ne ⊢
  field_simp

end Erdos3
