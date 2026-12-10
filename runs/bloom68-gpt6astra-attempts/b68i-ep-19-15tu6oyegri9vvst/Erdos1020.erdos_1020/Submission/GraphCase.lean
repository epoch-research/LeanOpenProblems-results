import Submission.Shifting
import Submission.Constructions

/-!
# The graph case of the Erdős matching problem

An elementary shifting proof of the Erdős–Gallai matching bound. A shifted
graph without a `k`-matching misses one of the disjoint pairs `{i, 2*k-1-i}`.
Coordinatewise downward closure then puts every edge in a prefix-and-clique
family. Its exact count is a convex quadratic whose maximum is at an endpoint.

`ErdosMatching.maximum_graph` supplies the rank-two base for induction on
uniformity. This module does not import `Submission.Spec` or assume any
higher-uniformity upper bound.
-/

namespace ErdosMatching
namespace GraphCase

/-- Two-element sets can be written with their vertices in increasing order. -/
lemma exists_pair_lt {n : ℕ} {e : Set (Fin n)} (he : e.ncard = 2) :
    ∃ x y : Fin n, x < y ∧ e = {x, y} := by
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp he
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, rfl⟩
  · exact ⟨y, x, h, Set.pair_comm _ _⟩

/-- Elementary shifts give coordinatewise downward closure for ordered pairs. -/
lemma pair_mem_of_le {n : ℕ} {F : Set (Set (Fin n))} (hS : Shifted F)
    {a b x y : Fin n} (hab : a < b) (hxy : x < y) (hax : a ≤ x) (hby : b ≤ y)
    (he : {x, y} ∈ F) : {a, b} ∈ F := by
  have hay : a < y := lt_of_le_of_lt hax hxy
  have hleft : {a, y} ∈ F := by
    rcases eq_or_lt_of_le hax with h | h
    · simpa only [h] using he
    · have h' := hS a x h {x, y} he (by simp) (by simp [ne_of_lt h, ne_of_lt hay])
      have heq : insert a ({x, y} \ {x}) = ({a, y} : Set (Fin n)) := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        have := ne_of_lt hxy
        aesop
      rwa [heq] at h'
  rcases eq_or_lt_of_le hby with h | h
  · simpa only [h] using hleft
  · have h' := hS b y h {a, y} hleft (by simp) (by simp [ne_of_gt hab, ne_of_lt h])
    have heq : insert b ({a, y} \ {y}) = ({a, b} : Set (Fin n)) := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have := ne_of_lt hay
      aesop
    rwa [heq] at h'

/-- A graph without a `k`-matching misses an edge of the canonical matching
`{i, 2*k-1-i}`, for `0 ≤ i < k`. -/
lemma exists_missing_pair {n k : ℕ} (hn : 2 * k ≤ n)
    {F : Set (Set (Fin n))} (hM : MatchingFree F k) :
    ∃ a b : Fin n, a.val < k ∧ b.val = 2 * k - 1 - a.val ∧ {a, b} ∉ F := by
  classical
  let a : Fin k → Fin n := fun i => ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin k → Fin n := fun i => ⟨2 * k - 1 - i.val, by have := i.isLt; omega⟩
  let E : Fin k → Set (Fin n) := fun i => {a i, b i}
  have ha (i : Fin k) : (a i).val < k := i.isLt
  have hb (i : Fin k) : k ≤ (b i).val := by dsimp [b]; have := i.isLt; omega
  have hD (i j : Fin k) (hij : i ≠ j) : Disjoint (E i) (E j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · apply hij
      apply Fin.ext
      exact congrArg (fun v : Fin n => v.val) h
    · have := congrArg Fin.val h
      have := ha i
      have := hb j
      omega
    · have := congrArg Fin.val h
      have := hb i
      have := ha j
      omega
    · apply hij
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp [b] at this
      have := i.isLt
      have := j.isLt
      omega
  have hE : Function.Injective E := by
    intro i j heq
    by_contra hij
    have hx : a i ∈ E i := by simp [E]
    exact Set.disjoint_left.mp (hD i j hij) hx (heq ▸ hx)
  by_contra hnot
  push Not at hnot
  apply hM
  refine ⟨Set.range E, ?_, ?_, ?_⟩
  · rintro e ⟨i, rfl⟩
    exact hnot (a i) (b i) (ha i) rfl
  · rw [Set.ncard_range_of_injective hE, Nat.card_fin]
  · rintro e ⟨i, rfl⟩ f ⟨j, rfl⟩ hij
    exact hD i j (fun h => hij (congrArg E h))

/-- A missing ordered pair in a shifted graph leaves only edges meeting the
prefix below `a`, or edges inside the interval `[a,b)`. -/
lemma ncard_le_of_missing_pair {n : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F 2) (hS : Shifted F) {a b : Fin n}
    (hab : a < b) (hmiss : {a, b} ∉ F) :
    F.ncard ≤ n.choose 2 - (n - a.val).choose 2 + (b.val - a.val).choose 2 := by
  let P := Constructions.initialSegment n a.val
  let Q := Constructions.initialSegment n b.val
  have hPQ : P ⊆ Q := by
    intro x hx
    exact lt_trans hx hab
  have hP : P.ncard = a.val := Constructions.initialSegment_ncard (Nat.le_of_lt a.isLt)
  have hQ : Q.ncard = b.val := Constructions.initialSegment_ncard (Nat.le_of_lt b.isLt)
  have hsub : F ⊆ Constructions.meetingFamily P 2 ∪
      Constructions.uniformSubsets (Q \ P) 2 := by
    intro e he
    obtain ⟨x, y, hxy, rfl⟩ := exists_pair_lt (hU e he)
    by_cases hx : x.val < a.val
    · exact Or.inl ⟨hU _ he, x, by simp, hx⟩
    · right
      have hy : y.val < b.val := by
        by_contra hy
        exact hmiss (pair_mem_of_le hS hab hxy (by exact Nat.le_of_not_gt hx)
          (by exact Nat.le_of_not_gt hy) he)
      refine ⟨?_, hU _ he⟩
      rw [Set.pair_subset_iff]
      change (x.val < b.val ∧ ¬ x.val < a.val) ∧
        (y.val < b.val ∧ ¬ y.val < a.val)
      have hxy' : x.val < y.val := hxy
      omega
  have hdisjoint : Disjoint (Constructions.meetingFamily P 2)
      (Constructions.uniformSubsets (Q \ P) 2) := by
    apply Set.disjoint_left.mpr
    rintro e ⟨_, x, hxe, hxP⟩ ⟨hes, _⟩
    exact (hes hxe).2 hxP
  calc
    F.ncard ≤ (Constructions.meetingFamily P 2 ∪
        Constructions.uniformSubsets (Q \ P) 2).ncard := Set.ncard_le_ncard hsub
    _ = (Constructions.meetingFamily P 2).ncard +
        (Constructions.uniformSubsets (Q \ P) 2).ncard := Set.ncard_union_eq hdisjoint
    _ = _ := by
      rw [Constructions.meetingFamily_ncard, Constructions.uniformSubsets_ncard _ _ (Set.toFinite _),
        Set.ncard_sdiff hPQ, hP, hQ, Nat.card_fin]

/-- The prefix-and-clique count is a convex quadratic in the prefix size,
so its maximum is attained at an endpoint. -/
lemma binomial_bound {n k i : ℕ} (hk : 0 < k) (hn : 2 * k - 1 ≤ n) (hi : i < k) :
    n.choose 2 - (n - i).choose 2 + (2 * (k - i) - 1).choose 2 ≤
      max ((2 * k - 1).choose 2) (n.choose 2 - (n - k + 1).choose 2) := by
  have hin : i ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hki : i ≤ k := by omega
  have hpos : 1 ≤ 2 * (k - i) := by omega
  have hpos' : 1 ≤ 2 * k := by omega
  have hchoose := Nat.choose_le_choose 2 (show n - i ≤ n by omega)
  have hchoose' := Nat.choose_le_choose 2 (show n - k + 1 ≤ n by omega)
  have hir : (i : ℚ) ≤ (k : ℚ) - 1 := by
    have h : (i : ℚ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
    linarith
  have hir0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  have hsq : (i : ℚ) * i ≤ (i : ℚ) * ((k : ℚ) - 1) := mul_le_mul_of_nonneg_left hir hir0
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_add, Nat.cast_sub hchoose, Nat.cast_max, Nat.cast_sub hchoose']
  simp only [Nat.cast_choose_two, Nat.cast_sub hin, Nat.cast_sub hkn,
    Nat.cast_sub hpos, Nat.cast_sub hpos', Nat.cast_sub hki, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  by_cases hnk : (2 : ℚ) * n + 2 ≤ 5 * k
  · apply le_trans _ (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hnk hir0
    nlinarith
  · apply le_trans _ (le_max_right _ _)
    have hnon : (0 : ℚ) ≤ 2 * n + 2 - 5 * k := by linarith
    have hmul := mul_nonneg (sub_nonneg.mpr hir) hnon
    nlinarith

/-- The Erdős–Gallai upper bound for a shifted graph with no `k`-matching. -/
theorem shifted_ncard_le {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n)
    {F : Set (Set (Fin n))} (hU : Uniform F 2) (hM : MatchingFree F k)
    (hS : Shifted F) :
    F.ncard ≤ max ((2 * k - 1).choose 2)
      (n.choose 2 - (n - k + 1).choose 2) := by
  obtain ⟨a, b, ha, hb, hmiss⟩ := exists_missing_pair hn hM
  have hab : a < b := by change a.val < b.val; omega
  have hcount := ncard_le_of_missing_pair hU hS hab hmiss
  have hsize : b.val - a.val = 2 * (k - a.val) - 1 := by omega
  rw [hsize] at hcount
  exact hcount.trans (binomial_bound hk (by omega) ha)

/-- The family-wise Erdős–Gallai matching bound, including the boundary
`n = 2*k-1`. Shifting preserves the number of edges and matching-freeness. -/
theorem ncard_le {n k : ℕ} (hk : 0 < k) (hn : 2 * k - 1 ≤ n)
    {F : Set (Set (Fin n))} (hU : Uniform F 2) (hM : MatchingFree F k) :
    F.ncard ≤ max ((2 * k - 1).choose 2)
      (n.choose 2 - (n - k + 1).choose 2) := by
  by_cases hn' : 2 * k ≤ n
  · obtain ⟨G, hGU, hGS, hcard, hGM⟩ := exists_shifted_replacement hU
    rw [← hcard]
    exact shifted_ncard_le hk hn' hGU (hGM k hM) hGS
  · have heq : n = 2 * k - 1 := by omega
    exact hU.ncard_le_choose.trans (by rw [heq]; exact le_max_left _ _)

end GraphCase

/-- **Erdős–Gallai matching theorem.** The exact maximum number of edges in
a graph on `n ≥ 2*k-1` vertices with no matching of size `k > 0`. -/
theorem maximum_graph {n k : ℕ} (hk : 0 < k) (hn : 2 * k - 1 ≤ n) :
    maximum n 2 k = max ((2 * k - 1).choose 2)
      (n.choose 2 - (n - k + 1).choose 2) := by
  apply le_antisymm
  · exact maximum_le (fun _ hU hM => GraphCase.ncard_le hk hn hU hM)
  · apply max_le
    · exact le_maximum ⟨Constructions.cliqueFamily n 2 k,
        Constructions.cliqueFamily_uniform n 2 k,
        Constructions.cliqueFamily_matchingFree (by omega) hk hn,
        Constructions.cliqueFamily_ncard hn⟩
    · exact le_maximum ⟨Constructions.coverFamily n 2 k,
        Constructions.coverFamily_uniform n 2 k,
        Constructions.coverFamily_matchingFree hk (by omega),
        Constructions.coverFamily_ncard hk (by omega)⟩

end ErdosMatching
