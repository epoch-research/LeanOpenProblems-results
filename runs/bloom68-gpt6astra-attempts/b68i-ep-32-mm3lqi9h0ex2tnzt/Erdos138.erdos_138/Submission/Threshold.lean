import FormalConjecturesUtil

/-!
# Erdős Problem 138: a threshold interface

The definitions in this supporting namespace agree verbatim with those in
`Submission/Spec.lean`, except for their namespace. This lets the finite
threshold interface be developed independently of either target theorem.
Nothing is imported from the unfinished specification.

The new results below are interface equivalences, not a resolution of the
root-growth question.

*References:*
- [erdosproblems.com/138](https://www.erdosproblems.com/138)
- [Be68] Berlekamp, E. R., A construction for partitions which avoid long arithmetic progressions. Canad. Math. Bull. (1968), 409-414.
- [Er80] Erdős, Paul, A survey of problems in combinatorial number theory. Ann. Discrete Math. (1980), 89-115.
- [Er81] Erdős, P., On the combinatorial problems which I would most like to see solved. Combinatorica (1981), 25-42.
- [Go01] Gowers, W. T., A new proof of Szemerédi's theorem. Geom. Funct. Anal. (2001), 465-588.
-/

open Nat Filter

namespace Erdos138Threshold

/--
The set of natural numbers that guarantee a monochromatic arithmetic progression.

A number `N` belongs to this set if, for a given number of colors `r` and an arithmetic
progression length `k`, any `r`-coloring of the integers `{1, ..., N}` must contain a
monochromatic arithmetic progression of length `k`.
-/
def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k}

/--
The **van der Waerden number**, is the smallest integer `N` such that any `r`-coloring of
`{1, ..., N}` is guaranteed to contain a monochromatic arithmetic progression of
length `k`. It is defined as the infimum of the (non-empty) set of all such numbers `N`.
-/
noncomputable def monoAPNumber (r k : ℕ) : ℕ := sInf (monoAP_guarantee_set r k)

/--
An abbreviation for the van der Waerden number for 2 colors, commonly written as `W(k)`.
This represents the smallest integer `N` such that any 2-coloring of `{1, ..., N}`
must contain a monochromatic arithmetic progression of length `k`.
-/
noncomputable abbrev W : ℕ → ℕ := monoAPNumber 2


end Erdos138Threshold


namespace Erdos138Threshold

/-- For length at least two, the set-cardinality condition rules out d = 0. -/
theorem ap_diff_pos {s : Set ℕ} {k a d : ℕ} (hk : 2 ≤ k)
    (h : s.IsAPOfLengthWith k a d) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  have hsub : s ⊆ {a} := by
    intro x hx
    rw [h.eq] at hx
    rcases hx with ⟨n, hn, rfl⟩
    simp [hd0]
  have hle : (k : ℕ∞) ≤ 1 := by
    rw [← h.card]
    exact (Set.encard_mono hsub).trans_eq (Set.encard_singleton a)
  have : k ≤ 1 := by exact_mod_cast hle
  omega

/-- Terms are genuinely distinct natural numbers in the interval. -/
theorem length_le_interval {κ : Type} [Finite κ] {N k : ℕ}
    {coloring : Finset.Icc 1 N → κ} (h : ContainsMonoAPofLength coloring k) : k ≤ N := by
  obtain ⟨c, ap, hap, hc⟩ := h
  have hsub : Subtype.val '' ap ⊆ (Finset.Icc 1 N : Set ℕ) := by
    rintro x ⟨m, hm, rfl⟩
    exact m.property
  have hle : (k : ℕ∞) ≤ (N : ℕ∞) := by
    rw [← hap.card]
    calc
      _ ≤ (Finset.Icc 1 N : Set ℕ).encard := Set.encard_mono hsub
      _ = (N : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard]; simp
  exact_mod_cast hle

theorem k_le_guarantee {N k : ℕ} (h : N ∈ monoAP_guarantee_set 2 k) : k ≤ N :=
  length_le_interval (h (fun _ => 0))

theorem all_guarantee_zero (N : ℕ) : N ∈ monoAP_guarantee_set 2 0 := by
  intro coloring
  refine ⟨0, ∅, ?_, ?_⟩ <;> simp

theorem W_zero : W 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (all_guarantee_zero 0)

theorem one_guarantees_one : 1 ∈ monoAP_guarantee_set 2 1 := by
  intro coloring
  let x : Finset.Icc 1 1 := ⟨1, by simp⟩
  exact ⟨coloring x, {x}, by simp, by simp⟩

theorem W_one : W 1 = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le one_guarantees_one
  · exact k_le_guarantee (Nat.sInf_mem ⟨1, one_guarantees_one⟩)

/-- The exponent is real division, including the harmless k=0 convention. -/
theorem root_at_zero : (W 0 : ℝ) ^ (1 / (0 : ℝ)) = 1 := by simp

theorem root_ge_iff {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B) :
    B ≤ (W k : ℝ) ^ (1 / (k : ℝ)) ↔ B ^ k ≤ (W k : ℝ) := by
  simpa only [one_div, Real.rpow_natCast] using
    Real.le_rpow_inv_iff_of_pos hB (Nat.cast_nonneg (W k))
      (show 0 < (k : ℝ) by exact_mod_cast hk)


/-- Any positive-step k-term natural progression has exactly k distinct points. -/
theorem range_isAP (a d k : ℕ) (hd : 0 < d) :
    (Set.range (fun i : Fin k => a + i.val * d)).IsAPOfLengthWith k a d := by
  refine ⟨?_, ?_⟩
  · change (Set.range (fun i : Fin k => a + i.val * d)).encard = (k : ℕ∞)
    have hinj : Function.Injective (fun i : Fin k => a + i.val * d) := by
      intro i j hij
      apply Fin.ext
      exact mul_right_cancel₀ (ne_of_gt hd) (Nat.add_left_cancel hij)
    rw [← Set.image_univ, hinj.encard_image]
    simp
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by exact_mod_cast hi⟩, by simp⟩

/-- A conventional monochromatic progression gives the definition in Basic.lean. -/
theorem contains_of_progression {κ : Type} [Finite κ] {M : Set ℕ}
    (coloring : M → κ) {a d k : ℕ} (hd : 0 < d) (f : Fin k → M)
    (hf : ∀ i, (f i).val = a + i.val * d) (c : κ)
    (hc : ∀ i, coloring (f i) = c) : ContainsMonoAPofLength coloring k := by
  refine ⟨c, Set.range f, ?_, ?_⟩
  · have himage : Subtype.val '' Set.range f = Set.range (fun i : Fin k => a + i.val * d) := by
      rw [← Set.range_comp]
      simp only [Function.comp_def, hf]
    rw [himage]
    exact ⟨a, d, range_isAP a d k hd⟩
  · rintro m ⟨i, rfl⟩
    exact hc i

/-- Converse: the formal set-based AP yields an ordinary distinct-term progression. -/
theorem contains_iff_progression {κ : Type} [Finite κ] {M : Set ℕ}
    (coloring : M → κ) {k : ℕ} (hk : 2 ≤ k) :
    ContainsMonoAPofLength coloring k ↔
      ∃ a d : ℕ, 0 < d ∧ ∃ f : Fin k → M,
        (∀ i, (f i).val = a + i.val * d) ∧ ∃ c : κ, ∀ i, coloring (f i) = c := by
  classical
  constructor
  · rintro ⟨c, ap, ⟨a, d, hap⟩, hc⟩
    have hm : ∀ i : Fin k, ∃ m : M, m ∈ ap ∧ m.val = a + i.val * d := by
      intro i
      have hi : a + i.val * d ∈ Subtype.val '' ap := by
        rw [hap.eq]
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
      exact hi
    choose f hf_mem hf_eq using hm
    exact ⟨a, d, ap_diff_pos hk hap, f, hf_eq, c, fun i => hc (f i) (hf_mem i)⟩
  · rintro ⟨a, d, hd, f, hf, c, hc⟩
    exact contains_of_progression coloring hd f hf c hc

open scoped BigOperators in
/-- Hales–Jewett supplies a uniform finite interval bound, so sInf never takes
    its empty-set default in this definition. No assertion about growth is used. -/
theorem guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := Fintype.card ι * k + 1
  refine ⟨N, fun coloring => ?_⟩
  let f : (ι → Fin k) → Finset.Icc 1 N := fun v =>
    ⟨(∑ i, (v i).val) + 1, by
      apply Finset.mem_Icc.mpr
      constructor
      · omega
      · dsimp [N]
        apply Nat.add_le_add_right
        calc
          ∑ i, (v i).val ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i hi => (v i).isLt.le
          _ = Fintype.card ι * k := by simp⟩
  obtain ⟨l, c, hc⟩ := hι (fun v => coloring (f v))
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let a : ℕ := (∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0) + 1
  have hd : 0 < s.card := by
    apply Finset.card_pos.mpr
    obtain ⟨i, hi⟩ := l.proper
    exact ⟨i, by simp [s, hi]⟩
  refine contains_of_progression coloring (a := a) hd (fun x => f (l x)) ?_ c hc
  intro x
  have heq : (∑ i, (l x i).val) =
      s.card * x.val + ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0 := by
    rw [← Finset.sum_add_sum_compl s]
    congr 1
    · rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      have hnone : l.idxFun i = none := (Finset.mem_filter.mp hi).2
      simp [Combinatorics.Line.coe_apply, hnone]
    · apply Finset.sum_congr rfl
      intro i hi
      have hnone : l.idxFun i ≠ none := by simpa [s] using hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hnone
      simp [Combinatorics.Line.coe_apply, ← hy]
  change (∑ i, (l x i).val) + 1 = a + x.val * s.card
  rw [heq]
  dsimp [a]
  ring

theorem number_isLeast (r k : ℕ) :
    IsLeast (monoAP_guarantee_set r k) (monoAPNumber r k) :=
  ⟨Nat.sInf_mem (guarantee_nonempty r k), fun _ h => Nat.sInf_le h⟩

theorem k_le_W (k : ℕ) : k ≤ W k :=
  k_le_guarantee (number_isLeast 2 k).1

/-- Equivalent quantifiers: eventual domination of every fixed exponential. -/
theorem growth_iff :
    Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ B : ℝ, 0 ≤ B → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B ^ k ≤ (W k : ℝ) := by
  rw [Filter.tendsto_atTop_atTop]
  constructor
  · intro h B hB
    obtain ⟨K, hK⟩ := h B
    refine ⟨max K 1, fun k hk => ?_⟩
    exact (root_ge_iff (by omega) hB).mp (hK k (le_trans (le_max_left _ _) hk))
  · intro h B
    by_cases hB : 0 ≤ B
    · obtain ⟨K, hK⟩ := h B hB
      refine ⟨max K 1, fun k hk => ?_⟩
      exact (root_ge_iff (by omega) hB).mpr (hK k (le_trans (le_max_left _ _) hk))
    · exact ⟨0, fun k hk => (le_of_not_ge hB).trans (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩

/-- Exact negation: one exponential bound recurs arbitrarily far out. -/
theorem not_growth_iff :
    ¬ Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ (W k : ℝ) < B ^ k := by
  rw [growth_iff]
  push Not
  rfl

end Erdos138Threshold

namespace Erdos138Threshold

/-- An AP in the restriction of a coloring is also an AP in the full coloring. -/
theorem containsMonoAP_of_restriction {κ : Type} [Finite κ] {M M' : Set ℕ}
    {k : ℕ} (hMM' : M ⊆ M') (coloring : M' → κ)
    (h : ContainsMonoAPofLength
      (fun x : M => coloring ⟨x.val, hMM' x.property⟩) k) :
    ContainsMonoAPofLength coloring k := by
  let e : M → M' := fun x => ⟨x.val, hMM' x.property⟩
  obtain ⟨c, ap, hap, hc⟩ := h
  refine ⟨c, e '' ap, ?_, ?_⟩
  · have heq : Subtype.val '' (e '' ap) = Subtype.val '' ap := by
      rw [Set.image_image]
    rwa [heq]
  · rintro x ⟨y, hy, rfl⟩
    exact hc y hy

/-- Truncate a monochromatic AP, retaining exactly the requested number of points.
Length zero is handled separately. For an original length at least two, the
cardinality condition forces a positive common difference, so restricting the
`Fin`-indexed progression preserves distinctness. -/
theorem truncateAP {κ : Type} [Finite κ] {M : Set ℕ} {coloring : M → κ}
    {k l : ℕ} (hkl : k ≤ l) (h : ContainsMonoAPofLength coloring l) :
    ContainsMonoAPofLength coloring k := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨c, ap, hap, hc⟩ := h
    exact ⟨c, ∅, by simp, by simp⟩
  · by_cases hl : 2 ≤ l
    · obtain ⟨a, d, hd, f, hf, c, hc⟩ := (contains_iff_progression coloring hl).mp h
      refine contains_of_progression coloring (a := a) hd (fun i => f (Fin.castLE hkl i)) ?_ c ?_
      · intro i
        exact hf (Fin.castLE hkl i)
      · intro i
        exact hc (Fin.castLE hkl i)
    · have hEq : k = l := by omega
      simpa only [hEq] using h

/-- Increasing the interval endpoint preserves the guarantee property. -/
theorem guarantee_mono {r k N M : ℕ} (hNM : N ≤ M)
    (hN : N ∈ monoAP_guarantee_set r k) : M ∈ monoAP_guarantee_set r k := by
  intro coloring
  have hsub : (Finset.Icc 1 N : Set ℕ) ⊆ (Finset.Icc 1 M : Set ℕ) := by
    intro x hx
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans hNM⟩
  exact containsMonoAP_of_restriction hsub coloring (hN _)

/-- The guarantee predicate is monotone in the interval endpoint. -/
theorem guarantee_set_monotone (r k : ℕ) :
    Monotone (fun N => N ∈ monoAP_guarantee_set r k) :=
  fun _ _ hNM hN => guarantee_mono hNM hN

/-- A guarantee for longer progressions also guarantees shorter ones. -/
theorem guarantee_antitone_length {r k l : ℕ} (hkl : k ≤ l) :
    monoAP_guarantee_set r l ⊆ monoAP_guarantee_set r k := by
  intro N hN coloring
  exact truncateAP hkl (hN coloring)

/-- Van der Waerden numbers are monotone in progression length. -/
theorem monoAPNumber_monotone (r : ℕ) : Monotone (monoAPNumber r) := by
  intro k l hkl
  exact (number_isLeast r k).2
    (guarantee_antitone_length hkl (number_isLeast r l).1)

/-- In particular, the two-color van der Waerden number is monotone. -/
theorem W_monotone : Monotone W := monoAPNumber_monotone 2

/-- The guarantee set is precisely the upper interval starting at its least element. -/
theorem mem_guarantee_iff {r k N : ℕ} :
    N ∈ monoAP_guarantee_set r k ↔ monoAPNumber r k ≤ N := by
  constructor
  · exact fun h => (number_isLeast r k).2 h
  · exact fun h => guarantee_mono h (number_isLeast r k).1

/-- Set-valued form of the threshold interface. -/
theorem guarantee_set_eq_Ici (r k : ℕ) :
    monoAP_guarantee_set r k = Set.Ici (monoAPNumber r k) := by
  ext N
  exact mem_guarantee_iff

/-- Exact finite threshold, including all boundary cases `N = 0`, `k = 0`, and `k = 1`. -/
theorem lt_number_iff_exists_bad_coloring {r k N : ℕ} :
    N < monoAPNumber r k ↔
      ∃ coloring : Finset.Icc 1 N → Fin r, ¬ ContainsMonoAPofLength coloring k := by
  classical
  rw [← not_le, ← mem_guarantee_iff]
  change (¬ ∀ coloring : Finset.Icc 1 N → Fin r,
    ContainsMonoAPofLength coloring k) ↔ _
  simp only [not_forall]

/-- `N < W k` means exactly that `[1,N]` admits a two-coloring with no monochromatic
`k`-term arithmetic progression, with no extra positivity assumptions. -/
theorem lt_W_iff_exists_bad_coloring {k N : ℕ} :
    N < W k ↔
      ∃ coloring : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength coloring k :=
  lt_number_iff_exists_bad_coloring


/-- Strict root/power comparison; the restriction `0 < k` is essential here. -/
theorem root_gt_iff {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B) :
    B < (W k : ℝ) ^ (1 / (k : ℝ)) ↔ B ^ k < (W k : ℝ) := by
  simpa only [one_div, Real.rpow_natCast] using
    Real.lt_rpow_inv_iff_of_pos hB (Nat.cast_nonneg (W k))
      (show 0 < (k : ℝ) by exact_mod_cast hk)

/-- It suffices to test strictly larger-than-exponential thresholds at natural
bases at least two. Strictness is obtained in the forward direction by testing
one larger real bound; the reverse direction uses the Archimedean property. -/
theorem growth_iff_nat_exponential :
    Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ B : ℕ, 2 ≤ B → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B ^ k < W k := by
  constructor
  · intro h B hB
    rw [Filter.tendsto_atTop_atTop] at h
    obtain ⟨K, hK⟩ := h ((B : ℝ) + 1)
    refine ⟨max K 1, fun k hk => ?_⟩
    have hroot : (B : ℝ) < (W k : ℝ) ^ (1 / (k : ℝ)) :=
      lt_of_lt_of_le (by linarith) (hK k (by omega))
    have hpow := (root_gt_iff (by omega) (Nat.cast_nonneg B)).mp hroot
    exact_mod_cast hpow
  · intro h
    rw [growth_iff]
    intro B hB
    obtain ⟨n, hn⟩ := exists_nat_ge B
    obtain ⟨K, hK⟩ := h (max n 2) (le_max_right _ _)
    refine ⟨K, fun k hk => ?_⟩
    have hBn : B ≤ ((max n 2 : ℕ) : ℝ) :=
      hn.trans (by exact_mod_cast le_max_left n 2)
    calc
      B ^ k ≤ ((max n 2 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ hB hBn k
      _ ≤ (W k : ℝ) := by exact_mod_cast (hK k hk).le

/-- Exact bad-coloring interface for the actual Erdős 138 root-growth target.
This equivalence does not assert either side. The interval is exactly `[1,B^k]`
and the forbidden progression has exactly `k` distinct points. -/
theorem growth_iff_bad_colorings :
    Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ B : ℕ, 2 ≤ B → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ coloring : Finset.Icc 1 (B ^ k) → Fin 2,
          ¬ ContainsMonoAPofLength coloring k := by
  rw [growth_iff_nat_exponential]
  simp only [lt_W_iff_exists_bad_coloring]

/-- The constructive side of the interface, packaged as a sufficient condition.
The hypothesis is the missing combinatorial content, not a theorem proved here. -/
theorem growth_of_bad_colorings
    (h : ∀ B : ℕ, 2 ≤ B → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ coloring : Finset.Icc 1 (B ^ k) → Fin 2,
        ¬ ContainsMonoAPofLength coloring k) :
    Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop :=
  growth_iff_bad_colorings.mpr h

/-- Exact logical negation: failure of growth means a fixed integer exponential
interval guarantees a monochromatic AP at arbitrarily large lengths. -/
theorem not_growth_iff_guarantees :
    ¬ Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∃ B : ℕ, 2 ≤ B ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        B ^ k ∈ monoAP_guarantee_set 2 k := by
  rw [growth_iff_nat_exponential]
  push Not
  simp only [mem_guarantee_iff, W]

end Erdos138Threshold

/- Every theorem in this standalone file is audited below. -/
