import Submission.FlatReduction

/-!
# Rich Intersection Points, Dyadic Decomposition, and Cellular Geometric Mean Bound

This file develops the combinatorics of $k$-rich intersection points of the Cayley $(d-1)$-flats
`Flat a p` in `ℝ^m × ℝ^(m + 1)`:
1. **$K_{2,2}$-Freeness (`eq_of_mem_flat_inter_of_ne`)**: Any two distinct flats in `P ×ˢ P`
   (for generic `P`) share at most one point in `ℝ^m × ℝ^(m + 1)`.
2. **Base-case bounds on $k$-rich points (`richPoints_eq_empty_of_card_lt`,
   `card_rich_finset_mul_le`)**: If `#F < k`, there are no $k$-rich points; for any `k ≥ 2`,
   any finite set `Z` of $k$-rich points for `F ⊆ P ×ˢ P` satisfies `#Z * (k * (k - 1)) ≤ #F ^ 2`.
3. **Dyadic decomposition (`card_interPairs_le_sum_dyadic_richPoints`)**: Bounds the total number
   of intersecting flat pairs in `F` by a logarithmic dyadic sum over `richPoints F (2 ^ j)`.
4. **5-Line Geometric Mean Cellular Bound (`sum_card_cells_le_of_rpow_bound`)**: Linearizes the
   inductive cellular step without Hölder's inequality or upper bounds on the total cell count.
-/

suppress_compilation

namespace Erdos1083

open scoped EuclideanGeometry Finset InnerProductSpace
open Finset

/-
## Section 1: $K_{2,2}$-Freeness of the Point-Flat Incidence Graph
-/

/-- Any two distinct flats in `P ×ˢ P` (for generic `P`) intersect in at most one point. -/
theorem eq_of_mem_flat_inter_of_ne {m : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {f₁ f₂ : ℝ^(m + 1) × ℝ^(m + 1)} (hf₁ : f₁ ∈ P ×ˢ P) (hf₂ : f₂ ∈ P ×ˢ P) (hne : f₁ ≠ f₂)
    {z₁ z₂ : ℝ^m × ℝ^(m + 1)}
    (hz₁ : z₁ ∈ Flat f₁.1 f₁.2 ∩ Flat f₂.1 f₂.2)
    (hz₂ : z₂ ∈ Flat f₁.1 f₁.2 ∩ Flat f₂.1 f₂.2) :
    z₁ = z₂ := by
  by_cases hsub : f₁.2 - f₁.1 = f₂.2 - f₂.1
  · exfalso
    have hempty := flat_inter_eq_empty_of_sub_eq hsub hne
    rw [hempty] at hz₁
    exact Set.notMem_empty z₁ hz₁
  · simp only [Finset.mem_product] at hf₁ hf₂
    have hlast := hgen f₁.1 hf₁.1 f₁.2 hf₁.2 f₂.1 hf₂.1 f₂.2 hf₂.2 hsub
    have hdist := dist_eq_of_mem_flat_inter hz₁
    have hsing := flat_inter_eq_singleton_of_dist_eq hlast hdist
    rw [hsing, Set.mem_singleton_iff] at hz₁ hz₂
    exact hz₁.trans hz₂.symm

/-
## Section 2: Richness and $k$-Rich Intersection Points
-/

open Classical in
/-- The finite set of ordered pairs of flats in `F` with distinct slope vectors that intersect. -/
def interPairs {m : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) :
    Finset ((ℝ^(m + 1) × ℝ^(m + 1)) × (ℝ^(m + 1) × ℝ^(m + 1))) :=
  {q ∈ F ×ˢ F | q.1.2 - q.1.1 ≠ q.2.2 - q.2.1 ∧
    (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2).Nonempty}

open Classical in
/-- The finite set of intersection points of pairs in `interPairs F`. -/
def interPoints {m : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) :
    Finset (ℝ^m × ℝ^(m + 1)) :=
  (interPairs F).image (fun q ↦ flatInterPoint q.1.1 q.1.2 q.2.1 q.2.2)

open Classical in
/-- The number of flats in `F` passing through `z`. -/
def richness {m : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (z : ℝ^m × ℝ^(m + 1)) : ℕ :=
  #{f ∈ F | z ∈ Flat f.1 f.2}

open Classical in
/-- The finite set of $k$-rich intersection points of `F`. -/
def richPoints {m : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (k : ℕ) :
    Finset (ℝ^m × ℝ^(m + 1)) :=
  {z ∈ interPoints F | k ≤ richness F z}

theorem richness_le_card {m : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (z : ℝ^m × ℝ^(m + 1)) :
    richness F z ≤ #F := by
  classical
  exact Finset.card_filter_le F _

theorem richness_mono {m : ℕ} {F₁ F₂ : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (h : F₁ ⊆ F₂)
    (z : ℝ^m × ℝ^(m + 1)) :
    richness F₁ z ≤ richness F₂ z := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem richness_le_card_points {m : ℕ} {P : Finset (ℝ^(m + 1))}
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P) (z : ℝ^m × ℝ^(m + 1)) :
    richness F z ≤ #P :=
  (richness_mono hF z).trans (card_flats_through_point_le P z)

/-- If `#F < k`, there are no $k$-rich points for `F`. -/
theorem richPoints_eq_empty_of_card_lt {m : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    {k : ℕ} (hk : #F < k) :
    richPoints F k = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  simp only [richPoints, Finset.mem_filter] at hz
  exact not_le_of_gt ( (richness_le_card F z).trans_lt hk ) hz.2

/-- Every finite set `Z` of $k$-rich points for `F ⊆ P ×ˢ P` satisfies
`#Z * (k * (k - 1)) ≤ #F * (#F - 1)`. -/
theorem card_rich_finset_mul_le {m : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (k : ℕ)
    (hZ : ∀ z ∈ Z, k ≤ richness F z) :
    #Z * (k * (k - 1)) ≤ #F * (#F - 1) := by
  classical
  let G : ℝ^m × ℝ^(m + 1) → Finset ((ℝ^(m + 1) × ℝ^(m + 1)) × (ℝ^(m + 1) × ℝ^(m + 1))) :=
    fun z ↦ ({f ∈ F | z ∈ Flat f.1 f.2}).offDiag
  have hdisj : (Z : Set (ℝ^m × ℝ^(m + 1))).PairwiseDisjoint G := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [G, Finset.mem_offDiag, Finset.mem_filter] at hq₁ hq₂
    apply hne
    exact eq_of_mem_flat_inter_of_ne hgen (hF hq₁.1.1) (hF hq₁.2.1.1) hq₁.2.2
      ⟨hq₁.1.2, hq₁.2.1.2⟩ ⟨hq₂.1.2, hq₂.2.1.2⟩
  have hsub : Z.biUnion G ⊆ F.offDiag := by
    intro q hq
    simp only [Finset.mem_biUnion, G, Finset.mem_offDiag, Finset.mem_filter] at hq ⊢
    rcases hq with ⟨z, _, ⟨hf₁, _⟩, ⟨hf₂, _⟩, hne⟩
    exact ⟨hf₁, hf₂, hne⟩
  calc #Z * (k * (k - 1))
      = ∑ _z ∈ Z, k * (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ Z, #(G z) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        simp only [G, Finset.offDiag_card, ← Nat.mul_sub_one]
        change k * (k - 1) ≤ richness F z * (richness F z - 1)
        exact Nat.mul_le_mul (hZ z hz) (Nat.sub_le_sub_right (hZ z hz) 1)
    _ = #(Z.biUnion G) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(F.offDiag) := Finset.card_le_card hsub
    _ = #F * (#F - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

theorem card_richPoints_mul_le_sq {m : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P) (k : ℕ) :
    #(richPoints F k) * (k * (k - 1)) ≤ #F ^ 2 := by
  have h := card_rich_finset_mul_le hgen hF (richPoints F k) k (fun z hz ↦ by
    simp only [richPoints, Finset.mem_filter] at hz
    exact hz.2)
  refine h.trans ?_
  rw [sq]
  exact Nat.mul_le_mul_left (#F) (Nat.sub_le (#F) 1)

/-
## Section 3: Dyadic Decomposition of Intersecting Flat Pairs
-/

/-- Every point `z ∈ interPoints F` (for `F ⊆ P ×ˢ P` with generic `P`) has `2 ≤ richness F z`. -/
theorem two_le_richness_of_mem_interPoints {m : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ interPoints F) :
    2 ≤ richness F z := by
  classical
  simp only [interPoints, interPairs, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product] at hz
  rcases hz with ⟨q, ⟨⟨hq1, hq2⟩, hsub, hne_inter⟩, rfl⟩
  have hP1 := hF hq1
  have hP2 := hF hq2
  simp only [Finset.mem_product] at hP1 hP2
  have hlast := hgen q.1.1 hP1.1 q.1.2 hP1.2 q.2.1 hP2.1 q.2.2 hP2.2 hsub
  rcases hne_inter with ⟨w, hw⟩
  have hdist := dist_eq_of_mem_flat_inter hw
  have hsing := flat_inter_eq_singleton_of_dist_eq hlast hdist
  have hmem : flatInterPoint q.1.1 q.1.2 q.2.1 q.2.2 ∈ Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2 := by
    rw [hsing]
    exact Set.mem_singleton _
  have hne : q.1 ≠ q.2 := fun heq ↦ hsub (congrArg (fun f ↦ f.2 - f.1) heq)
  rw [richness]
  refine Finset.one_lt_card_iff.mpr ⟨q.1, q.2, ?_, ?_, hne⟩
  · exact Finset.mem_filter.mpr ⟨hq1, hmem.1⟩
  · exact Finset.mem_filter.mpr ⟨hq2, hmem.2⟩

/-- Elementary dyadic inequality: for any `R` with `2 ≤ R ≤ n`,
`R ^ 2 ≤ ∑ j ∈ Icc 1 (Nat.log 2 n), if 2 ^ j ≤ R then 4 * (2 ^ j) ^ 2 else 0`. -/
theorem sq_le_sum_dyadic {R n : ℕ} (hR2 : 2 ≤ R) (hRn : R ≤ n) :
    R ^ 2 ≤ ∑ j ∈ Finset.Icc 1 (Nat.log 2 n), (if 2 ^ j ≤ R then 4 * (2 ^ j) ^ 2 else 0) := by
  let j₀ := Nat.log 2 R
  have hj₀_ge : 1 ≤ j₀ := by
    have hlog2 : Nat.log 2 2 = 1 := by decide
    rw [← hlog2]
    exact Nat.log_mono_right hR2
  have hj₀_le : j₀ ≤ Nat.log 2 n := Nat.log_mono_right hRn
  have hj₀_mem : j₀ ∈ Finset.Icc 1 (Nat.log 2 n) := Finset.mem_Icc.mpr ⟨hj₀_ge, hj₀_le⟩
  have hpow_le : 2 ^ j₀ ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : R < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by decide) R
  have hsq : R ^ 2 ≤ 4 * (2 ^ j₀) ^ 2 := by
    have hle : R ≤ 2 * 2 ^ j₀ := by
      rw [pow_succ'] at hlt_pow
      omega
    calc R ^ 2 ≤ (2 * 2 ^ j₀) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = 4 * (2 ^ j₀) ^ 2 := by ring
  refine hsq.trans ?_
  have hterm : 4 * (2 ^ j₀) ^ 2 = (if 2 ^ j₀ ≤ R then 4 * (2 ^ j₀) ^ 2 else 0) := by
    rw [if_pos hpow_le]
  rw [hterm]
  exact Finset.single_le_sum (f := fun j ↦ if 2 ^ j ≤ R then 4 * (2 ^ j) ^ 2 else 0)
    (fun _ _ ↦ Nat.zero_le _) hj₀_mem

/-- The number of intersecting pairs of flats in `F ⊆ P ×ˢ P` is bounded by the dyadic sum
of `4 * (2 ^ j) ^ 2 * #(richPoints F (2 ^ j))` over `1 ≤ j ≤ Nat.log 2 (#P)`. -/
theorem card_interPairs_le_sum_dyadic_richPoints {m : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P) :
    #(interPairs F) ≤
      ∑ j ∈ Finset.Icc 1 (Nat.log 2 (#P)), 4 * (2 ^ j) ^ 2 * #(richPoints F (2 ^ j)) := by
  classical
  let φ : (ℝ^(m + 1) × ℝ^(m + 1)) × (ℝ^(m + 1) × ℝ^(m + 1)) → ℝ^m × ℝ^(m + 1) :=
    fun q ↦ flatInterPoint q.1.1 q.1.2 q.2.1 q.2.2
  have hmaps : ∀ q ∈ interPairs F, φ q ∈ interPoints F := fun q hq ↦
    Finset.mem_image_of_mem φ hq
  calc #(interPairs F)
      = ∑ z ∈ interPoints F, #{q ∈ interPairs F | φ q = z} :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ z ∈ interPoints F, (richness F z) ^ 2 := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [sq, richness, ← Finset.card_product]
        refine Finset.card_le_card fun q hq ↦ ?_
        simp only [Finset.mem_filter, interPairs, Finset.mem_product, φ] at hq ⊢
        rcases hq with ⟨⟨⟨hq1, hq2⟩, hsub, w, hw⟩, rfl⟩
        have hP1 := hF hq1
        have hP2 := hF hq2
        simp only [Finset.mem_product] at hP1 hP2
        have hlast := hgen q.1.1 hP1.1 q.1.2 hP1.2 q.2.1 hP2.1 q.2.2 hP2.2 hsub
        have hdist := dist_eq_of_mem_flat_inter hw
        have hsing := flat_inter_eq_singleton_of_dist_eq hlast hdist
        have hmem : flatInterPoint q.1.1 q.1.2 q.2.1 q.2.2 ∈
            Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2 := by
          rw [hsing]
          exact Set.mem_singleton _
        exact ⟨⟨hq1, hmem.1⟩, ⟨hq2, hmem.2⟩⟩
    _ ≤ ∑ z ∈ interPoints F,
          ∑ j ∈ Finset.Icc 1 (Nat.log 2 (#P)),
            (if 2 ^ j ≤ richness F z then 4 * (2 ^ j) ^ 2 else 0) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        exact sq_le_sum_dyadic (two_le_richness_of_mem_interPoints hgen hF hz)
          (richness_le_card_points hF z)
    _ = ∑ j ∈ Finset.Icc 1 (Nat.log 2 (#P)),
          ∑ z ∈ interPoints F, (if 2 ^ j ≤ richness F z then 4 * (2 ^ j) ^ 2 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 (Nat.log 2 (#P)), 4 * (2 ^ j) ^ 2 * #(richPoints F (2 ^ j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [richPoints, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-
## Section 4: The 5-Line Geometric Mean Cellular Inequality
-/

/-- Pointwise geometric mean interpolation: if `0 ≤ M ≤ M_max`, `0 ≤ K`, `0 ≤ N`, `1 < γ`, and
`M ≤ K * N ^ γ`, then `M ≤ M_max ^ (1 - 1 / γ) * K ^ (1 / γ) * N`. -/
theorem le_rpow_interp_of_le_mul_rpow {M M_max K N γ : ℝ}
    (hM0 : 0 ≤ M) (hMmax : M ≤ M_max) (hK0 : 0 ≤ K) (hN0 : 0 ≤ N) (hγ : 1 < γ)
    (hMN : M ≤ K * N ^ γ) :
    M ≤ M_max ^ (1 - 1 / γ) * K ^ (1 / γ) * N := by
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
  have hinv_pos : 0 < 1 / γ := div_pos one_pos hγ_pos
  have hinv_nonneg : 0 ≤ 1 / γ := le_of_lt hinv_pos
  have hsub_nonneg : 0 ≤ 1 - 1 / γ := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (le_of_lt hγ) (le_of_lt hγ_pos)
  have hMmax0 : 0 ≤ M_max := hM0.trans hMmax
  have h1 : M ^ (1 - 1 / γ) ≤ M_max ^ (1 - 1 / γ) :=
    Real.rpow_le_rpow hM0 hMmax hsub_nonneg
  have h2 : M ^ (1 / γ) ≤ K ^ (1 / γ) * N := by
    calc M ^ (1 / γ) ≤ (K * N ^ γ) ^ (1 / γ) :=
          Real.rpow_le_rpow hM0 hMN hinv_nonneg
      _ = K ^ (1 / γ) * (N ^ γ) ^ (1 / γ) :=
          Real.mul_rpow hK0 (Real.rpow_nonneg hN0 γ)
      _ = K ^ (1 / γ) * N := by
          rw [← Real.rpow_mul hN0, mul_one_div_cancel hγ_ne, Real.rpow_one]
  calc M = M ^ ((1 - 1 / γ) + 1 / γ) := by rw [sub_add_cancel, Real.rpow_one]
    _ = M ^ (1 - 1 / γ) * M ^ (1 / γ) := by
        rcases eq_or_lt_of_le hM0 with rfl | hM_pos
        · have hsub_pos : 0 < 1 - 1 / γ := by
            rw [sub_pos]
            exact (div_lt_one hγ_pos).mpr hγ
          rw [Real.zero_rpow (by linarith), Real.zero_rpow (ne_of_gt hsub_pos), zero_mul]
        · exact Real.rpow_add hM_pos (1 - 1 / γ) (1 / γ)
    _ ≤ M_max ^ (1 - 1 / γ) * (K ^ (1 / γ) * N) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hMmax0 _)
    _ = M_max ^ (1 - 1 / γ) * K ^ (1 / γ) * N := (mul_assoc _ _ _).symm

/-- The 5-line geometric mean cellular inequality: summing over any index set `I`, if each cell `i`
has `M i ≤ M_max` and `M i ≤ K * (N i) ^ γ` (for `γ > 1`), then
`∑ i ∈ I, M i ≤ M_max ^ (1 - 1 / γ) * K ^ (1 / γ) * ∑ i ∈ I, N i`, independent of `#I`. -/
theorem sum_cells_le_of_rpow_bound {ι : Type*} (I : Finset ι)
    (M N : ι → ℝ) {M_max K γ : ℝ}
    (hM0 : ∀ i ∈ I, 0 ≤ M i) (hMmax : ∀ i ∈ I, M i ≤ M_max)
    (hK0 : 0 ≤ K) (hN0 : ∀ i ∈ I, 0 ≤ N i) (hγ : 1 < γ)
    (hMN : ∀ i ∈ I, M i ≤ K * (N i) ^ γ) :
    ∑ i ∈ I, M i ≤ M_max ^ (1 - 1 / γ) * K ^ (1 / γ) * ∑ i ∈ I, N i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact le_rpow_interp_of_le_mul_rpow (hM0 i hi) (hMmax i hi) hK0 (hN0 i hi) hγ (hMN i hi)

end Erdos1083
