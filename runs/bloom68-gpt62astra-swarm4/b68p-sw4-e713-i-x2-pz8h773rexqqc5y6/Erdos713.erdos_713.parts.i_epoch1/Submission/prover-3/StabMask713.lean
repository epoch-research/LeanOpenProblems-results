import Submission.StabDefs713

/-! # Variance and discarded flags of a block quotient

All counts are ordered and all neighborhoods are in the original graph. In particular the
variance estimate includes diagonal rectangles. The only combinatorial inputs to it are
disjointness and a uniform bound on the symmetric-difference diameter within a block.
-/

namespace Erdos713.StabMask
open Erdos713.Stab SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Number of ordered edges from `U` to `W`, including both orientations when `U = W`. -/
noncomputable abbrev ed (G : SimpleGraph V) (U W : Finset V) : ℝ :=
  ∑ x ∈ U, ((N G x ∩ W).card : ℝ)

/-- Density of the rectangle, defined to be zero if either side is empty. -/
noncomputable abbrev density (G : SimpleGraph V) (U W : Finset V) : ℝ :=
  ed G U W / ((U.card : ℝ) * W.card)

private noncomputable def bit (G : SimpleGraph V) (x y : V) : ℝ :=
  if G.Adj x y then 1 else 0

private lemma ed_sum (G : SimpleGraph V) (U W : Finset V) :
    ed G U W = ∑ x ∈ U, ∑ y ∈ W, bit G x y := by
  apply sum_congr rfl
  intro x _
  simp only [bit, sum_boole]
  apply congrArg (fun s : Finset V => (s.card : ℝ))
  ext y
  simp [N, and_comm]

theorem ed_comm (G : SimpleGraph V) (U W : Finset V) : ed G U W = ed G W U := by
  rw [ed_sum, ed_sum, sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [bit, G.adj_comm x y]

theorem ed_nonneg (G : SimpleGraph V) (U W : Finset V) : 0 ≤ ed G U W :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem ed_le_area (G : SimpleGraph V) (U W : Finset V) :
    ed G U W ≤ (U.card : ℝ) * W.card := by
  calc ed G U W ≤ ∑ _x ∈ U, (W.card : ℝ) :=
        sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card inter_subset_right)
    _ = _ := by simp

theorem density_nonneg (G : SimpleGraph V) (U W : Finset V) : 0 ≤ density G U W :=
  div_nonneg (ed_nonneg ..) (by positivity)

theorem density_le_one (G : SimpleGraph V) (U W : Finset V) : density G U W ≤ 1 :=
  div_le_one_of_le₀ (ed_le_area ..) (by positivity)

/-- Clearing the density denominator also works for rectangles of zero area. -/
theorem area_mul_density (G : SimpleGraph V) (U W : Finset V) :
    ((U.card : ℝ) * W.card) * density G U W = ed G U W := by
  by_cases h : (U.card : ℝ) * W.card = 0
  · have hz : ed G U W = 0 := le_antisymm (by simpa only [h] using ed_le_area G U W) (ed_nonneg ..)
    rw [h, zero_mul, hz]
  · rw [mul_comm, density, div_mul_cancel₀ _ h]

/-- Count the ordered edge/nonedge quadruples with independent choices in `U × W` twice.
No injectivity or disjointness of `U,W` is required. -/
theorem edge_nonedge_quad_count (G : SimpleGraph V) (U W : Finset V) :
    (∑ x ∈ U, ∑ y ∈ W, ∑ x' ∈ U, ∑ y' ∈ W,
      if G.Adj x y ∧ ¬G.Adj x' y' then (1 : ℝ) else 0) =
      ed G U W * ((U.card : ℝ) * W.card - ed G U W) := by
  have hit (x y x' y' : V) : (if G.Adj x y ∧ ¬G.Adj x' y' then (1 : ℝ) else 0) =
      bit G x y * (1 - bit G x' y') := by
    by_cases a : G.Adj x y <;> by_cases b : G.Adj x' y' <;> simp [bit, a, b]
  simp_rw [hit]
  simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← ed_sum]

/-- A *directed* disagreement: the first row has a one and the second a zero. -/
private noncomputable def flip (G : SimpleGraph V) (x x' y : V) : ℝ :=
  if G.Adj x y ∧ ¬G.Adj x' y then 1 else 0

private noncomputable def rowChanges (G : SimpleGraph V) (U W : Finset V) : ℝ :=
  ∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ W, flip G x x' y

omit [Fintype V] in
private lemma charge (G : SimpleGraph V) (x y x' y' : V) :
    (if G.Adj x y ∧ ¬G.Adj x' y' then (1 : ℝ) else 0) ≤
      flip G x x' y + flip G y y' x' := by
  unfold flip
  rw [G.adj_comm y x', G.adj_comm y' x']
  by_cases a : G.Adj x y <;> by_cases b : G.Adj x' y <;> by_cases c : G.Adj x' y' <;>
    norm_num [a, b, c]

omit [Fintype V] in
private lemma left_charge (G : SimpleGraph V) (U W : Finset V) :
    (∑ x ∈ U, ∑ y ∈ W, ∑ x' ∈ U, ∑ _y' ∈ W, flip G x x' y) =
      (W.card : ℝ) * rowChanges G U W := by
  simp only [sum_const, nsmul_eq_mul, rowChanges, mul_sum]
  exact sum_congr rfl fun x _ => sum_comm

omit [Fintype V] in
private lemma right_charge (G : SimpleGraph V) (U W : Finset V) :
    (∑ _x ∈ U, ∑ y ∈ W, ∑ x' ∈ U, ∑ y' ∈ W, flip G y y' x') =
      (U.card : ℝ) * rowChanges G W U := by
  rw [sum_const, nsmul_eq_mul]
  unfold rowChanges
  congr 1
  exact sum_congr rfl fun y _ => sum_comm

private lemma quad_le (G : SimpleGraph V) (U W : Finset V) :
    ed G U W * ((U.card : ℝ) * W.card - ed G U W) ≤
      (W.card : ℝ) * rowChanges G U W + U.card * rowChanges G W U := by
  rw [← edge_nonedge_quad_count, ← left_charge, ← right_charge]
  simp only [← sum_add_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun x' _ =>
    sum_le_sum fun y' _ => charge G x y x' y'

private lemma rect_variance_le (G : SimpleGraph V) (U W : Finset V) :
    ed G U W * (1 - density G U W) ≤
      rowChanges G U W / U.card + rowChanges G W U / W.card := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · simp [ed, rowChanges]
  rcases W.eq_empty_or_nonempty with rfl | hw
  · simp [ed, rowChanges]
  have hp : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hu.card_pos
  have hq : 0 < (W.card : ℝ) := Nat.cast_pos.mpr hw.card_pos
  calc ed G U W * (1 - density G U W) =
        (ed G U W * ((U.card : ℝ) * W.card - ed G U W)) / (U.card * W.card : ℝ) := by
          unfold density
          field_simp [hp.ne', hq.ne']
    _ ≤ ((W.card : ℝ) * rowChanges G U W + U.card * rowChanges G W U) /
        (U.card * W.card : ℝ) := div_le_div_of_nonneg_right (quad_le ..) (mul_nonneg hp.le hq.le)
    _ = _ := by field_simp [hp.ne', hq.ne']

private lemma sum_flip_le (G : SimpleGraph V) (S : Finset V) (x x' : V) :
    (∑ y ∈ S, flip G x x' y) ≤ ((N G x \ N G x').card : ℝ) := by
  simp only [flip, sum_boole, Nat.cast_le]
  apply card_le_card
  intro y hy
  obtain ⟨_, hxy, hxy'⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy,
    fun h => hxy' ((G.mem_neighborFinset x' y).mp h)⟩

private lemma sum_rowChanges_le (G : SimpleGraph V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) (U : Finset V) :
    (∑ W ∈ B, rowChanges G U W) ≤ ∑ x ∈ U, ∑ x' ∈ U, ((N G x \ N G x').card : ℝ) := by
  unfold rowChanges
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun x' _ => ?_
  calc _ = ∑ y ∈ B.biUnion id, flip G x x' y := (sum_biUnion hdis).symm
    _ ≤ _ := sum_flip_le ..

private lemma row_budget (G : SimpleGraph V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) (U : Finset V) :
    (∑ W ∈ B, rowChanges G U W / U.card) ≤
      ((∑ x ∈ U, ∑ x' ∈ U, Stab.dist G x x') / U.card) / 2 := by
  have twice : (∑ x ∈ U, ∑ x' ∈ U, Stab.dist G x x') =
      2 * (∑ x ∈ U, ∑ x' ∈ U, ((N G x \ N G x').card : ℝ)) := by
    simp only [Stab.dist, sum_add_distrib, two_mul]
    congr 1
    exact sum_comm
  rw [← sum_div, twice]
  calc _ ≤ (∑ x ∈ U, ∑ x' ∈ U, ((N G x \ N G x').card : ℝ)) / U.card :=
           div_le_div_of_nonneg_right (sum_rowChanges_le G B hdis U) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The mask variance is bounded by the sum of the within-block distance budgets.
Disjointness is used only to sum the witness coordinate, not to require that the two
sides of a rectangle be disjoint. Directed changes account for exactly half the total
symmetric difference. -/
theorem variance_le_dist_sum (G : SimpleGraph V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) :
    (∑ U ∈ B, ∑ W ∈ B, ed G U W * (1 - density G U W)) ≤
      ∑ U ∈ B, (∑ x ∈ U, ∑ x' ∈ U, Stab.dist G x x') / U.card := by
  calc _ ≤ ∑ U ∈ B, ∑ W ∈ B, (rowChanges G U W / U.card + rowChanges G W U / W.card) :=
          sum_le_sum fun U _ => sum_le_sum fun W _ => rect_variance_le G U W
    _ = 2 * (∑ U ∈ B, ∑ W ∈ B, rowChanges G U W / U.card) := by
          simp only [sum_add_distrib, two_mul]
          congr 1
          exact sum_comm
    _ ≤ 2 * (∑ U ∈ B, ((∑ x ∈ U, ∑ x' ∈ U, Stab.dist G x x') / U.card) / 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun U _ => row_budget G B hdis U) (by norm_num)
    _ = _ := by rw [← sum_div]; ring

/-- Diameter specialization, also for non-covering families and empty blocks. -/
theorem variance_le_of_diameter (G : SimpleGraph V) (B : Finset (Finset V)) {η : ℝ}
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id)
    (hdiam : ∀ U ∈ B, ∀ x ∈ U, ∀ x' ∈ U, Stab.dist G x x' ≤ η) :
    (∑ U ∈ B, ∑ W ∈ B, ed G U W * (1 - density G U W)) ≤ ((B.biUnion id).card : ℝ) * η := by
  refine (variance_le_dist_sum G B hdis).trans ?_
  calc _ ≤ ∑ U ∈ B, (U.card : ℝ) * η := by
          refine sum_le_sum fun U hU => ?_
          rcases U.eq_empty_or_nonempty with rfl | hu
          · simp
          have hp : 0 < (U.card : ℝ) := Nat.cast_pos.mpr hu.card_pos
          apply (div_le_iff₀ hp).mpr
          calc _ ≤ ∑ _x ∈ U, ∑ _x' ∈ U, η :=
                   sum_le_sum fun x hx => sum_le_sum (hdiam U hU x hx)
            _ = _ := by simp [mul_comm]
    _ = _ := by rw [← sum_mul, card_biUnion hdis]; push_cast; rfl

private lemma scales_nonneg [Nonempty V] {G : SimpleGraph V} {B : Finset (Finset V)}
    {R D ε : ℝ} (h : Blocks G B R D ε) : 0 ≤ ε ∧ 0 ≤ D := by
  have hn : 0 < nr V := Nat.cast_pos.mpr Fintype.card_pos
  have hc : ((B.biUnion id).card : ℝ) ≤ nr V := Nat.cast_le.mpr (card_le_univ _)
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left (by linarith only [h.coverage.trans hc]) hn
  let v : V := Classical.choice inferInstance
  exact ⟨he, nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (h.deg_hi v))
    (by linarith only [he])⟩

/-- `Blocks` specialization of `variance_le_of_diameter`; no scale assumptions. -/
theorem variance_le {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε : ℝ}
    (h : Blocks G B R D ε) : (∑ U ∈ B, ∑ W ∈ B, ed G U W * (1 - density G U W)) ≤
      ε * nr V * D := by
  refine (variance_le_of_diameter G B h.disjoint h.diameter).trans ?_
  have hc : ((B.biUnion id).card : ℝ) ≤ nr V := Nat.cast_le.mpr (card_le_univ _)
  rcases isEmpty_or_nonempty V with hv | hv
  · simp [nr] at hc ⊢
    simp [hc]
  · obtain ⟨he, hd⟩ := scales_nonneg h
    calc _ ≤ nr V * (ε * D) := mul_le_mul_of_nonneg_right hc (mul_nonneg he hd)
      _ = _ := by ring

/-- Flags in all rectangles strictly below the density threshold, diagonal included. -/
noncomputable abbrev sparseFlags (G : SimpleGraph V) (B : Finset (Finset V)) (τ : ℝ) : ℝ :=
  ∑ U ∈ B, ∑ W ∈ B with ed G U W < (1-τ) * U.card * W.card, ed G U W

/-- Thresholding deterministic rectangle variance, before using any disjointness. -/
theorem mul_sparseFlags_le_variance (G : SimpleGraph V) (B : Finset (Finset V)) (τ : ℝ) :
    τ * sparseFlags G B τ ≤ ∑ U ∈ B, ∑ W ∈ B, ed G U W * (1 - density G U W) := by
  simp only [sparseFlags, sum_filter, mul_sum]
  refine sum_le_sum fun U _ => sum_le_sum fun W _ => ?_
  split_ifs with hs
  · rw [mul_assoc] at hs
    have harea : 0 < (U.card : ℝ) * W.card := by
      refine lt_of_le_of_ne (by positivity) fun hz => ?_
      rw [← hz, mul_zero] at hs
      exact hs.not_ge (ed_nonneg ..)
    have hθ : density G U W ≤ 1 - τ := (div_le_iff₀ harea).mpr hs.le
    rw [mul_comm τ]
    exact mul_le_mul_of_nonneg_left (by linarith only [hθ]) (ed_nonneg ..)
  · rw [mul_zero]
    exact mul_nonneg (ed_nonneg ..) (sub_nonneg.mpr (density_le_one ..))

/-- Sparse flags for any disjoint family of diameter at most `η`; there is no coverage,
degree or block-size assumption. -/
theorem sparseFlags_le_of_diameter (G : SimpleGraph V) (B : Finset (Finset V)) {η τ : ℝ}
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id)
    (hdiam : ∀ U ∈ B, ∀ x ∈ U, ∀ x' ∈ U, Stab.dist G x x' ≤ η) (hτ : 0 < τ) :
    sparseFlags G B τ ≤ ((B.biUnion id).card : ℝ) * η / τ := by
  rw [le_div_iff₀ hτ, mul_comm]
  exact (mul_sparseFlags_le_variance ..).trans (variance_le_of_diameter G B hdis hdiam)

/-- Loss from discarding sparse rectangles. The bound in fact holds for all `τ > 0`. -/
theorem sparseFlags_le {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε τ : ℝ}
    (h : Blocks G B R D ε) (hτ : 0 < τ) : sparseFlags G B τ ≤ (ε / τ) * nr V * D := by
  calc sparseFlags G B τ ≤ (ε * nr V * D) / τ := by
          rw [le_div_iff₀ hτ, mul_comm]
          exact (mul_sparseFlags_le_variance ..).trans (variance_le h)
    _ = _ := by ring

/-- Ordered flags inside the covered set are exactly the disjoint sum of the rectangles. -/
theorem coveredFlags_eq (G : SimpleGraph V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) :
    ed G (B.biUnion id) (B.biUnion id) = ∑ U ∈ B, ∑ W ∈ B, ed G U W := by
  have left (W : Finset V) : ed G (B.biUnion id) W = ∑ U ∈ B, ed G U W := sum_biUnion hdis
  rw [left]
  refine sum_congr rfl fun U _ => ?_
  rw [ed_comm, left]
  exact sum_congr rfl fun W _ => ed_comm G W U

/-- The diagonal budget for any nonnegative upper bound on block size. -/
theorem diagonalFlags_le_of_size (G : SimpleGraph V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) {K : ℝ} (hK : 0 ≤ K)
    (hsize : ∀ U ∈ B, (U.card : ℝ) ≤ K) : (∑ U ∈ B, ed G U U) ≤ K * nr V := by
  calc _ ≤ ∑ U ∈ B, K * (U.card : ℝ) := sum_le_sum fun U hU =>
          (ed_le_area ..).trans (mul_le_mul_of_nonneg_right (hsize U hU) (Nat.cast_nonneg _))
    _ = K * ((B.biUnion id).card : ℝ) := by rw [← mul_sum, card_biUnion hdis]; push_cast; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hK

/-- Internal ordered edges cost at most the maximum block size times the order. The
maximum is `0` when `B` is empty. -/
theorem diagonalFlags_le (G : SimpleGraph V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) :
    (∑ U ∈ B, ed G U U) ≤ ((B.sup Finset.card : ℕ) : ℝ) * nr V :=
  diagonalFlags_le_of_size G B hdis (Nat.cast_nonneg _) fun _ hU => Nat.cast_le.mpr (le_sup hU)

private lemma ed_univ_right (G : SimpleGraph V) (S : Finset V) :
    ed G S univ = ∑ v ∈ S, d G v := by simp [ed, d]

/-- Exact number of flags with at least one endpoint outside `S`: count the first endpoint
outside, then those with just the second endpoint outside. -/
theorem flags_sub_ed_eq (G : SimpleGraph V) (S : Finset V) :
    flags G - ed G S S = ed G Sᶜ univ + ed G S Sᶜ := by
  have split (W : Finset V) : ed G S W + ed G Sᶜ W = ed G univ W := sum_add_sum_compl ..
  have h₁ := split univ
  have h₂ := split S
  rw [ed_univ_right G univ] at h₁
  rw [ed_comm G Sᶜ S, ed_comm G univ S] at h₂
  change _ = flags G at h₁
  linarith only [h₁, h₂]

/-- The flags incident with a vertex outside `S` cost at most twice its degree sum. -/
theorem flags_sub_ed_le (G : SimpleGraph V) (S : Finset V) :
    flags G - ed G S S ≤ 2 * ∑ v ∈ Sᶜ, d G v := by
  rw [flags_sub_ed_eq, ed_comm G S Sᶜ, ed_univ_right]
  have h : ed G Sᶜ S ≤ ∑ v ∈ Sᶜ, d G v :=
    sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card inter_subset_left)
  linarith only [h]

/-- Quantitative flag loss at uncovered vertices. The incidence double count does not
assume that the other endpoint was covered. -/
theorem uncoveredFlags_le {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε : ℝ}
    (h : Blocks G B R D ε) :
    flags G - ed G (B.biUnion id) (B.biUnion id) ≤ (2 * ε * (1+ε)) * nr V * D := by
  let S := B.biUnion id
  have hcomp : (Sᶜ.card : ℝ) = nr V - S.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
  have hc : (Sᶜ.card : ℝ) ≤ ε * nr V := by rw [hcomp]; linarith only [h.coverage]
  have hdeg : (∑ v ∈ Sᶜ, d G v) ≤ (Sᶜ.card : ℝ) * ((1+ε)*D) := by
    calc _ ≤ ∑ _v ∈ Sᶜ, (1+ε)*D := sum_le_sum fun v _ => h.deg_hi v
      _ = _ := by simp
  have hprod : (Sᶜ.card : ℝ) * ((1+ε)*D) ≤ (ε * nr V) * ((1+ε)*D) := by
    rcases isEmpty_or_nonempty V with hv | hv
    · have hz := Sᶜ.card_le_univ
      simp at hz
      simp [hz, nr]
    · let v := Classical.choice hv
      exact mul_le_mul_of_nonneg_right hc ((Nat.cast_nonneg _).trans (h.deg_hi v))
  linarith only [flags_sub_ed_le G S, hdeg, hprod]

/-- Flags retained by the quotient: distinct blocks at or above the density threshold.
This counts actual surviving edges, not all slots in the retained rectangles. -/
noncomputable abbrev keptFlags (G : SimpleGraph V) (B : Finset (Finset V)) (τ : ℝ) : ℝ :=
  ∑ U ∈ B, ∑ W ∈ B with U ≠ W ∧ (1-τ) * U.card * W.card ≤ ed G U W, ed G U W

/-- The diagonal and sparse budgets may overlap; their sum bounds everything removed
from the covered set. Equality at the density threshold is retained off the diagonal. -/
theorem coveredFlags_le (G : SimpleGraph V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) (τ : ℝ) :
    ed G (B.biUnion id) (B.biUnion id) ≤ keptFlags G B τ + (∑ U ∈ B, ed G U U) +
      sparseFlags G B τ := by
  rw [coveredFlags_eq G B hdis]
  simp only [keptFlags, sparseFlags, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  have hdiag : ed G U U = ∑ W ∈ B, if U = W then ed G U W else 0 := by simp [hU]
  rw [hdiag]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun W _ => ?_
  by_cases heq : U = W
  · subst W
    by_cases hs : ed G U U < (1-τ) * U.card * U.card <;> simp [hs, ed_nonneg]
  · by_cases hs : (1-τ) * U.card * W.card ≤ ed G U W
    · simp [heq, hs, not_lt.mpr hs]
    · simp [heq, hs, lt_of_not_ge hs]

/-- Total discarded flags for an arbitrary upper bound `K` on block size. -/
theorem discardedFlags_le_of_size {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε τ K : ℝ}
    (h : Blocks G B R D ε) (hτ : 0 < τ) (hK : 0 ≤ K) (hsize : ∀ U ∈ B, (U.card : ℝ) ≤ K) :
    flags G - keptFlags G B τ ≤ (2 * ε * (1+ε) + ε / τ) * nr V * D + K * nr V := by
  linarith only [coveredFlags_le G B h.disjoint τ, uncoveredFlags_le h,
    diagonalFlags_le_of_size G B h.disjoint hK hsize, sparseFlags_le h hτ]

/-- Total finite loss with the actual maximum block size, no assumption on any scale. -/
theorem discardedFlags_le {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε τ : ℝ}
    (h : Blocks G B R D ε) (hτ : 0 < τ) : flags G - keptFlags G B τ ≤
      (2 * ε * (1+ε) + ε / τ) * nr V * D + ((B.sup Finset.card : ℕ) : ℝ) * nr V :=
  discardedFlags_le_of_size h hτ (Nat.cast_nonneg _) fun _ hU => Nat.cast_le.mpr (le_sup hU)

/-- If `R ≤ ρ D`, the diagonal costs at most `(1+ε)ρ nD`. This is the only one of the
three deletions that needs the block-size/degree ratio to be small. -/
theorem discardedFlags_le_of_scale {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε τ ρ : ℝ}
    (h : Blocks G B R D ε) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hR : R ≤ ρ * D) :
    flags G - keptFlags G B τ ≤ (2 * ε * (1+ε) + ε / τ + (1+ε)*ρ) * nr V * D := by
  rcases isEmpty_or_nonempty V with hv | hv
  · simpa [nr] using discardedFlags_le h hτ
  · obtain ⟨he, hd⟩ := scales_nonneg h
    have he' : 0 ≤ 1+ε := by linarith only [he]
    have hh := discardedFlags_le_of_size h hτ (mul_nonneg he' (mul_nonneg hρ hd))
      (fun U hU => (h.size_hi U hU).trans (mul_le_mul_of_nonneg_left hR he'))
    linarith only [hh]

/-- For `ε ≤ τ²`, `R ≤ τ D`, and `0 < τ ≤ 1`, all three deletions together cost at
most `7 τ nD`. Thus one may use `τ = √ε` when `R ≤ √ε D` (and `ε > 0`). -/
theorem discardedFlags_le_seven {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε τ : ℝ}
    (h : Blocks G B R D ε) (hτ : 0 < τ) (hτ' : τ ≤ 1) (heτ : ε ≤ τ^2) (hR : R ≤ τ * D) :
    flags G - keptFlags G B τ ≤ 7 * τ * nr V * D := by
  have hh := discardedFlags_le_of_scale h hτ hτ.le hR
  rcases isEmpty_or_nonempty V with hv | hv
  · simpa [nr] using hh
  · obtain ⟨he, hd⟩ := scales_nonneg h
    have het : ε ≤ τ := heτ.trans (by nlinarith only [mul_nonneg hτ.le (sub_nonneg.mpr hτ')])
    have he2 : 1+ε ≤ 2 := by linarith only [het, hτ']
    have hs : ε / τ ≤ τ := (div_le_iff₀ hτ).mpr (by simpa only [sq] using heτ)
    have hcoef : 2*ε*(1+ε) + ε/τ + (1+ε)*τ ≤ 7*τ := by
      linarith only [mul_le_mul_of_nonneg_left he2 he, mul_le_mul_of_nonneg_right he2 hτ.le,
        het, hs]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)) hd)

/-- Surviving actual flags, using the lower flag count supplied by `Blocks`. -/
theorem keptFlags_ge_of_scale {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε τ ρ : ℝ}
    (h : Blocks G B R D ε) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hR : R ≤ ρ * D) :
    (1 - ε - (2 * ε * (1+ε) + ε / τ + (1+ε)*ρ)) * nr V * D ≤ keptFlags G B τ := by
  linarith only [h.flag_lo, discardedFlags_le_of_scale h hτ hρ hR]

end Erdos713.StabMask
