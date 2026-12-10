import FormalConjecturesUtil

/-!
# Edge-density compression for a partial partition

Finite estimates for the edge-count part of §82. `Eij` counts ordered incidences,
including both orientations on diagonal blocks. `Q` retains only distinct cluster
indices whose block density `p` reaches the threshold. No partition of the whole
vertex type is required.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (C : I → Finset V)

/-- Number of ordered adjacent vertex pairs in the `(i,j)` block. -/
def Eij (i j : I) : ℕ := ∑ x ∈ C i, (G.neighborFinset x ∩ C j).card

/-- Density of the entire rectangle, with zero for a rectangle of zero size. -/
noncomputable def p (i j : I) : ℝ :=
  (Eij G C i j : ℝ) / (((C i).card : ℝ) * (C j).card)

private theorem neighbor_inter (s : Finset V) (x : V) :
    G.neighborFinset x ∩ s = s.filter (G.Adj x) := by
  ext y
  simp [and_comm]

/-- Double-sum form of the ordered incidence count. -/
theorem Eij_eq_sum (i j : I) : Eij G C i j =
    ∑ x ∈ C i, ∑ y ∈ C j, if G.Adj x y then 1 else 0 := by
  simp [Eij, neighbor_inter]

theorem Eij_comm (i j : I) : Eij G C i j = Eij G C j i := by
  rw [Eij_eq_sum, Eij_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  simp only [G.adj_comm x y]

theorem Eij_le (i j : I) : Eij G C i j ≤ (C i).card * (C j).card := by
  calc
    _ ≤ ∑ _x ∈ C i, (C j).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_le_card Finset.inter_subset_right
    _ = _ := by simp

theorem p_comm (i j : I) : p G C i j = p G C j i := by
  rw [p, p, Eij_comm G C i j, mul_comm]

theorem p_nonneg (i j : I) : 0 ≤ p G C i j := by unfold p; positivity

theorem p_le_one (i j : I) : p G C i j ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Eij_le G C i j

/-- The simple quotient graph formed by blocks of density at least `1 - eps`. -/
def Q (eps : ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ 1 - eps ≤ p G C i j
  symm := ⟨fun i j h => ⟨h.1.symm, (p_comm G C i j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {G C} in
@[simp] theorem Q_adj {eps : ℝ} {i j : I} :
    (Q G C eps).Adj i j ↔ i ≠ j ∧ 1 - eps ≤ p G C i j := Iff.rfl

noncomputable instance decidableAdjQ [DecidableEq I] (eps : ℝ) : DecidableRel (Q G C eps).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ 1 - eps ≤ p G C i j))

private def entry (x y : V) : ℝ := if G.Adj x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem entry_comm (x y : V) : entry G x y = entry G y x := by
  simp only [entry, G.adj_comm x y]

private theorem entry_sum (i j : I) :
    ∑ z ∈ C i ×ˢ C j, entry G z.1 z.2 = (Eij G C i j : ℝ) := by
  rw [Finset.sum_product]
  simp only [entry, Finset.sum_boole, Eij, Nat.cast_sum, neighbor_inter]

private theorem p_eq_mean (i j : I) :
    p G C i j = 𝔼 z ∈ C i ×ˢ C j, entry G z.1 z.2 := by
  rw [Finset.expect_eq_sum_div_card, entry_sum, Finset.card_product, Nat.cast_mul, p]

/-- Clearing the density denominator is valid even for an empty block. -/
theorem size_mul_p (i j : I) :
    ((C i).card : ℝ) * (C j).card * p G C i j = Eij G C i j := by
  rw [p_eq_mean, ← Nat.cast_mul, ← Finset.card_product, Finset.card_mul_expect, entry_sum]

/-- The retained masks have the threshold number of ordered incidences. -/
theorem Q_adj_mul_le_Eij {eps : ℝ} {i j : I} (h : (Q G C eps).Adj i j) :
    ((C i).card : ℝ) * (C j).card * (1 - eps) ≤ Eij G C i j := by
  rw [← size_mul_p]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

/-- The missing and present entries partition a block. -/
theorem missing_add_Eij (i j : I) :
    (∑ x ∈ C i, (C j \ G.neighborFinset x).card) + Eij G C i j = (C i).card * (C j).card := by
  rw [Eij, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ C i, (C j).card := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter _ _
    _ = _ := by simp

/-- Missing ordered incidences in a quotient edge. This does not require any size or
neighborhood-diameter hypotheses. -/
theorem Q_adj_missing_le {eps : ℝ} {i j : I} (h : (Q G C eps).Adj i j) :
    (∑ x ∈ C i, ((C j \ G.neighborFinset x).card : ℝ)) ≤ eps * (C i).card * (C j).card := by
  have he : (∑ x ∈ C i, ((C j \ G.neighborFinset x).card : ℝ)) + Eij G C i j =
      ((C i).card : ℝ) * (C j).card := by exact_mod_cast missing_add_Eij G C i j
  linarith only [he, Q_adj_mul_le_Eij G C h]

omit [Fintype V] [DecidableEq V] in
private theorem entry_dist (x y u v : V) :
    |entry G x y - entry G u v| = entry G x y + entry G u v - 2 * entry G x y * entry G u v := by
  by_cases a : G.Adj x y <;> by_cases b : G.Adj u v <;> norm_num [entry, a, b]

/-- The mean mismatch of two independent entries in a binary rectangle is `2 p (1-p)`. -/
private theorem mean_mismatch (i j : I) (hi : (C i).Nonempty) (hj : (C j).Nonempty) :
    2 * p G C i j * (1 - p G C i j) =
      𝔼 z ∈ C i ×ˢ C j, 𝔼 w ∈ C i ×ˢ C j, |entry G z.1 z.2 - entry G w.1 w.2| := by
  have h := hi.product hj
  simp_rw [entry_dist, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_const h, ← Finset.mul_expect, ← Finset.expect_mul, ← Finset.mul_expect, ← p_eq_mean G C i j]
  ring

/-- Average mismatch from replacing only the first endpoint. -/
private noncomputable def rowMismatch (s t : Finset V) : ℝ :=
  𝔼 x ∈ s, 𝔼 u ∈ s, 𝔼 y ∈ t, |entry G x y - entry G u y|

private theorem block_mismatch_le (i j : I) (hi : (C i).Nonempty) (hj : (C j).Nonempty) :
    2 * p G C i j * (1 - p G C i j) ≤ rowMismatch G (C i) (C j) + rowMismatch G (C j) (C i) := by
  rw [mean_mismatch G C i j hi hj]
  calc
    _ ≤ 𝔼 z ∈ C i ×ˢ C j, 𝔼 w ∈ C i ×ˢ C j,
        (|entry G z.1 z.2 - entry G w.1 z.2| + |entry G w.1 z.2 - entry G w.1 w.2|) :=
      Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun w _ => abs_sub_le _ _ _
    _ = _ := by
      simp only [Finset.expect_product, Finset.expect_add_distrib, Finset.expect_const hi,
        Finset.expect_const hj, rowMismatch]
      apply congrArg₂ (· + ·)
      · apply Finset.expect_congr rfl
        intro x _
        exact Finset.expect_comm _ _ _
      · apply Finset.expect_congr rfl
        intro y _
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro v _
        apply Finset.expect_congr rfl
        intro u _
        rw [entry_comm G u y, entry_comm G u v]

private noncomputable def rowCost (s t : Finset V) : ℝ :=
  ∑ x ∈ s, 𝔼 u ∈ s, ∑ y ∈ t, |entry G x y - entry G u y|

omit [Fintype V] [DecidableEq V] in
private theorem weight_rowMismatch (s t : Finset V) :
    (s.card : ℝ) * t.card * rowMismatch G s t = rowCost G s t := by
  rw [mul_comm (s.card : ℝ), mul_assoc, rowMismatch, Finset.card_mul_expect, Finset.mul_sum, rowCost]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_expect]
  simp only [Finset.card_mul_expect]

private theorem entry_row_distance (x u : V) :
    ∑ y : V, |entry G x y - entry G u y| =
      (((G.neighborFinset x \ G.neighborFinset u) ∪ (G.neighborFinset u \ G.neighborFinset x)).card : ℝ) := by
  let s := (G.neighborFinset x \ G.neighborFinset u) ∪ (G.neighborFinset u \ G.neighborFinset x)
  have h (y : V) : |entry G x y - entry G u y| = if y ∈ s then (1 : ℝ) else 0 := by
    by_cases hx : G.Adj x y <;> by_cases hu : G.Adj u y <;> simp [s, entry, hx, hu]
  simp only [h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

variable [Fintype I]

private theorem sizes_sum_le (hdis : Pairwise fun i j => Disjoint (C i) (C j)) :
    (∑ i, ((C i).card : ℝ)) ≤ Fintype.card V := by
  have h : (Finset.univ.biUnion C).card = ∑ i, (C i).card :=
    Finset.card_biUnion fun _ _ _ _ hij => hdis hij
  exact_mod_cast (h ▸ (Finset.univ.biUnion C).card_le_univ : (∑ i, (C i).card) ≤ Fintype.card V)

private theorem rowCost_sum_le (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ i {x u}, x ∈ C i → u ∈ C i →
      (((G.neighborFinset x \ G.neighborFinset u) ∪ (G.neighborFinset u \ G.neighborFinset x)).card : ℝ) ≤ R) :
    (∑ i, ∑ j, rowCost G (C i) (C j)) ≤ Fintype.card V * R := by
  have hall (x u : V) : (∑ j, ∑ y ∈ C j, |entry G x y - entry G u y|) ≤
      ∑ y : V, |entry G x y - entry G u y| := by
    rw [← Finset.sum_biUnion (f := fun y => |entry G x y - entry G u y|) (fun _ _ _ _ hij => hdis hij)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  calc
    _ ≤ ∑ i, (C i).card * R := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∑ x ∈ C i, 𝔼 u ∈ C i, ∑ j, ∑ y ∈ C j, |entry G x y - entry G u y| := by
          simp only [rowCost, Finset.expect_sum_comm]
          rw [Finset.sum_comm]
        _ ≤ ∑ _x ∈ C i, R := by
          apply Finset.sum_le_sum
          intro x hx
          apply Finset.expect_le (hne i)
          intro u hu
          exact (hall x u).trans ((entry_row_distance G x u) ▸ hdiam i hx hu)
        _ = _ := by simp
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (sizes_sum_le C hdis) hR

/-- The total variance of the block densities costs at most one neighborhood diameter
per ambient vertex. All blocks, including the diagonal, enter the sum. -/
theorem mask_variance_le (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ i {x u}, x ∈ C i → u ∈ C i →
      (((G.neighborFinset x \ G.neighborFinset u) ∪ (G.neighborFinset u \ G.neighborFinset x)).card : ℝ) ≤ R) :
    (∑ i, ∑ j, ((C i).card : ℝ) * (C j).card * p G C i j * (1 - p G C i j)) ≤
      Fintype.card V * R := by
  have hb (i j : I) :
      2 * (((C i).card : ℝ) * (C j).card * p G C i j * (1 - p G C i j)) ≤
        rowCost G (C i) (C j) + rowCost G (C j) (C i) := by
    have h := mul_le_mul_of_nonneg_left (block_mismatch_le G C i j (hne i) (hne j))
      (show 0 ≤ ((C i).card : ℝ) * (C j).card by positivity)
    rw [mul_add, weight_rowMismatch, mul_comm ((C i).card : ℝ), weight_rowMismatch] at h
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hb i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => rowCost G (C j) (C i))] at h
  linarith only [h, rowCost_sum_le G C hdis hne hR hdiam]

private theorem entry_neighbors (t : Finset V) (x : V) :
    ∑ y ∈ t, entry G x y = ((G.neighborFinset x ∩ t).card : ℝ) := by
  simp only [entry, Finset.sum_boole, neighbor_inter]

private theorem entry_degree (x : V) : ∑ y : V, entry G x y = (G.degree x : ℝ) := by
  simp only [entry_neighbors, Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]

/-- Summing the blocks counts exactly those ordered edges whose two endpoints are covered. -/
theorem sum_Eij_eq_covered (hdis : Pairwise fun i j => Disjoint (C i) (C j)) :
    (∑ i, ∑ j, (Eij G C i j : ℝ)) =
      ∑ x ∈ Finset.univ.biUnion C, ((G.neighborFinset x ∩ Finset.univ.biUnion C).card : ℝ) := by
  have split (f : V → ℝ) : ∑ x ∈ Finset.univ.biUnion C, f x = ∑ i, ∑ x ∈ C i, f x :=
    Finset.sum_biUnion fun _ _ _ _ hij => hdis hij
  simp_rw [← entry_sum, Finset.sum_product]
  rw [split]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← split, entry_neighbors]

/-- Deleting the uncovered vertices costs at most twice their degree volume in the
ordered-edge count. No nonemptiness, density or size assumptions are needed here. -/
theorem covered_edges_ge (hdis : Pairwise fun i j => Disjoint (C i) (C j)) :
    (∑ x : V, (G.degree x : ℝ)) -
        2 * (∑ x ∈ Finset.univ \ Finset.univ.biUnion C, (G.degree x : ℝ)) ≤
      ∑ i, ∑ j, (Eij G C i j : ℝ) := by
  let U := Finset.univ.biUnion C
  rw [sum_Eij_eq_covered G C hdis]
  have hcross : (∑ x ∈ U, ∑ y ∈ Finset.univ \ U, entry G x y) ≤
      ∑ y ∈ Finset.univ \ U, (G.degree y : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    calc
      _ = ∑ x ∈ U, entry G y x := Finset.sum_congr rfl fun x _ => entry_comm G x y
      _ ≤ ∑ x : V, entry G y x :=
        Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ fun _ _ _ => by unfold entry; positivity
      _ = _ := entry_degree G y
  have hcut (x : V) : (∑ y ∈ Finset.univ \ U, entry G x y) +
      ((G.neighborFinset x ∩ U).card : ℝ) = G.degree x := by
    rw [← entry_neighbors, Finset.sum_sdiff U.subset_univ, entry_degree]
  have hcov := Finset.sum_congr (s₁ := U) rfl fun x _ => hcut x
  rw [Finset.sum_add_distrib] at hcov
  have htotal := Finset.sum_sdiff (f := fun x => (G.degree x : ℝ)) U.subset_univ
  change _ - 2 * (∑ x ∈ Finset.univ \ U, (G.degree x : ℝ)) ≤
    ∑ x ∈ U, ((G.neighborFinset x ∩ U).card : ℝ)
  linarith only [hcross, hcov, htotal]

private theorem dart_weight (H : SimpleGraph I) [DecidableRel H.Adj] (a : ℝ) :
    (∑ i, ∑ j, if H.Adj i j then a else 0) = (Fintype.card H.Dart : ℝ) * a := by
  rw [H.dart_card_eq_sum_degrees, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← H.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]

variable [DecidableEq I]

omit [Fintype I] in
/-- Bookkeeping for one block: a quotient edge, an internal block, or a below-threshold
block that can be charged to the variance. -/
private theorem block_account {hi eps : ℝ} (hhi0 : 0 ≤ hi) (hhi : ∀ i, ((C i).card : ℝ) ≤ hi)
    (heps : 0 < eps) (i j : I) :
    (Eij G C i j : ℝ) ≤ (if (Q G C eps).Adj i j then hi ^ 2 else 0) +
      (if i = j then (C i).card * hi else 0) + (Eij G C i j : ℝ) * (1 - p G C i j) / eps := by
  have hE : (Eij G C i j : ℝ) ≤ ((C i).card : ℝ) * (C j).card := by exact_mod_cast Eij_le G C i j
  have hV : 0 ≤ (Eij G C i j : ℝ) * (1 - p G C i j) / eps :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (p_le_one G C i j))) heps.le
  by_cases h : i = j
  · subst j
    simpa only [SimpleGraph.irrefl, if_false, if_true, zero_add] using
      (hE.trans (mul_le_mul_of_nonneg_left (hhi i) (Nat.cast_nonneg _))).trans (le_add_of_nonneg_right hV)
  · rw [if_neg h]
    by_cases hq : (Q G C eps).Adj i j
    · rw [if_pos hq, add_zero, sq]
      exact (hE.trans (mul_le_mul (hhi i) (hhi j) (Nat.cast_nonneg _) hhi0)).trans (le_add_of_nonneg_right hV)
    · rw [if_neg hq, zero_add, zero_add]
      have hlow : p G C i j < 1 - eps := lt_of_not_ge fun hp => hq ⟨h, hp⟩
      exact (le_div_iff₀ heps).mpr
        (mul_le_mul_of_nonneg_left (by linarith only [hlow] : eps ≤ 1 - p G C i j) (Nat.cast_nonneg _))

/-- Threshold any family of disjoint blocks given a budget `Z` for their total variance. -/
theorem covered_edges_le_of_variance (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    {hi eps Z : ℝ} (hhi0 : 0 ≤ hi) (hhi : ∀ i, ((C i).card : ℝ) ≤ hi) (heps : 0 < eps)
    (hvar : (∑ i, ∑ j, ((C i).card : ℝ) * (C j).card * p G C i j * (1 - p G C i j)) ≤ Z) :
    (∑ i, ∑ j, (Eij G C i j : ℝ)) ≤ (Fintype.card (Q G C eps).Dart : ℝ) * hi ^ 2 +
      (Fintype.card V : ℝ) * hi + Z / eps := by
  have hv : (∑ i, ∑ j, (Eij G C i j : ℝ) * (1 - p G C i j)) ≤ Z := by
    simpa only [size_mul_p] using hvar
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => block_account G C hhi0 hhi heps i j
  have hd (i : I) : (∑ j : I, if i = j then (C i).card * hi else 0) = (C i).card * hi := by simp
  simp only [Finset.sum_add_distrib, dart_weight, hd, ← Finset.sum_div, ← Finset.sum_mul] at h
  exact h.trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (sizes_sum_le C hdis) hhi0))
    (div_le_div_of_nonneg_right hv heps.le))

/-- Finite edge-density compression. `Fintype.card (Q G C eps).Dart` is the number
of **ordered** quotient edges. The second term pays for internal blocks and the
last term for off-diagonal blocks below threshold. -/
theorem covered_edges_le (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ i {x u}, x ∈ C i → u ∈ C i →
      (((G.neighborFinset x \ G.neighborFinset u) ∪ (G.neighborFinset u \ G.neighborFinset x)).card : ℝ) ≤ R)
    {hi eps : ℝ} (hhi0 : 0 ≤ hi) (hhi : ∀ i, ((C i).card : ℝ) ≤ hi) (heps : 0 < eps) :
    (∑ i, ∑ j, (Eij G C i j : ℝ)) ≤ (Fintype.card (Q G C eps).Dart : ℝ) * hi ^ 2 +
      (Fintype.card V : ℝ) * hi + (Fintype.card V : ℝ) * R / eps :=
  covered_edges_le_of_variance G C hdis hhi0 hhi heps (mask_variance_le G C hdis hne hR hdiam)

end Erdos713.Compress
