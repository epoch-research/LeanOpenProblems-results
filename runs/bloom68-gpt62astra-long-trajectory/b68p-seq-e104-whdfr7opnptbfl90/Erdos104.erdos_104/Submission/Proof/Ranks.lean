import FormalConjecturesUtil

/-! # Tie-broken ranks of finitely many moving labels

`rank v t i` counts labels preceding `i` in lexicographic order on `(v t i, i)`.
Labels at one height occupy a single rank block. Rank movement is controlled by
pairwise order flips, and fixed dummy heights turn rank proximity into height
proximity even when the two ranks are measured at different times.
-/

namespace Audit104.Ranks

open Finset
open scoped Classical

noncomputable section

variable {M : ℕ} {v : ℕ → Fin M → ℝ} {t s : ℕ} {i j k : Fin M}

/-- Strict order at one time, breaking equal heights by increasing label. -/
def Precedes (v : ℕ → Fin M → ℝ) (t : ℕ) (i j : Fin M) : Prop :=
  v t i < v t j ∨ v t i = v t j ∧ i < j

@[simp] theorem not_precedes_self : ¬ Precedes v t i i := by simp [Precedes]

theorem Precedes.value_le (h : Precedes v t i j) : v t i ≤ v t j :=
  h.elim LT.lt.le (fun he ↦ he.1.le)

theorem Precedes.trans (hij : Precedes v t i j) (hjk : Precedes v t j k) : Precedes v t i k := by
  rcases hij with hv | ⟨he, hl⟩
  · exact Or.inl (hv.trans_le hjk.value_le)
  rcases hjk with hv | ⟨he', hl'⟩
  · exact Or.inl (he.trans_lt hv)
  · exact Or.inr ⟨he.trans he', hl.trans hl'⟩

theorem precedes_or_precedes_of_ne (hne : i ≠ j) : Precedes v t i j ∨ Precedes v t j i := by
  rcases lt_trichotomy (v t i) (v t j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hne with hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hl⟩)
  · exact Or.inr (Or.inl h)

/-- In the label-favored direction it is the weak height comparison that matters. -/
theorem precedes_iff_le_of_label_lt (h : i < j) : Precedes v t i j ↔ v t i ≤ v t j := by
  simp [Precedes, h, le_iff_lt_or_eq]

theorem precedes_iff_lt_of_not_label_lt (h : ¬ i < j) : Precedes v t i j ↔ v t i < v t j := by
  simp [Precedes, h]

/-- The initial segment strictly before `i`. -/
def precedents (v : ℕ → Fin M → ℝ) (t : ℕ) (i : Fin M) : Finset (Fin M) :=
  univ.filter fun a ↦ Precedes v t a i

@[simp] theorem mem_precedents : k ∈ precedents v t i ↔ Precedes v t k i := by simp [precedents]

/-- Zero-based rank as a natural number. -/
def rank (v : ℕ → Fin M → ℝ) (t : ℕ) (i : Fin M) : ℕ := (precedents v t i).card

theorem rank_lt (v : ℕ → Fin M → ℝ) (t : ℕ) (i : Fin M) : rank v t i < M := by
  have h : precedents v t i ⊂ univ :=
    (ssubset_iff_of_subset (subset_univ _)).2 ⟨i, mem_univ i, by simp⟩
  simpa only [rank, card_univ, Fintype.card_fin] using card_lt_card h

theorem rank_lt_rank_of_precedes (h : Precedes v t i j) : rank v t i < rank v t j := by
  have hsub : precedents v t i ⊆ precedents v t j := fun a ha ↦
    mem_precedents.mpr ((mem_precedents.mp ha).trans h)
  exact card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨i, mem_precedents.mpr h, by simp⟩)

theorem rank_lt_rank_of_value_lt (h : v t i < v t j) : rank v t i < rank v t j :=
  rank_lt_rank_of_precedes (Or.inl h)

theorem rank_injective (v : ℕ → Fin M → ℝ) (t : ℕ) : Function.Injective (rank v t) := by
  intro a b he
  by_contra hn
  rcases precedes_or_precedes_of_ne (v := v) (t := t) hn with h | h
  · exact (rank_lt_rank_of_precedes h).ne he
  · exact (rank_lt_rank_of_precedes h).ne he.symm

theorem rank_lt_rank_iff : rank v t i < rank v t j ↔ Precedes v t i j := by
  refine ⟨fun h ↦ ?_, rank_lt_rank_of_precedes⟩
  have hn : i ≠ j := fun he ↦ h.ne (congrArg (rank v t) he)
  exact (precedes_or_precedes_of_ne hn).resolve_right fun h' ↦ h.not_gt (rank_lt_rank_of_precedes h')

/-- The rank with its range bound. -/
def finRank (v : ℕ → Fin M → ℝ) (t : ℕ) (i : Fin M) : Fin M := ⟨rank v t i, rank_lt v t i⟩

theorem finRank_bijective (v : ℕ → Fin M → ℝ) (t : ℕ) : Function.Bijective (finRank v t) :=
  Finite.injective_iff_bijective.mp fun _ _ h ↦ rank_injective v t (congrArg Fin.val h)

/-- The permutation from labels to zero-based ranks at time `t`. -/
def rankEquiv (v : ℕ → Fin M → ℝ) (t : ℕ) : Fin M ≃ Fin M :=
  Equiv.ofBijective (finRank v t) (finRank_bijective v t)

@[simp] theorem rankEquiv_apply_val : (rankEquiv v t i).val = rank v t i := rfl

/-- Labels strictly below height `y`. -/
def below (v : ℕ → Fin M → ℝ) (t : ℕ) (y : ℝ) : Finset (Fin M) :=
  univ.filter fun a ↦ v t a < y

/-- All labels at `y`, including any label being queried. -/
def ties (v : ℕ → Fin M → ℝ) (t : ℕ) (y : ℝ) : Finset (Fin M) :=
  univ.filter fun a ↦ v t a = y

@[simp] theorem mem_below {y : ℝ} : i ∈ below v t y ↔ v t i < y := by simp [below]

@[simp] theorem mem_ties {y : ℝ} : i ∈ ties v t y ↔ v t i = y := by simp [ties]

/-- Every label at `y` lies in the same half-open block, of length exactly the tie count. -/
theorem rank_mem_tie_block {y : ℝ} (hi : v t i = y) :
    rank v t i ∈ Ico (below v t y).card ((below v t y).card + (ties v t y).card) := by
  have hlow : below v t y ⊆ precedents v t i := fun a ha ↦
    mem_precedents.mpr (Or.inl ((mem_below.mp ha).trans_eq hi.symm))
  have hupp : precedents v t i ⊆ below v t y ∪ ties v t y := by
    intro a ha
    rcases mem_precedents.mp ha with h | ⟨h, _⟩
    · exact mem_union_left _ (mem_below.mpr (h.trans_eq hi))
    · exact mem_union_right _ (mem_ties.mpr (h.trans hi))
  have hstrict := (ssubset_iff_of_subset hupp).2
    ⟨i, mem_union_right _ (mem_ties.mpr hi), by simp⟩
  exact mem_Ico.mpr ⟨card_le_card hlow, (card_lt_card hstrict).trans_le (card_union_le ..)⟩

/-- The distance between any two tied ranks is *strictly less* than the tie count. -/
theorem rank_dist_lt_tie_card (h : v t i = v t j) :
    Nat.dist (rank v t i) (rank v t j) < (ties v t (v t i)).card := by
  have hi := mem_Ico.mp (rank_mem_tie_block (v := v) (t := t) (i := i) rfl)
  have hj := mem_Ico.mp (rank_mem_tie_block h.symm)
  unfold Nat.dist
  omega

/- Movement from changed precedents. -/

/-- Changing a predicate on a finite set changes its count by at most the number
of elements at which its truth value flips. -/
theorem dist_card_filter_le_card_flips {α : Type*} (U : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    Nat.dist (U.filter P).card (U.filter Q).card ≤ (U.filter fun a ↦ P a ↔ ¬ Q a).card := by
  let A := U.filter P
  let B := U.filter Q
  let F := U.filter fun a ↦ P a ↔ ¬ Q a
  have hab : A \ B ⊆ F := by
    intro a ha
    simp only [A, B, F, mem_sdiff, mem_filter] at ha ⊢
    tauto
  have hba : B \ A ⊆ F := by
    intro a ha
    simp only [A, B, F, mem_sdiff, mem_filter] at ha ⊢
    tauto
  have h₁ := (le_card_sdiff B A).trans (card_le_card hab)
  have h₂ := (le_card_sdiff A B).trans (card_le_card hba)
  change Nat.dist A.card B.card ≤ F.card
  unfold Nat.dist
  omega

/-- The directed lexicographic comparison has different truth values at `t` and `s`. -/
def Flips (v : ℕ → Fin M → ℝ) (t s : ℕ) (i j : Fin M) : Prop :=
  Precedes v t i j ↔ ¬ Precedes v s i j

/-- Edges `t → t+1`, `t < T`, where a specified ordered pair flips. -/
def flipTimes (v : ℕ → Fin M → ℝ) (T : ℕ) (i j : Fin M) : Finset ℕ :=
  (range T).filter fun t ↦ Flips v t (t + 1) i j

/-- A label's rank can move only to the extent that its own precedents change. -/
theorem rank_dist_le_changed_precedents : Nat.dist (rank v t i) (rank v s i) ≤
    (univ.filter fun a ↦ Flips v t s a i).card := by
  refine (dist_card_filter_le_card_flips univ (fun a ↦ Precedes v t a i)
    (fun a ↦ Precedes v s a i)).trans (card_le_card ?_)
  intro a ha
  exact mem_filter.mpr (mem_filter.mp ha)

/-- Non-uniform form: sum the actual pair budgets. `T` counts edges, not vertices. -/
theorem total_rank_movement_le_pair_flips (v : ℕ → Fin M → ℝ) (T : ℕ) :
    ∑ t ∈ range T, ∑ i : Fin M, Nat.dist (rank v t i) (rank v (t + 1) i) ≤
      ∑ i : Fin M, ∑ a : Fin M, (flipTimes v T a i).card := by
  let f (t : ℕ) (i a : Fin M) : ℕ := if Flips v t (t + 1) a i then 1 else 0
  calc
    _ ≤ ∑ t ∈ range T, ∑ i : Fin M, (univ.filter fun a ↦ Flips v t (t + 1) a i).card :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ rank_dist_le_changed_precedents
    _ = ∑ t ∈ range T, ∑ i : Fin M, ∑ a : Fin M, f t i a := by simp [f]
    _ = ∑ i : Fin M, ∑ t ∈ range T, ∑ a : Fin M, f t i a := sum_comm
    _ = ∑ i : Fin M, ∑ a : Fin M, ∑ t ∈ range T, f t i a :=
      sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by simp [f, flipTimes]

/-- With at most `C` flips per ordered pair, total rank movement is at most `C * M²`. -/
theorem total_rank_movement_le (v : ℕ → Fin M → ℝ) (T C : ℕ)
    (h : ∀ i j, (flipTimes v T i j).card ≤ C) :
    ∑ t ∈ range T, ∑ i : Fin M, Nat.dist (rank v t i) (rank v (t + 1) i) ≤ C * M ^ 2 := by
  calc
    _ ≤ _ := total_rank_movement_le_pair_flips v T
    _ ≤ ∑ _i : Fin M, ∑ _a : Fin M, C := sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦ h a i
    _ = _ := by simp [pow_two, Nat.mul_left_comm, Nat.mul_comm]

/-- An interface in terms of ordinary strict and weak height comparisons (no lex order
in the hypotheses). Ties choose which comparison is used, not an extra flip budget. -/
theorem total_rank_movement_le_of_value_flips (v : ℕ → Fin M → ℝ) (T C : ℕ)
    (hlt : ∀ i j, ((range T).filter fun t ↦
      (v t i < v t j) ↔ ¬ (v (t + 1) i < v (t + 1) j)).card ≤ C)
    (hle : ∀ i j, ((range T).filter fun t ↦
      (v t i ≤ v t j) ↔ ¬ (v (t + 1) i ≤ v (t + 1) j)).card ≤ C) :
    ∑ t ∈ range T, ∑ i : Fin M, Nat.dist (rank v t i) (rank v (t + 1) i) ≤ C * M ^ 2 := by
  apply total_rank_movement_le
  intro i j
  by_cases h : i < j
  · simpa only [flipTimes, Flips, precedes_iff_le_of_label_lt h] using hle i j
  · simpa only [flipTimes, Flips, precedes_iff_lt_of_not_label_lt h] using hlt i j

/- Two-time comparison with horizontal dummy labels. -/

/-- Across two times, a gap larger than the common movement allowance preserves
*all* old precedents in the new initial segment. Every strictly intermediate
label in `E`, and the old endpoint `i` itself, contribute additional precedents. -/
theorem rank_add_card_lt_of_separated {η : ℝ} (hmove : ∀ a, v s a ≤ v t a + η)
    (hgap : v t i + η < v s j) (E : Finset (Fin M))
    (ht : ∀ a ∈ E, v t i < v t a) (hs : ∀ a ∈ E, v s a < v s j) :
    rank v t i + E.card < rank v s j := by
  have hsub : precedents v t i ∪ E ⊆ precedents v s j := by
    intro a ha
    apply mem_precedents.mpr
    rcases mem_union.mp ha with h | h
    · exact Or.inl ((hmove a).trans_lt
        ((add_le_add (mem_precedents.mp h).value_le (le_refl η)).trans_lt hgap))
    · exact Or.inl (hs a h)
  have hdis : Disjoint (precedents v t i) E := disjoint_left.mpr fun a ha he ↦
    (ht a he).not_ge (mem_precedents.mp ha).value_le
  have hi : i ∉ precedents v t i ∪ E := by
    intro h
    rcases mem_union.mp h with h | h
    · exact not_precedes_self (mem_precedents.mp h)
    · exact (lt_irrefl _ (ht i h))
  have hij : i ∈ precedents v s j := mem_precedents.mpr (Or.inl ((hmove i).trans_lt hgap))
  calc
    rank v t i + E.card = (precedents v t i ∪ E).card := (card_union_of_disjoint hdis).symm
    _ < rank v s j := card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨i, hij, hi⟩)

/-- The `k`th division point of `D` equal intervals. -/
def gridLevel (lo hi : ℝ) (D k : ℕ) : ℝ := lo + (k : ℝ) * ((hi - lo) / D)

@[simp] theorem gridLevel_last (lo hi : ℝ) {D : ℕ} (hD : 0 < D) : gridLevel lo hi D D = hi := by
  have hn : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
  rw [gridLevel, mul_comm (D : ℝ), div_mul_cancel₀ _ hn]
  ring

theorem gridLevel_strictMono {lo hi : ℝ} {D : ℕ} (h : lo < hi) (hD : 0 < D) :
    StrictMono (gridLevel lo hi D) := fun _ _ hab ↦
  add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab)
    (div_pos (sub_pos.mpr h) (Nat.cast_pos.mpr hD))) lo

/-- A gap longer than `n` mesh widths contains `n` consecutive *strictly interior*
division points. Endpoints of the gap need not themselves be grid points. -/
theorem exists_grid_run {lo hi x y : ℝ} {D n : ℕ} (h : lo < hi) (hD : 0 < D)
    (hx : lo ≤ x) (hy : y ≤ hi) (hgap : x + (n : ℝ) * ((hi - lo) / D) < y) :
    ∃ b : ℕ, 0 < b ∧ ∀ q : Fin n, b + q.val < D ∧
      x < gridLevel lo hi D (b + q.val) ∧ gridLevel lo hi D (b + q.val) < y := by
  let δ : ℝ := (hi - lo) / D
  have hδ : 0 < δ := div_pos (sub_pos.mpr h) (Nat.cast_pos.mpr hD)
  let m := ⌊(x - lo) / δ⌋₊
  have hm : (m : ℝ) * δ ≤ x - lo := (le_div_iff₀ hδ).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) hδ.le))
  have hm' : x - lo < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hfirst : x < gridLevel lo hi D (m + 1) := by
    change x < lo + (((m + 1 : ℕ) : ℝ) * δ)
    push_cast
    linarith only [hm']
  have hlast : gridLevel lo hi D (m + n) < y := by
    change lo + (((m + n : ℕ) : ℝ) * δ) < y
    change x + (n : ℝ) * δ < y at hgap
    push_cast
    linarith only [hm, hgap]
  have mono := gridLevel_strictMono h hD
  refine ⟨m + 1, Nat.succ_pos _, fun q ↦ ?_⟩
  have hz : gridLevel lo hi D (m + 1 + q.val) < y :=
    (mono.monotone (by have := q.isLt; omega : m + 1 + q.val ≤ m + n)).trans_lt hlast
  refine ⟨mono.lt_iff_lt.mp ?_, hfirst.trans_le (mono.monotone (by omega)), hz⟩
  rw [gridLevel_last _ _ hD]
  exact hz.trans_le hy

/-- Only the `D-1` *interior* levels need dummy labels; endpoint dummies are optional.
Each interior level must have a single witness label taking that height at both times. -/
def HasDummyGrid (v : ℕ → Fin M → ℝ) (t s : ℕ) (lo hi : ℝ) (D : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < D → ∃ d : Fin M,
    v t d = gridLevel lo hi D k ∧ v s d = gridLevel lo hi D k

theorem HasDummyGrid.symm {lo hi : ℝ} {D : ℕ} (g : HasDummyGrid v t s lo hi D) :
    HasDummyGrid v s t lo hi D := by
  intro k hk hD
  obtain ⟨d, ht, hs⟩ := g k hk hD
  exact ⟨d, hs, ht⟩

/-- Convenient constructor for dummies indexed by `Fin D`, at the left endpoints
of the `D` mesh cells. Their label map need not be assumed injective. -/
theorem HasDummyGrid.of_labels {lo hi : ℝ} {D : ℕ} (d : Fin D → Fin M)
    (ht : ∀ q, v t (d q) = gridLevel lo hi D q.val)
    (hs : ∀ q, v s (d q) = gridLevel lo hi D q.val) : HasDummyGrid v t s lo hi D :=
  fun k _ hk ↦ ⟨d ⟨k, hk⟩, ht ⟨k, hk⟩, hs ⟨k, hk⟩⟩

/-- Directed version: only an upper bound on upward movement, a lower bound at the
first endpoint and an upper bound at the second are needed. -/
theorem sub_le_max_of_rank_le {lo hi η : ℝ} {D R : ℕ} (hD : 0 < D)
    (g : HasDummyGrid v t s lo hi D) (hη : 0 ≤ η) (hmove : ∀ a, v s a ≤ v t a + η)
    (hx : lo ≤ v t i) (hy : v s j ≤ hi) (hr : rank v s j ≤ rank v t i + R) :
    v s j - v t i ≤ max η ((R : ℝ) * ((hi - lo) / D)) := by
  by_contra! h
  have hgap : v t i + η < v s j := by linarith only [(le_max_left _ _).trans_lt h]
  have hwide : v t i + (R : ℝ) * ((hi - lo) / D) < v s j := by
    linarith only [(le_max_right _ _).trans_lt h]
  have hwidth : lo < hi := by linarith only [hx, hy, hgap, hη]
  obtain ⟨b, hb, hz⟩ := exists_grid_run hwidth hD hx hy hwide
  choose d ht hs using fun q : Fin R ↦ g (b + q.val) (by omega) (hz q).1
  have hinj : Function.Injective d := by
    intro q r he
    have hk := (gridLevel_strictMono hwidth hD).injective
      ((ht q).symm.trans ((congrArg (v t) he).trans (ht r)))
    exact Fin.ext (Nat.add_left_cancel hk)
  let E := univ.image d
  have hE : E.card = R := by simp [E, card_image_of_injective _ hinj]
  have ht' (a : Fin M) (ha : a ∈ E) : v t i < v t a := by
    obtain ⟨q, _, rfl⟩ := mem_image.mp ha
    exact (hz q).2.1.trans_eq (ht q).symm
  have hs' (a : Fin M) (ha : a ∈ E) : v s a < v s j := by
    obtain ⟨q, _, rfl⟩ := mem_image.mp ha
    exact (hs q).trans_lt (hz q).2.2
  have := rank_add_card_lt_of_separated hmove hgap E ht' hs'
  omega

/-- Two-time height estimate. If the gap exceeds `η`, all the old precedents
persist, and strictly intermediate dummy levels force a rank separation. Hence
we get a *maximum*, not a sum of the two errors. In particular `R = 0` costs
only `η`. All labels, not just `i` and `j`, must satisfy the motion bound. -/
theorem abs_sub_le_max_of_rank_dist {lo hi η : ℝ} {D R : ℕ} (hD : 0 < D)
    (g : HasDummyGrid v t s lo hi D) (hmove : ∀ a, |v t a - v s a| ≤ η)
    (hx : v t i ∈ Set.Icc lo hi) (hy : v s j ∈ Set.Icc lo hi)
    (hr : Nat.dist (rank v t i) (rank v s j) ≤ R) :
    |v t i - v s j| ≤ max η ((R : ℝ) * ((hi - lo) / D)) := by
  have hη := (abs_nonneg _).trans (hmove i)
  unfold Nat.dist at hr
  refine abs_sub_le_iff.mpr ⟨sub_le_max_of_rank_le hD g.symm hη ?_ hy.1 hx.2 (by omega),
    sub_le_max_of_rank_le hD g hη ?_ hx.1 hy.2 (by omega)⟩
  · intro a; linarith only [(abs_sub_le_iff.mp (hmove a)).1]
  · intro a; linarith only [(abs_sub_le_iff.mp (hmove a)).2]

/-- Additive mesh-width formulation, with constants `1` for both terms. -/
theorem abs_sub_le_of_rank_dist {lo hi η : ℝ} {D R : ℕ} (hD : 0 < D)
    (g : HasDummyGrid v t s lo hi D) (hmove : ∀ a, |v t a - v s a| ≤ η)
    (hx : v t i ∈ Set.Icc lo hi) (hy : v s j ∈ Set.Icc lo hi)
    (hr : Nat.dist (rank v t i) (rank v s j) ≤ R) :
    |v t i - v s j| ≤ (hi - lo) * ((R : ℝ) + 1) / D + η := by
  have hη := (abs_nonneg _).trans (hmove i)
  have hδ := div_nonneg (sub_nonneg.mpr (hx.1.trans hx.2)) (Nat.cast_nonneg (α := ℝ) D)
  have hR := mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hδ
  calc
    _ ≤ _ := abs_sub_le_max_of_rank_dist hD g hmove hx hy hr
    _ ≤ ((R : ℝ) + 1) * ((hi - lo) / D) + η := by
      rw [add_mul, one_mul]
      exact max_le (by linarith only [hR, hδ]) (by linarith only [hη, hδ])
    _ = _ := by ring

end
end Audit104.Ranks
