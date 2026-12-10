import Mathlib
import Submission.E101.Extract.JensenBasic

/-!
# The union of all failed descendants costs just one Jensen gap

The inclusion-maximal members of a finite laminar family are a disjoint cover of its
union. Applied to *failed* nodes, they are the first failures as seen from the top,
with no charge at subsequent failing levels. `stopped_budget` works on any such
family of subsets of a top. `bad_budget` applies it on the actual interval of a
nested sequence of partitions. Both endpoints, and every intervening part, are tested.
-/

namespace E101.Jensen

noncomputable section

open Finset

variable {α : Type*}

/-- Intersecting members are comparable by inclusion. -/
def Laminar (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B → A ⊆ B ∨ B ⊆ A

lemma Laminar.subfamily {F G : Finset (Finset α)} (h : Laminar F) (hG : G ⊆ F) : Laminar G :=
  fun A hA B hB => h A (hG hA) B (hG hB)

variable [DecidableEq α]

/-- The maximal cover is *constructed* from all failed nodes; no stopping partition
or optional-stopping identity is required of the caller. -/
lemma maximal_cover (F : Finset (Finset α)) (hF : Laminar F) :
    ∃ K ⊆ F, (K : Set (Finset α)).PairwiseDisjoint id ∧ K.biUnion id = F.biUnion id ∧
      ∀ A ∈ K, Maximal (· ∈ F) A := by
  classical
  let K := F.filter (Maximal (· ∈ F))
  have hK : K ⊆ F := filter_subset _ _
  refine ⟨K, hK, ?_, ?_, fun _ hA => (mem_filter.mp hA).2⟩
  · intro A hA B hB hne
    by_contra hn
    rcases hF A (hK hA) B (hK hB) hn with h | h
    · exact hne (((mem_filter.mp hA).2 : Maximal (· ∈ F) A).eq_of_ge (hK hB) h).symm
    · exact hne (((mem_filter.mp hB).2 : Maximal (· ∈ F) B).eq_of_ge (hK hA) h)
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨A, hK hA, hxA⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      obtain ⟨B, hAB, hB⟩ := F.exists_le_maximal hA
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB.1, hB⟩, hAB hxA⟩

/-- Atoms hit at least once, not a sum of the areas of the failures. -/
def failed (F : Finset (Finset α)) (p : Finset α → Prop) : Finset α := by
  classical exact (F.filter p).biUnion id

lemma mem_failed {F : Finset (Finset α)} {p : Finset α → Prop} {x : α} :
    x ∈ failed F p ↔ ∃ S ∈ F, p S ∧ x ∈ S := by
  classical simp [failed, and_assoc]

/-- Pay for every atom hit by some failure, once. The bill `v` can already be
averaged at a chosen bottom scale. Only the pointwise scalar price at a failing
mean is a hypothesis: disjoint selection, refinement and payment are conclusions. -/
lemma stopped_budget {H : Finset α} {F : Finset (Finset α)} {v : α → ℝ}
    {p : Finset α → Prop} {k : ℝ} (hF : Laminar F) (hin : ∀ S ∈ F, S ⊆ H)
    (hv : ∀ x ∈ H, 0 ≤ v x)
    (price : ∀ S ∈ F, p S → k ≤ deficit (mean H v) (mean S v)) :
    k * (failed F p).card ≤ gap H v := by
  classical
  obtain ⟨K, hK, hdis, hcover, _⟩ := maximal_cover (F.filter p) (hF.subfamily (filter_subset ..))
  let cost := fun x => deficit (mean H v) (v x)
  have hsub : K.biUnion id ⊆ H := biUnion_subset.mpr fun S hS => hin S (mem_filter.mp (hK hS)).1
  have charge (S) (hS : S ∈ K) : ∑ _x ∈ S, k ≤ ∑ x ∈ S, cost x := by
    obtain ⟨hs, hp⟩ := mem_filter.mp (hK hS)
    rw [sum_const, nsmul_eq_mul]
    calc
      (S.card : ℝ) * k ≤ S.card * deficit (mean H v) (mean S v) := by gcongr; exact price S hs hp
      _ ≤ ∑ x ∈ S, cost x := by
        rw [show ∑ x ∈ S, cost x = _ from sum_deficit S (mean H v) v]
        exact le_add_of_nonneg_right (gap_nonneg fun x hx => hv x (hin S hs hx))
  calc
    k * (failed F p).card = ∑ _x ∈ K.biUnion id, k := by
      rw [hcover]; simp [failed, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ K.biUnion id, cost x := by simpa only [sum_biUnion hdis, id_eq] using sum_le_sum charge
    _ ≤ ∑ x ∈ H, cost x := sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
      deficit_nonneg (mean_nonneg hv) (hv x hx)
    _ = gap H v := sum_deficit_mean H v

variable {board : Finset α}

/-- Use a literally finite chain of partitions with the natural-exponent API:
keep its last level constant. No infinite forest has to be supplied. -/
def extendLevels {L : ℕ} (P : Fin (L+1) → Finpartition board) (i : ℕ) : Finpartition board :=
  P ⟨min i L, Nat.lt_succ_of_le (min_le_right ..)⟩

lemma extendLevels_at {L : ℕ} (P : Fin (L+1) → Finpartition board) (i : Fin (L+1)) :
    extendLevels P i.val = P i := by
  unfold extendLevels
  exact congrArg P (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt)))

lemma extendLevels_mono {L : ℕ} {P : Fin (L+1) → Finpartition board} (hP : Monotone P) :
    Monotone (extendLevels P) := fun _ _ hij => hP (show min _ L ≤ min _ L from min_le_min_right L hij)

/-- Nodes inside `H` from a finite interval of levels, fine to coarse. -/
def descendants (P : ℕ → Finpartition board) (j J : ℕ) (H : Finset α) : Finset (Finset α) :=
  ((Icc j J).biUnion fun i => (P i).parts).filter (· ⊆ H)

lemma mem_descendants {P : ℕ → Finpartition board} {j J : ℕ} {S H : Finset α} :
    S ∈ descendants P j J H ↔ (∃ i ∈ Icc j J, S ∈ (P i).parts) ∧ S ⊆ H := by
  simp only [descendants, mem_filter, mem_biUnion]

lemma descendants_laminar {P : ℕ → Finpartition board} (hP : Monotone P)
    (j J : ℕ) (H : Finset α) : Laminar (descendants P j J H) := by
  intro A hA B hB hn
  obtain ⟨⟨i, _, hi⟩, _⟩ := mem_descendants.mp hA
  obtain ⟨⟨l, _, hl⟩, _⟩ := mem_descendants.mp hB
  rcases le_total i l with h | h
  · exact Or.inl (subset_of_meet (hP h) hi hl hn)
  · exact Or.inr (subset_of_meet (hP h) hl hi (fun h' => hn h'.symm))

/-- Lift a scalar failure price to the whole interval of a partition forest.
Means in the hypothesis concern the raw bill. The gap in the conclusion stops at
level `j`, which need not be the finest partition of the atoms. -/
lemma descendant_budget {P : ℕ → Finpartition board} (hP : Monotone P) {j J : ℕ} (hj : j ≤ J)
    {H : Finset α} (hH : H ∈ (P J).parts) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x)
    {p : Finset α → Prop} {k : ℝ}
    (cost : ∀ S ∈ descendants P j J H, p S → k ≤ deficit (mean H f) (mean S f)) :
    k * (failed (descendants P j J H) p).card ≤ gap H (levelMean (P j) f) := by
  apply stopped_budget (descendants_laminar hP j J H) (fun _ hs => (mem_descendants.mp hs).2)
    (fun x _ => levelMean_nonneg (P j) hf x)
  intro S hs hp
  obtain ⟨⟨i, hi, hSi⟩, _⟩ := mem_descendants.mp hs
  rw [mean_levelMean (hP hj) hH, mean_levelMean (hP (mem_Icc.mp hi).1) hSi]
  exact cost S hs hp

/-- Single-bill, two-sided maximal estimate: every descendant whose mean differs
from the top by at least `r` is covered, with price depending only on `A` and `r`.
There is no bound on the number of levels or on the bill at an individual atom. -/
theorem deviation_budget {P : ℕ → Finpartition board} (hP : Monotone P) {j J : ℕ} (hj : j ≤ J)
    {H : Finset α} (hH : H ∈ (P J).parts) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x)
    {A r : ℝ} (ha : mean H f ≤ A) (hr : 0 < r) :
    price A r * (failed (descendants P j J H) (fun S => r ≤ |mean S f - mean H f|)).card ≤
      gap H (levelMean (P j) f) := by
  have hfH (x) (hx : x ∈ H) := hf x ((P J).le hH hx)
  exact descendant_budget hP hj hH hf fun _ hs hsep => price_le_deficit (mean_nonneg hfH) ha
    (mean_nonneg fun x hx => hfH x ((mem_descendants.mp hs).2 hx)) hr.le hsep

/-- The safety margins on a candidate top. -/
def Buffered (H : Finset α) (b w : α → ℝ) (d U : ℝ) : Prop :=
  2*d ≤ mean H b ∧ mean H w ≤ U/2

/-- Common debit per unit failed area for a low-site or high-flag first stop. -/
def rate (d U : ℝ) : ℝ := min (price 1 d) (price (U/2) (U/2))

lemma rate_pos {d U : ℝ} (hd : 0 < d) (hU : 1 ≤ U) : 0 < rate d U := by
  exact lt_min (price_pos zero_le_one hd) (price_pos (by linarith) (by linarith))

/-- The actual failed area: an atom is removed if *any* descendant containing it
fails either test at *any* level from `j` through `J`. -/
def bad (P : ℕ → Finpartition board) (j J : ℕ) (H : Finset α) (b w : α → ℝ) (d U : ℝ) : Finset α :=
  failed (descendants P j J H) (fun S => mean S b < d) ∪
  failed (descendants P j J H) (fun S => U < mean S w)

/-- Pointwise reading of the bad set. Off this set *every* tested mean at the
atom passes; this is stronger than a different exceptional set at each level. -/
lemma mem_bad_iff {P : ℕ → Finpartition board} (hP : Monotone P) {j J : ℕ}
    {H : Finset α} (hH : H ∈ (P J).parts) {x : α} {b w : α → ℝ} {d U : ℝ} :
    x ∈ bad P j J H b w d U ↔ x ∈ H ∧ ∃ i ∈ Icc j J,
      levelMean (P i) b x < d ∨ U < levelMean (P i) w x := by
  have hit (p : Finset α → Prop) : x ∈ failed (descendants P j J H) p ↔
      x ∈ H ∧ ∃ i ∈ Icc j J, p ((P i).part x) := by
    rw [mem_failed]
    constructor
    · rintro ⟨S, hS, hp, hx⟩
      obtain ⟨⟨i, hi, hSi⟩, hSH⟩ := mem_descendants.mp hS
      exact ⟨hSH hx, i, hi, (P i).part_eq_of_mem hSi hx ▸ hp⟩
    · rintro ⟨hx, i, hi, hfail⟩
      have hxB := (P J).le hH hx
      have hSi := (P i).part_mem.mpr hxB
      have hxi := (P i).mem_part hxB
      refine ⟨_, mem_descendants.mpr ⟨⟨i, hi, hSi⟩, ?_⟩, hfail, hxi⟩
      exact subset_of_meet (hP (mem_Icc.mp hi).2) hSi hH (not_disjoint_iff.mpr ⟨x, hxi, hx⟩)
  rw [bad, mem_union, hit, hit]
  unfold levelMean
  constructor
  · rintro (⟨hx, i, hi, hb⟩ | ⟨hx, i, hi, hw⟩)
    · exact ⟨hx, i, hi, Or.inl hb⟩
    · exact ⟨hx, i, hi, Or.inr hw⟩
  · rintro ⟨hx, i, hi, hb | hw⟩
    · exact Or.inl ⟨hx, i, hi, hb⟩
    · exact Or.inr ⟨hx, i, hi, hw⟩

/-- One top, two bills, arbitrarily many tested levels. The right side consists of
just the two endpoint gaps; it does not use the energy at the scale of single atoms. -/
theorem bad_budget {P : ℕ → Finpartition board} (hP : Monotone P) {j J : ℕ} (hj : j ≤ J)
    {H : Finset α} (hH : H ∈ (P J).parts) {b w : α → ℝ} (hb : ∀ x ∈ board, 0 ≤ b x)
    (hb₁ : ∀ x ∈ board, b x ≤ 1) (hw : ∀ x ∈ board, 0 ≤ w x) {d U : ℝ} (hd : 0 < d)
    (hU : 1 ≤ U) (hok : Buffered H b w d U) :
    rate d U * (bad P j J H b w d U).card ≤ gap H (levelMean (P j) b) + gap H (levelMean (P j) w) := by
  let F := descendants P j J H
  have hbH := mean_le_of_le zero_le_one (fun x hx => hb₁ x ((P J).le hH hx))
  have hwH := mean_nonneg (fun x hx => hw x ((P J).le hH hx))
  have low := descendant_budget hP hj hH hb (p := fun S => mean S b < d) (k := rate d U)
    (fun S hs hlow => (min_le_left ..).trans (low_price hd.le hok.1 hbH
      (mean_nonneg fun x hx => hb x ((P J).le hH ((mem_descendants.mp hs).2 hx))) hlow.le))
  have high := descendant_budget hP hj hH hw (p := fun S => U < mean S w) (k := rate d U)
    (fun _ _ hhigh => (min_le_right ..).trans (high_price hU hwH hok.2 hhigh.le))
  unfold bad
  calc
    _ ≤ rate d U * ((failed F (fun S => mean S b < d)).card + (failed F (fun S => U < mean S w)).card) := by
      apply mul_le_mul_of_nonneg_left _ (rate_pos hd hU).le
      exact_mod_cast card_union_le _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add low high

end

end E101.Jensen
