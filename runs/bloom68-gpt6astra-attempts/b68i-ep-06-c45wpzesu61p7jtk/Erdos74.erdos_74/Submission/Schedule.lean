import Submission.ShortCover

/-!
# An integer budget and a schedule of short odd-walk covers

The budget stays at most `i` through the entire finite-certificate cutoff for
length `scale i`. Taking cumulative unions of the resulting small covers gives
an increasing schedule, with enough room in each scale for both cardinality
bounds used by the shell coloring argument.
-/

open SimpleGraph

namespace E74

/-- The walk-length scale at stage `i`. -/
def scale (i : ℕ) : ℕ := 32 * (i + 1) ^ 4

/-- The largest certificate size required at stage `i`. -/
def cutoff (i : ℕ) : ℕ := (scale i + 2) ^ (i + 2)

lemma scale_mono : Monotone scale := by
  intro i j hij
  exact Nat.mul_le_mul_left 32 (pow_le_pow_left' (Nat.add_le_add_right hij 1) 4)

lemma le_scale (i : ℕ) : i ≤ scale i := by
  have hpow : i + 1 ≤ (i + 1) ^ 4 := le_self_pow (by omega) (by decide)
  unfold scale
  omega

lemma scale_cofinal : ∀ n : ℕ, ∃ i, n ≤ scale i :=
  fun n => ⟨n, le_scale n⟩

lemma cutoff_mono : Monotone cutoff := by
  intro i j hij
  unfold cutoff
  exact (pow_le_pow_left' (Nat.add_le_add_right (scale_mono hij) 2) _).trans
    (pow_le_pow_right' (by omega) (Nat.add_le_add_right hij 2))

lemma scale_le_cutoff (i : ℕ) : scale i ≤ cutoff i := by
  have hpow : scale i + 2 ≤ (scale i + 2) ^ (i + 2) :=
    le_self_pow (by omega) (by omega)
  exact (Nat.le_add_right (scale i) 2).trans hpow

lemma cutoff_unbounded : ∀ n : ℕ, ∃ i, n ≤ cutoff i :=
  fun n => ⟨n, (le_scale n).trans (scale_le_cutoff n)⟩

/-- The least stage whose certificate cutoff reaches `n`. -/
def slowBudget (n : ℕ) : ℕ := Nat.find (cutoff_unbounded n)

lemma le_cutoff_slowBudget (n : ℕ) : n ≤ cutoff (slowBudget n) :=
  Nat.find_spec (cutoff_unbounded n)

lemma slowBudget_le_of_le_cutoff {n i : ℕ} (h : n ≤ cutoff i) : slowBudget n ≤ i :=
  Nat.find_min' (cutoff_unbounded n) h

/-- Although it is small on every certificate range, the integer budget diverges. -/
lemma slowBudget_tendsto : Filter.Tendsto slowBudget Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr ?_
  intro i
  refine ⟨cutoff i + 1, ?_⟩
  intro n hn
  by_contra h
  have hi : slowBudget n ≤ i := by omega
  have hcut := (le_cutoff_slowBudget n).trans (cutoff_mono hi)
  omega

private lemma scale_card_bound (i : ℕ) :
    8 * (i * (i + 1)) * (i + 1) + 1 ≤ scale i := by
  unfold scale
  nlinarith [Nat.zero_le (i ^ 2), Nat.zero_le (i ^ 3), Nat.zero_le (i ^ 4)]

private lemma scale_next_card_bound (i : ℕ) :
    4 * ((i + 1) * (i + 1 + 1)) + 1 ≤ scale i := by
  unfold scale
  nlinarith [Nat.zero_le (i ^ 2), Nat.zero_le (i ^ 3), Nat.zero_le (i ^ 4)]

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A hereditary budget supplies an increasing schedule of short odd-walk
covers with the two cardinality bounds needed for shell coloring. -/
theorem scheduled_covers_of_budget (hb : CutBudget G slowBudget) :
    ∃ F : ℕ → Finset (Sym2 V), F 0 = ∅ ∧ Monotone F ∧
      (∀ i, ShortEven (G.deleteEdges (F i : Set (Sym2 V))) (scale i)) ∧
      (∀ i, 8 * (F i).card * (i + 1) + 1 ≤ scale i) ∧
      (∀ i, 4 * (F (i + 1)).card + 1 ≤ scale i) := by
  classical
  have hsmall : ∀ i : ℕ, ∃ T : Finset (Sym2 V), T.card ≤ i ∧
      ShortEven (G.deleteEdges (T : Set (Sym2 V))) (scale i) := by
    intro i
    apply small_cover_of_budget hb (scale i) i
    intro n hn
    exact slowBudget_le_of_le_cutoff hn
  choose T hTcard hTcover using hsmall
  let F : ℕ → Finset (Sym2 V) := fun i => (Finset.range (i + 1)).biUnion T
  have hTzero : T 0 = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hTcard 0))
  have hFzero : F 0 = ∅ := by simp [F, hTzero]
  have hFmono : Monotone F := by
    intro i j hij
    exact Finset.biUnion_subset_biUnion_of_subset_left T
      (Finset.range_mono (Nat.add_le_add_right hij 1))
  have hFcard : ∀ i, (F i).card ≤ i * (i + 1) := by
    intro i
    calc
      (F i).card ≤ ∑ j ∈ Finset.range (i + 1), (T j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (i + 1), i := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hTcard j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = i * (i + 1) := by simp [Nat.mul_comm]
  have hsub : ∀ i, T i ⊆ F i := fun i =>
    Finset.subset_biUnion_of_mem T (Finset.mem_range.mpr (Nat.lt_succ_self i))
  refine ⟨F, hFzero, hFmono, ?_, ?_, ?_⟩
  · intro i
    exact (hTcover i).of_le (G.deleteEdges_anti (fun _ he => hsub i he))
  · intro i
    calc
      8 * (F i).card * (i + 1) + 1 ≤ 8 * (i * (i + 1)) * (i + 1) + 1 := by
        gcongr
        exact hFcard i
      _ ≤ scale i := scale_card_bound i
  · intro i
    calc
      4 * (F (i + 1)).card + 1 ≤ 4 * ((i + 1) * (i + 1 + 1)) + 1 := by
        gcongr
        exact hFcard (i + 1)
      _ ≤ scale i := scale_next_card_bound i

end E74
