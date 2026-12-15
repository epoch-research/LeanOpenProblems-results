import Mathlib

/-!
# Arithmetic of the Bukh–Conlon floor placement

The `k` marked leaves are attached at the zero-indexed positions
`⌊j*a/k⌋` (`0 ≤ j < k`).  For a prefix of length `n`, the number of
marks is `⌈n*k/a⌉`.  A one-dimensional discrepancy argument controls
marks on *arbitrary* sets of path vertices in terms of their run starts.
The argument permits `k ≥ a`, i.e. the densified construction.
-/

open Finset

namespace E571CanonicalArithmetic

/-- Number of floor-placement marks before position `n`. -/
def marksBefore (a k n : ℕ) : ℕ := (n * k) ⌈/⌉ a

/-- The discrepancy between the ceiling and its unrounded value. -/
def discrepancy (a k n : ℕ) : ℕ := a * marksBefore a k n - n * k

lemma prefix_lower {a k n : ℕ} (ha : 0 < a) : n * k ≤ a * marksBefore a k n := by
  simpa [marksBefore] using (le_smul_ceilDiv (a := a) (b := n * k) ha)

lemma prefix_upper {a k n : ℕ} (ha : 0 < a) : a * marksBefore a k n < n * k + a := by
  have hd := Nat.div_mul_le_self (n * k + a - 1) a
  rw [marksBefore, Nat.ceilDiv_eq_add_pred_div]
  have hn : 0 < n * k + a := by omega
  have hs : n * k + a - 1 < n * k + a := Nat.sub_lt hn (by omega)
  nlinarith

lemma prefix_mono {a k n m : ℕ} (ha : 0 < a) (h : n ≤ m) :
    marksBefore a k n ≤ marksBefore a k m := by
  apply (ceilDiv_le_iff_le_mul ha).2
  exact (Nat.mul_le_mul_right k h).trans (prefix_lower ha)

lemma prefix_zero (a k : ℕ) : marksBefore a k 0 = 0 := by simp [marksBefore]

lemma prefix_full {a k : ℕ} (ha : 0 < a) : marksBefore a k a = k := by
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul ha).2
    simp
  · have h := prefix_lower (a := a) (k := k) (n := a) ha
    exact Nat.le_of_mul_le_mul_left h ha

lemma discrepancy_add {a k n : ℕ} (ha : 0 < a) :
    discrepancy a k n + n * k = a * marksBefore a k n :=
  Nat.sub_add_cancel (prefix_lower ha)

lemma discrepancy_lt {a k n : ℕ} (ha : 0 < a) : discrepancy a k n < a := by
  have h₁ := discrepancy_add (a := a) (k := k) (n := n) ha
  have h₂ := prefix_upper (a := a) (k := k) (n := n) ha
  omega

lemma discrepancy_zero (a k : ℕ) : discrepancy a k 0 = 0 := by simp [discrepancy, marksBefore]

lemma discrepancy_full {a k : ℕ} (ha : 0 < a) : discrepancy a k a = 0 := by
  simp [discrepancy, prefix_full ha]

/-- How many marks lie at position `n`. -/
def weight (a k n : ℕ) : ℕ := marksBefore a k (n + 1) - marksBefore a k n

lemma weight_add_prefix {a k n : ℕ} (ha : 0 < a) :
    weight a k n + marksBefore a k n = marksBefore a k (n + 1) :=
  Nat.sub_add_cancel (prefix_mono ha (Nat.le_succ n))

lemma discrepancy_step {a k n : ℕ} (ha : 0 < a) :
    k + discrepancy a k (n + 1) + a * marksBefore a k n =
      a * weight a k n + discrepancy a k n + a * marksBefore a k n := by
  have h₀ := discrepancy_add (a := a) (k := k) (n := n) ha
  have h₁ := discrepancy_add (a := a) (k := k) (n := n + 1) ha
  have hw := weight_add_prefix (a := a) (k := k) (n := n) ha
  nlinarith

/-- Indicators of selected core vertices, their marked leaves, and runs that
start strictly after the first core vertex. -/
def selectedCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if i ∈ S then 1 else 0

def markCount (a k : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if i ∈ S then weight a k i else 0

def runCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if i ∈ S ∧ 0 < i ∧ i - 1 ∉ S then 1 else 0

/-- The potential is present precisely when the prefix ends inside a selected run. -/
def activeDiscrepancy (a k : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ :=
  if 0 < n ∧ n - 1 ∈ S then discrepancy a k n else 0

/-- Prefix invariant: each marked leaf pays `a`, and each later run start
pays another `a`; the remaining slack is a bounded ceiling discrepancy. -/
theorem prefix_invariant (a k : ℕ) (ha : 0 < a) (S : Finset ℕ) (n : ℕ) :
    k * selectedCount S n + activeDiscrepancy a k S n ≤
      a * (markCount a k S n + runCount S n) := by
  induction n with
  | zero => simp [selectedCount, markCount, runCount, activeDiscrepancy]
  | succ n ih =>
    have hstep := discrepancy_step (a := a) (k := k) (n := n) ha
    have hlt := discrepancy_lt (a := a) (k := k) (n := n) ha
    simp only [selectedCount, markCount, runCount, Finset.sum_range_succ] at ih ⊢
    by_cases hs : n ∈ S
    · by_cases hn : n = 0
      · subst n
        simp [activeDiscrepancy, hs, discrepancy_zero] at *
        nlinarith
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        by_cases hp : n - 1 ∈ S
        · simp only [activeDiscrepancy, hs, hnpos, hp, true_and, not_true_eq_false,
            and_false, if_true, if_false, Nat.add_sub_cancel,
            Nat.zero_lt_succ] at *
          nlinarith
        · simp only [activeDiscrepancy, hs, hnpos, hp, true_and, not_false_eq_true,
            and_true, if_true, if_false, Nat.add_sub_cancel,
            Nat.zero_lt_succ] at *
          nlinarith
    · simp only [activeDiscrepancy, hs, false_and, if_false,
        Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, add_zero] at *
      split at ih <;> omega

/-- At the end of the path the discrepancy vanishes, giving the basic
subset/marks/runs inequality. -/
theorem subset_marks_runs (a k : ℕ) (ha : 0 < a) (S : Finset ℕ) :
    k * selectedCount S a ≤ a * (markCount a k S a + runCount S a) := by
  have h := prefix_invariant a k ha S a
  have hz : activeDiscrepancy a k S a = 0 := by
    simp [activeDiscrepancy, discrepancy_full ha]
  simpa [hz] using h

/-- Zero-indexed core position of the `j`th marked root. -/
def position (a k j : ℕ) : ℕ := j * a / k

/-- Root indices with their adjacent core vertex in `S`. -/
def hitMarks (a k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range k).filter fun j => position a k j ∈ S

/-- Starts of selected runs after position zero. -/
def laterStarts (a : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range a).filter fun i => i ∈ S ∧ 0 < i ∧ i - 1 ∉ S

lemma position_lt_iff {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (j n : ℕ) :
    position a k j < n ↔ j < marksBefore a k n := by
  have h₁ : position a k j < n ↔ j * a < n * k := by
    simpa [position] using (Nat.div_lt_iff_lt_mul (k := k) (x := j * a) (y := n) hk)
  have h₂ : marksBefore a k n ≤ j ↔ n * k ≤ j * a := by
    simpa only [marksBefore, Nat.mul_comm] using
      (ceilDiv_le_iff_le_mul (b := n * k) (c := j) ha)
  omega

lemma position_lt_core {a k j : ℕ} (ha : 0 < a) (hk : 0 < k) (hj : j < k) :
    position a k j < a := by
  rw [position_lt_iff ha hk, prefix_full ha]
  exact hj

lemma fiber_eq_Ico {a k n : ℕ} (ha : 0 < a) (hk : 0 < k) (hn : n < a) :
    (range k).filter (fun j => position a k j = n) =
      Ico (marksBefore a k n) (marksBefore a k (n+1)) := by
  have hb : marksBefore a k (n+1) ≤ k := by
    calc
      marksBefore a k (n+1) ≤ marksBefore a k a := prefix_mono ha (by omega)
      _ = k := prefix_full ha
  ext j
  simp only [mem_filter, mem_range, mem_Ico]
  have h₀ := position_lt_iff ha hk j n
  have h₁ := position_lt_iff ha hk j (n+1)
  omega

lemma fiber_card {a k n : ℕ} (ha : 0 < a) (hk : 0 < k) (hn : n < a) :
    ((range k).filter (fun j => position a k j = n)).card = weight a k n := by
  rw [fiber_eq_Ico ha hk hn]
  simp [weight]

lemma selectedCount_eq_card {a : ℕ} {S : Finset ℕ} (hS : S ⊆ range a) :
    selectedCount S a = S.card := by
  rw [selectedCount, ← Finset.card_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · exact And.right
  · intro hi
    exact ⟨Finset.mem_range.mp (hS hi), hi⟩

lemma runCount_eq_card (a : ℕ) (S : Finset ℕ) :
    runCount S a = (laterStarts a S).card := by
  simp only [runCount, laterStarts, Finset.card_filter]

lemma markCount_eq_card {a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    {S : Finset ℕ} (hS : S ⊆ range a) :
    markCount a k S a = (hitMarks a k S).card := by
  have hfilter : (range a).filter (fun i => i ∈ S) = S := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · exact And.right
    · intro hi
      exact ⟨Finset.mem_range.mp (hS hi), hi⟩
  rw [markCount, ← Finset.sum_filter, hfilter]
  calc
    ∑ i ∈ S, weight a k i =
        ∑ i ∈ S, ((range k).filter (fun j => position a k j = i)).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (fiber_card ha hk (Finset.mem_range.mp (hS hi))).symm
    _ = (hitMarks a k S).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _

/-- Genuine finite incidence count on the path: the marked root edges meeting
`S`, together with a boundary edge for every later run, pay for `k|S|`. -/
theorem floor_placement_subset (a k : ℕ) (ha : 0 < a) (hk : 0 < k)
    (S : Finset ℕ) (hS : S ⊆ range a) :
    k * S.card ≤ a * ((hitMarks a k S).card + (laterStarts a S).card) := by
  have h := subset_marks_runs a k ha S
  rwa [selectedCount_eq_card hS, markCount_eq_card ha hk hS, runCount_eq_card] at h

/-- Before densification, distinct mark labels occur at distinct core
vertices. -/
theorem position_strict {a k i j : ℕ} (hk : 0 < k) (hka : k ≤ a) (hij : i < j) :
    position a k i < position a k j := by
  have hm := Nat.mul_le_mul_right a (show i + 1 ≤ j by omega)
  have hnum : i * a + 1 * k ≤ j * a := by nlinarith
  have hdiv : (i * a + 1 * k) / k ≤ (j * a) / k := Nat.div_le_div_right hnum
  rw [Nat.add_mul_div_right _ _ hk] at hdiv
  change i * a / k < j * a / k
  omega

/-- In the strict base range, the last core vertex carries only the special
root: the floor-placed marks are all strictly before it. -/
theorem position_before_last {a k j : ℕ} (hk : 0 < k) (hka : k < a) (hj : j < k) :
    position a k j < a - 1 := by
  have hm := Nat.mul_le_mul_right a (show j + 1 ≤ k by omega)
  have hsub : a - 1 + 1 = a := by omega
  change j * a / k < a - 1
  rw [Nat.div_lt_iff_lt_mul hk]
  nlinarith

/-- Increasing the number of marked leaves by `a` adds `n` marks to every
prefix of length `n`. -/
lemma prefix_densify {a : ℕ} (ha : 0 < a) (k n : ℕ) :
    marksBefore a (k+a) n = marksBefore a k n + n := by
  unfold marksBefore
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.mul_add]
  have he : n*k + n*a + a - 1 = (n*k + a - 1) + n*a := by omega
  rw [he, Nat.add_mul_div_right _ _ ha]

/-- Densification adds exactly one marked leaf at each core vertex. -/
lemma weight_densify {a : ℕ} (ha : 0 < a) (k n : ℕ) :
    weight a (k+a) n = weight a k n + 1 := by
  unfold weight
  rw [prefix_densify ha, prefix_densify ha]
  have hm : marksBefore a k n ≤ marksBefore a k (n + 1) := prefix_mono ha (by omega)
  omega

/-- Counting the *actual* floor-placement indices at any fixed core position
shows that adding `a` marks is precisely one new root leaf per vertex. -/
theorem densification_multiplicity {a k n : ℕ} (ha : 0 < a) (hk : 0 < k) (hn : n < a) :
    ((range (k+a)).filter (fun j => position a (k+a) j = n)).card =
      ((range k).filter (fun j => position a k j = n)).card + 1 := by
  rw [fiber_card ha (by omega) hn, fiber_card ha hk hn, weight_densify ha]

end E571CanonicalArithmetic
