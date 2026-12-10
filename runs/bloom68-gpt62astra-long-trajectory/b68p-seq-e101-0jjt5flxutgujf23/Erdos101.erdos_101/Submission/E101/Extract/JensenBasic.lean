import Mathlib

/-!
# Area-weighted finite Jensen accounts

The atoms of `board` all have mass one; parts need not have equal sizes. `gap H v`
uses *total* rather than normalized area. In a block with bottom partition `P`, take
`v = levelMean P f`, **not** `v = f`. The identity `sum_gaps` then telescopes across
blocks, even if the raw nonnegative bill is very concentrated on a few atoms.
-/

namespace E101.Jensen

noncomputable section

open Finset

/-- The bounded concave test, only used on nonnegative inputs. -/
def phi (t : ℝ) : ℝ := t / (1 + t)

/-- Tangent at `a` minus the test at `z`. -/
def deficit (a z : ℝ) : ℝ := phi a + (z - a) / (1 + a)^2 - phi z

lemma deficit_eq {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    deficit a z = (z - a)^2 / ((1 + a)^2 * (1 + z)) := by
  have ha' : 1 + a ≠ 0 := by linarith
  have hz' : 1 + z ≠ 0 := by linarith
  unfold deficit phi
  field_simp
  ring

lemma deficit_nonneg {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 ≤ deficit a z := by
  rw [deficit_eq ha hz]
  positivity

/-- Uniform unit-area price at distance `r` from a top mean bounded by `A`.
The growing factor `1+z` in the tangent formula cannot simply be bounded above:
the descendant mean `z` of the flag bill is unbounded. -/
def price (A r : ℝ) : ℝ := r^2 / ((1+A)^2 * (1+A+r))

lemma price_pos {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) : 0 < price A r := by
  unfold price
  positivity

lemma price_le_deficit {a z A r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hsep : r ≤ |z-a|) : price A r ≤ deficit a z := by
  let t := |z-a|
  have ht : 0 ≤ t := abs_nonneg _
  have ht' : t^2 = (z-a)^2 := sq_abs _
  have hA := ha.trans ha'
  have hden : (1+a)^2 * (1+z) ≤ (1+A)^2 * (1+A+t) := by
    apply mul_le_mul ((sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)) _ (by linarith) (sq_nonneg _)
    dsimp only [t]; linarith [le_abs_self (z-a)]
  have hr₂ : r^2 ≤ t^2 := (sq_le_sq₀ hr ht).2 hsep
  have hquot : r^2 * (1+A+t) ≤ t^2 * (1+A+r) := by
    nlinarith only [mul_le_mul_of_nonneg_right hr₂ (show 0 ≤ 1+A by linarith),
      mul_nonneg (mul_nonneg hr ht) (sub_nonneg.mpr hsep)]
  rw [price, deficit_eq ha hz, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    r^2 * ((1+a)^2 * (1+z)) ≤ r^2 * ((1+A)^2 * (1+A+t)) := by gcongr
    _ = (1+A)^2 * (r^2 * (1+A+t)) := by ring
    _ ≤ (1+A)^2 * (t^2 * (1+A+r)) := by gcongr
    _ = _ := by rw [ht']; ring

/-- The two separated-mean tests used in the audit. -/
lemma low_price {a z d : ℝ} (hd : 0 ≤ d) (ha : 2*d ≤ a) (ha' : a ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ d) : price 1 d ≤ deficit a z := by
  apply price_le_deficit (by linarith) ha' hz hd
  rw [abs_of_nonpos (by linarith : z-a ≤ 0)]; linarith

lemma high_price {a z U : ℝ} (hU : 1 ≤ U) (ha : 0 ≤ a) (ha' : a ≤ U/2)
    (hz : U ≤ z) : price (U/2) (U/2) ≤ deficit a z := by
  apply price_le_deficit ha ha' (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ z-a)]; linarith

variable {α : Type*}

/-- Average over atoms. The empty average is zero. -/
def mean (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

lemma card_mul_mean (s : Finset α) (f : α → ℝ) :
    s.card * mean s f = ∑ x ∈ s, f x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [mean]
  · have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    unfold mean
    field_simp

lemma mean_nonneg {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ mean s f := div_nonneg (sum_nonneg hf) (by positivity)

lemma mean_le_of_le {s : Finset α} {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ s, f x ≤ c) : mean s f ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [mean] using hc
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)).2
    simpa [mul_comm, nsmul_eq_mul] using sum_le_sum hf

/-- Within-set Jensen gap, in units of atom area. -/
def gap (s : Finset α) (f : α → ℝ) : ℝ := s.card * phi (mean s f) - ∑ x ∈ s, phi (f x)

/-- Splitting the fine deficit into the cost of the mean and the remaining gap. -/
lemma sum_deficit (s : Finset α) (a : ℝ) (f : α → ℝ) :
    ∑ x ∈ s, deficit a (f x) = s.card * deficit a (mean s f) + gap s f := by
  simp only [deficit, gap, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul]
  rw [← card_mul_mean s f]
  ring

lemma sum_deficit_mean (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, deficit (mean s f) (f x) = gap s f := by
  rw [sum_deficit]
  simp [deficit]

lemma gap_nonneg {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ gap s f := by
  rw [← sum_deficit_mean]
  exact sum_nonneg fun x hx => deficit_nonneg (mean_nonneg hf) (hf x hx)

variable [DecidableEq α] {board S H : Finset α} {P Q : Finpartition board}

/-- Fine parts cannot cut across a coarser part. -/
lemma subset_of_meet (hPQ : P ≤ Q) (hS : S ∈ P.parts) (hH : H ∈ Q.parts)
    (h : ¬ Disjoint S H) : S ⊆ H := by
  obtain ⟨K, hK, hSK⟩ := hPQ hS
  obtain ⟨x, hxS, hxH⟩ := not_disjoint_iff.mp h
  rwa [← Q.eq_of_mem_parts hK hH (hSK hxS) hxH]

/-- Summing over parts with their true atom multiplicities. -/
lemma sum_parts (P : Finpartition board) (f : α → ℝ) :
    ∑ S ∈ P.parts, ∑ x ∈ S, f x = ∑ x ∈ board, f x := by
  simpa only [id_eq, P.biUnion_parts] using (sum_biUnion P.disjoint (f := f)).symm

/-- The raw bill per atom at the part containing `x`. -/
def levelMean (P : Finpartition board) (f : α → ℝ) (x : α) : ℝ := mean (P.part x) f

/-- Averaging on a finer partition does not change the bill in any coarser part. -/
lemma sum_levelMean (hPQ : P ≤ Q) (hH : H ∈ Q.parts) (f : α → ℝ) :
    ∑ x ∈ H, levelMean P f x = ∑ x ∈ H, f x := by
  let T := P.parts.filter (· ⊆ H)
  have hT : T.biUnion id = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hS).2 hxS
    · intro hx
      obtain ⟨S, hS, hxS⟩ := P.exists_mem (Q.le hH hx)
      exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS,
        subset_of_meet hPQ hS hH (not_disjoint_iff.mpr ⟨x, hxS, hx⟩)⟩, hxS⟩
  have hdis : (T : Set (Finset α)).PairwiseDisjoint id :=
    P.disjoint.subset (by intro S hS; exact (mem_filter.mp hS).1)
  rw [← hT, sum_biUnion hdis, sum_biUnion hdis]
  refine sum_congr rfl fun S hS => ?_
  have hs := (mem_filter.mp hS).1
  calc
    ∑ x ∈ S, levelMean P f x = ∑ _x ∈ S, mean S f :=
      sum_congr rfl fun x hx => by rw [levelMean, P.part_eq_of_mem hs hx]
    _ = ∑ x ∈ S, f x := by simp [nsmul_eq_mul, card_mul_mean]

lemma mean_levelMean (hPQ : P ≤ Q) (hH : H ∈ Q.parts) (f : α → ℝ) :
    mean H (levelMean P f) = mean H f := by rw [mean, sum_levelMean hPQ hH]; rfl

/-- Total test potential at a level (divide by `board.card` for the expectation). -/
def energy (P : Finpartition board) (f : α → ℝ) : ℝ := ∑ x ∈ board, phi (levelMean P f x)

lemma energy_parts (P : Finpartition board) (f : α → ℝ) :
    energy P f = ∑ H ∈ P.parts, H.card * phi (mean H f) := by
  rw [energy, ← sum_parts P]
  refine sum_congr rfl fun H hH => ?_
  calc
    ∑ x ∈ H, phi (levelMean P f x) = ∑ _x ∈ H, phi (mean H f) :=
      sum_congr rfl fun x hx => by rw [levelMean, P.part_eq_of_mem hH hx]
    _ = _ := by simp [nsmul_eq_mul]

lemma sum_gaps (hPQ : P ≤ Q) (f : α → ℝ) :
    ∑ H ∈ Q.parts, gap H (levelMean P f) = energy Q f - energy P f := by
  simp only [gap, sum_sub_distrib, sum_parts, energy_parts Q]
  congr 1
  exact sum_congr rfl fun H hH => by rw [mean_levelMean hPQ hH]

lemma levelMean_nonneg (P : Finpartition board) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x)
    (x : α) : 0 ≤ levelMean P f x := mean_nonneg fun y hy => hf y (P.part_subset x hy)

lemma energy_mono (hPQ : P ≤ Q) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x) :
    energy P f ≤ energy Q f := by
  rw [← sub_nonneg, ← sum_gaps hPQ]
  exact sum_nonneg fun H _ => gap_nonneg fun x _ => levelMean_nonneg P hf x

lemma energy_bounds (P : Finpartition board) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x) :
    0 ≤ energy P f ∧ energy P f ≤ board.card := by
  have h := levelMean_nonneg P hf
  refine ⟨sum_nonneg fun x _ => div_nonneg (h x) (by linarith [h x]), ?_⟩
  calc
    energy P f ≤ ∑ _x ∈ board, (1 : ℝ) := sum_le_sum fun x _ =>
      (div_le_iff₀ (by linarith [h x] : 0 < 1 + levelMean P f x)).2 (by linarith)
    _ = _ := by simp

end

end E101.Jensen
