/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil

/-!
# Trimming a dense bipartite relation without rectangles

For a relation on `q²` points and `q²` lines, `NoC4` means that two distinct
points have at most one common line. The basic count packs the ordered pairs
of *distinct* lines through each point disjointly into the set of line pairs.
The missing-pair counts themselves do **not** exclude the diagonal.

The main theorem is `trim`. Its error budget is `B = 2qE + q³` on each side;
the degree cap costs at most `2 √(q² B)` incidences. No sign assumption on the
real parameter `E` is needed.
-/

open Finset

namespace Erdos713.Trim

variable {P L : Type*}

/-- Exchange points and lines. -/
def transpose (I : P → L → Prop) (l : L) (p : P) : Prop := I p l

@[simp] theorem transpose_transpose (I : P → L → Prop) : transpose (transpose I) = I := rfl

/-- A rectangle of incidences must have a repeated point or a repeated line. -/
def NoC4 (I : P → L → Prop) : Prop :=
  ∀ ⦃p r : P⦄ ⦃l k : L⦄, I p l → I p k → I r l → I r k → p = r ∨ l = k

theorem NoC4.transpose {I : P → L → Prop} (h : NoC4 I) : NoC4 (transpose I) :=
  fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ (h h₁ h₃ h₂ h₄).symm

theorem NoC4.mono {I J : P → L → Prop} (h : NoC4 I) (hJI : J ≤ I) : NoC4 J :=
  fun _ _ _ _ h₁ h₂ h₃ h₄ ↦ h (hJI _ _ h₁) (hJI _ _ h₂) (hJI _ _ h₃) (hJI _ _ h₄)

/-- Lines incident to a point (use `transpose` for points on a line). -/
noncomputable def neighbors [Fintype L] (I : P → L → Prop) (p : P) : Finset L := by
  classical exact univ.filter (I p)

@[simp] theorem mem_neighbors [Fintype L] {I : P → L → Prop} {p : P} {l : L} :
    l ∈ neighbors I p ↔ I p l := by classical simp [neighbors]

/-- The rectangle condition in terms of common lines of two distinct points. -/
theorem noC4_iff_card_inter_le_one [Fintype L] [DecidableEq L] {I : P → L → Prop} :
    NoC4 I ↔ ∀ p r : P, p ≠ r → (neighbors I p ∩ neighbors I r).card ≤ 1 := by
  constructor
  · intro h p r hpr
    refine card_le_one_iff.mpr fun {l k} hl hk ↦ ?_
    simp only [mem_inter, mem_neighbors] at hl hk
    exact (h hl.1 hk.1 hl.2 hk.2).resolve_left hpr
  · intro h p r l k h₁ h₂ h₃ h₄
    by_cases hpr : p = r
    · exact Or.inl hpr
    · apply Or.inr
      apply card_le_one_iff.mp (h p r hpr)
      · exact mem_inter.mpr ⟨mem_neighbors.mpr h₁, mem_neighbors.mpr h₃⟩
      · exact mem_inter.mpr ⟨mem_neighbors.mpr h₂, mem_neighbors.mpr h₄⟩

/-- Degree on the first side of a relation. -/
noncomputable def degree [Fintype L] (I : P → L → Prop) (p : P) : ℕ := (neighbors I p).card

theorem degree_mono [Fintype L] {I J : P → L → Prop} (hJI : J ≤ I) (p : P) :
    degree J p ≤ degree I p :=
  card_le_card fun _ hl ↦ mem_neighbors.mpr (hJI p _ (mem_neighbors.mp hl))

variable [Fintype P] [Fintype L]

/-- The incidence count, evaluated by summing degrees on the first side. -/
noncomputable def incidences (I : P → L → Prop) : ℕ := ∑ p, degree I p

/-- Equivalently, count the incident elements of `P × L` directly. -/
theorem incidences_eq_card (I : P → L → Prop) [DecidableRel I] :
    incidences I = (univ.filter fun e : P × L ↦ I e.1 e.2).card := by
  simp only [incidences, degree, neighbors, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun l _ ↦ ?_
  by_cases h : I p l <;> simp [h]

@[simp] theorem incidences_transpose (I : P → L → Prop) :
    incidences (transpose I) = incidences I := by
  classical
  exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow I (s := univ) (t := univ)).symm

/-- All ordered point pairs without a common line, including `(p,p)` if `p` is isolated. -/
noncomputable def missingPairs (I : P → L → Prop) : Finset (P × P) := by
  classical exact univ.filter fun e ↦ ¬ ∃ l, I e.1 l ∧ I e.2 l

@[simp] theorem mem_missingPairs {I : P → L → Prop} {e : P × P} :
    e ∈ missingPairs I ↔ ¬ ∃ l, I e.1 l ∧ I e.2 l := by classical simp [missingPairs]

/-- Sum of squared deviations from `q` on the first side (in `ℝ`, not truncated). -/
noncomputable def sqDeviation (I : P → L → Prop) (q : ℕ) : ℝ :=
  ∑ p, ((degree I p : ℝ) - q) ^ 2

theorem sqDeviation_nonneg (I : P → L → Prop) (q : ℕ) : 0 ≤ sqDeviation I q :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Each point accounts for disjoint off-diagonal line pairs. One may pack alongside
these any set `s` of ordered line pairs disjoint from all of them. -/
theorem pair_packing {I : P → L → Prop} (hI : NoC4 I) {s : Finset (L × L)}
    (hs : ∀ p, Disjoint s (neighbors I p).offDiag) :
    s.card + ∑ p, (neighbors I p).offDiag.card ≤ (Fintype.card L) ^ 2 := by
  classical
  let A (p : P) := (neighbors I p).offDiag
  have hd : ((univ : Finset P) : Set P).PairwiseDisjoint A := by
    intro p _ r _ hpr
    refine disjoint_left.mpr fun e hp hr ↦ ?_
    simp only [A, mem_offDiag, mem_neighbors] at hp hr
    exact (hI hp.1 hp.2.1 hr.1 hr.2.1).elim hpr hp.2.2
  have hm := (disjoint_biUnion_right s univ A).mpr fun p _ ↦ hs p
  have h := card_le_univ (s ∪ univ.biUnion A)
  rw [card_union_of_disjoint hm, card_biUnion hd] at h
  simpa only [Fintype.card_prod, pow_two] using h

/-- Completing the square in `pair_packing`. Both the variance bound and the missing-pair
bound follow from this one count. -/
theorem packing_deviation {I : P → L → Prop} {q : ℕ} (hI : NoC4 I)
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2) {s : Finset (L × L)}
    (hs : ∀ p, Disjoint s (neighbors I p).offDiag) :
    (s.card : ℝ) + sqDeviation I q + (2 * (q : ℝ) - 1) * incidences I ≤ 2 * (q : ℝ) ^ 4 := by
  have hp : (s.card : ℝ) + ∑ p, ((neighbors I p).offDiag.card : ℝ) ≤ (Fintype.card L : ℝ) ^ 2 := by
    exact_mod_cast pair_packing hI hs
  have he : sqDeviation I q + (2 * (q : ℝ) - 1) * incidences I =
      ∑ p, (((neighbors I p).offDiag.card : ℝ) + (q : ℝ) ^ 2) := by
    rw [sqDeviation, incidences, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, degree]
    ring
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hP, Nat.cast_pow] at he
  rw [hL, Nat.cast_pow] at hp
  linarith only [he, hp]

private theorem row_deviation_le {I : P → L → Prop} {q : ℕ} {E : ℝ} (hI : NoC4 I)
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2)
    (hm : (q : ℝ) ^ 3 - E ≤ incidences I) :
    sqDeviation I q ≤ 2 * q * E + (q : ℝ) ^ 3 := by
  by_cases hq : q = 0
  · subst q
    have : IsEmpty P := Fintype.card_eq_zero_iff.mp (by simpa using hP)
    simp [sqDeviation]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  -- Reserve all diagonal pairs. The extra `q²` slack also handles negative `E`.
  have hdiag (p : P) : Disjoint (univ : Finset L).diag (neighbors I p).offDiag :=
    (disjoint_diag_offDiag univ).mono_right (offDiag_mono (subset_univ _))
  have hpack := packing_deviation hI hP hL hdiag
  rw [diag_card, card_univ, hL, Nat.cast_pow] at hpack
  have hc : 0 < 2 * (q : ℝ) - 1 := by linarith
  have hub : (incidences I : ℝ) ≤ (q : ℝ) ^ 3 + (q : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hc).mp
    have hq₃ : 0 ≤ (q : ℝ) ^ 3 := by positivity
    linarith only [hpack, sqDeviation_nonneg I q, hq₃]
  have hc' : 0 ≤ 2 * (q : ℝ) := by positivity
  linarith only [hpack, hub, mul_le_mul_of_nonneg_left hm hc']

/-- A deficit of at most `E` gives a squared-deviation budget of `2qE + q³` on *each* side. -/
theorem degree_deviations_le {I : P → L → Prop} {q : ℕ} {E : ℝ} (hI : NoC4 I)
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2)
    (hm : (q : ℝ) ^ 3 - E ≤ incidences I) :
    sqDeviation I q ≤ 2 * q * E + (q : ℝ) ^ 3 ∧
    sqDeviation (transpose I) q ≤ 2 * q * E + (q : ℝ) ^ 3 :=
  ⟨row_deviation_le hI hP hL hm, row_deviation_le hI.transpose hL hP (by simpa using hm)⟩

/-- The number of incidences that must be removed to cap the first side alone.
Here the subtraction inside the sum is *natural* subtraction, i.e. positive part. -/
noncomputable def excess (I : P → L → Prop) (q : ℕ) : ℕ := ∑ p, (degree I p - q)

private theorem cap_rows (I : P → L → Prop) (q : ℕ) :
    ∃ J : P → L → Prop, J ≤ I ∧ (∀ p, degree J p ≤ q) ∧ incidences I = incidences J + excess I q := by
  classical
  have cut (p : P) : ∃ s ⊆ neighbors I p, s.card = min (degree I p) q :=
    exists_subset_card_eq (min_le_left _ _)
  choose s hs hcard using cut
  let J (p : P) (l : L) := l ∈ s p
  have hd (p : P) : degree J p = min (degree I p) q := by
    have h : neighbors J p = s p := by ext l; exact mem_neighbors
    exact (congrArg Finset.card h).trans (hcard p)
  refine ⟨J, fun p _ hl ↦ mem_neighbors.mp (hs p hl), fun p ↦ (hd p).le.trans (min_le_right _ _), ?_⟩
  simp only [incidences, excess, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [hd]
  omega

/-- Two passes suffice: capping rows cannot increase the excess at any column. -/
theorem exists_degree_cap (I : P → L → Prop) (q : ℕ) :
    ∃ J : P → L → Prop, J ≤ I ∧ (∀ p, degree J p ≤ q) ∧ (∀ l, degree (transpose J) l ≤ q) ∧
      incidences I ≤ incidences J + excess I q + excess (transpose I) q := by
  obtain ⟨A, hAI, hAp, hA⟩ := cap_rows I q
  obtain ⟨B, hBA, hBl, hB⟩ := cap_rows (transpose A) q
  have hsub : transpose B ≤ A := fun p l ↦ hBA l p
  have hmono : transpose A ≤ transpose I := fun l p ↦ hAI p l
  have he : excess (transpose A) q ≤ excess (transpose I) q :=
    sum_le_sum fun l _ ↦ Nat.sub_le_sub_right (degree_mono hmono l) q
  refine ⟨transpose B, hsub.trans hAI, fun p ↦ (degree_mono hsub p).trans (hAp p), hBl, ?_⟩
  rw [incidences_transpose] at hB ⊢
  omega

/-- Cauchy–Schwarz controls the trimming cost on one side by its squared-deviation sum. -/
theorem excess_le_sqrt (I : P → L → Prop) (q : ℕ) :
    (excess I q : ℝ) ≤ √((Fintype.card P : ℝ) * sqDeviation I q) := by
  calc
    (excess I q : ℝ) ≤ ∑ p, |(degree I p : ℝ) - q| := by
      rw [excess, Nat.cast_sum]
      refine sum_le_sum fun p _ ↦ ?_
      by_cases h : q ≤ degree I p
      · rw [Nat.cast_sub h]; exact le_abs_self _
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]; exact abs_nonneg _
    _ ≤ _ := Real.le_sqrt_of_sq_le <| by
      simpa only [card_univ, sq_abs, sqDeviation] using
        (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p : P ↦ |(degree I p : ℝ) - q|))

/-- With a common squared-deviation budget `B`, at most `2 √(q² B)` incidences need be lost. -/
theorem exists_cap_of_deviations {I : P → L → Prop} {q : ℕ} {B : ℝ}
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2)
    (hp : sqDeviation I q ≤ B) (hl : sqDeviation (transpose I) q ≤ B) :
    ∃ J : P → L → Prop, J ≤ I ∧ (∀ p, degree J p ≤ q) ∧ (∀ l, degree (transpose J) l ≤ q) ∧
      (incidences I : ℝ) - 2 * √((q : ℝ) ^ 2 * B) ≤ incidences J := by
  obtain ⟨J, hJI, hJp, hJl, hJ⟩ := exists_degree_cap I q
  refine ⟨J, hJI, hJp, hJl, ?_⟩
  have hcount : (incidences I : ℝ) ≤ (incidences J : ℝ) + excess I q + excess (transpose I) q := by
    exact_mod_cast hJ
  have h₁ := excess_le_sqrt I q
  have h₂ := excess_le_sqrt (transpose I) q
  rw [hP, Nat.cast_pow] at h₁
  rw [hL, Nat.cast_pow] at h₂
  have bound {x : ℝ} (h : x ≤ B) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (sq_nonneg (q : ℝ)))
  linarith only [hcount, h₁.trans (bound hp), h₂.trans (bound hl)]

/-- The row cap makes the natural deficit `q³ - incidences I` an exact subtraction. -/
theorem incidences_le_of_degree_le {I : P → L → Prop} {q : ℕ}
    (hP : Fintype.card P = q ^ 2) (hd : ∀ p, degree I p ≤ q) : incidences I ≤ q ^ 3 := by
  calc
    incidences I ≤ ∑ _ : P, q := sum_le_sum fun p _ ↦ hd p
    _ = q ^ 3 := by simp [hP, pow_succ]

private theorem missing_lines_le {I : P → L → Prop} {q : ℕ} (hI : NoC4 I)
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2) (hm : incidences I ≤ q ^ 3) :
    (missingPairs (transpose I)).card ≤ 2 * q * (q ^ 3 - incidences I) + q ^ 3 := by
  have hs (p : P) : Disjoint (missingPairs (transpose I)) (neighbors I p).offDiag := by
    refine disjoint_left.mpr fun e he hp ↦ ?_
    simp only [mem_offDiag, mem_neighbors] at hp
    exact (mem_missingPairs.mp he) ⟨p, hp.1, hp.2.1⟩
  have hm' : (incidences I : ℝ) ≤ (q : ℝ) ^ 3 := by exact_mod_cast hm
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast [Nat.cast_sub hm]
  linarith only [packing_deviation hI hP hL hs, sqDeviation_nonneg I q, hm']

/-- Missing ordered pairs on either side, in terms of the *actual* incidence deficit.
No degree cap is needed here beyond its consequence `incidences I ≤ q³`. -/
theorem missingPairs_bounds {I : P → L → Prop} {q : ℕ} (hI : NoC4 I)
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2) (hm : incidences I ≤ q ^ 3) :
    (missingPairs I).card ≤ 2 * q * (q ^ 3 - incidences I) + q ^ 3 ∧
    (missingPairs (transpose I)).card ≤ 2 * q * (q ^ 3 - incidences I) + q ^ 3 :=
  ⟨by simpa using missing_lines_le hI.transpose hL hP (by simpa using hm), missing_lines_le hI hP hL hm⟩

/-- Quantitative incidence trimming. `J ≤ I` is pointwise inclusion of relations.
The missing-pair bounds are natural-number counts; the deviation and retention bounds
are real so that the square root and the deficit in the hypothesis need no rounding. -/
theorem trim {I : P → L → Prop} {q : ℕ} {E : ℝ} (hI : NoC4 I)
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2)
    (hm : (q : ℝ) ^ 3 - E ≤ incidences I) :
    sqDeviation I q ≤ 2 * q * E + (q : ℝ) ^ 3 ∧
    sqDeviation (transpose I) q ≤ 2 * q * E + (q : ℝ) ^ 3 ∧
    ∃ J : P → L → Prop, J ≤ I ∧ NoC4 J ∧ (∀ p, degree J p ≤ q) ∧ (∀ l, degree (transpose J) l ≤ q) ∧
      (q : ℝ) ^ 3 - E - 2 * √((q : ℝ) ^ 2 * (2 * q * E + (q : ℝ) ^ 3)) ≤ incidences J ∧
      incidences J ≤ q ^ 3 ∧
      (missingPairs J).card ≤ 2 * q * (q ^ 3 - incidences J) + q ^ 3 ∧
      (missingPairs (transpose J)).card ≤ 2 * q * (q ^ 3 - incidences J) + q ^ 3 := by
  obtain ⟨hp, hl⟩ := degree_deviations_le hI hP hL hm
  obtain ⟨J, hJI, hJp, hJl, hret⟩ := exists_cap_of_deviations hP hL hp hl
  have hJ := hI.mono hJI
  have hmJ := incidences_le_of_degree_le hP hJp
  refine ⟨hp, hl, J, hJI, hJ, hJp, hJl, ?_, hmJ, missingPairs_bounds hJ hP hL hmJ⟩
  linarith only [hm, hret]

end Erdos713.Trim
