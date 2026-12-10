import Mathlib

/-! # Elementary counting for dense finite rectangles

A column of a rectangle is called heavy when it attains at least half the average
lower bound. The powerset pigeonhole principle turns a bounded set of rows into
a common column pool. All inequalities in this file are in the natural numbers.
-/

namespace NonFano.ThickUI.Aux
open Finset

variable {α β ι : Type*}

/-- A positive density of the entries attains at least half the target mean. -/
theorem heavy_count (S : Finset α) (f : α → ℕ) {a c : ℕ} (ha : 0 < a)
    (hcap : ∀ x ∈ S, f x ≤ a) (hmean : S.card * a ≤ c * ∑ x ∈ S, f x) :
    S.card ≤ 2*c * (S.filter fun x => a ≤ 2*c*f x).card := by
  classical
  let p := fun x => a ≤ 2*c*f x
  have hterm (x) (hx : x ∈ S) : 2*c*f x ≤ a + (if p x then 2*c*a else 0) := by
    by_cases hp : p x
    · simp only [hp, if_true]; exact (Nat.mul_le_mul_left _ (hcap x hx)).trans (Nat.le_add_left ..)
    · simp only [hp, if_false, add_zero]; exact (lt_of_not_ge hp).le
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← sum_filter] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  apply Nat.le_of_mul_le_mul_right _ ha
  change S.card * a ≤ 2*c*(S.filter p).card*a
  nlinarith only [hmean, hsum]

/-- Sum row sizes or column sizes, with no integrality loss. -/
theorem transpose_count (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [DecidableRel R] :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (R · b)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

/-- Rowwise density lower bounds give the corresponding total column inequality. -/
theorem column_mean (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [DecidableRel R] (c : ℕ) (h : ∀ a ∈ A, B.card ≤ c*(B.filter (R a)).card) :
    B.card * A.card ≤ c * ∑ b ∈ B, (A.filter (R · b)).card := by
  rw [← transpose_count A B R, mul_sum, mul_comm]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum h

/-- Some column attains the mean density lower bound. -/
theorem dense_column (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [DecidableRel R] (c : ℕ) (hB : B.Nonempty)
    (h : ∀ a ∈ A, B.card ≤ c*(B.filter (R a)).card) :
    ∃ b ∈ B, A.card ≤ c*(A.filter (R · b)).card := by
  obtain ⟨b, hb, hmax⟩ := B.exists_max_image (fun b => (A.filter (R · b)).card) hB
  refine ⟨b, hb, Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hB)⟩
  calc
    B.card * A.card ≤ c * ∑ b ∈ B, (A.filter (R · b)).card := column_mean A B R c h
    _ ≤ c * (B.card * (A.filter (R · b)).card) := by
      apply Nat.mul_le_mul_left; simpa only [sum_const, smul_eq_mul] using sum_le_sum hmax
    _ = _ := by ring

/-- An injective choice of `ι` elements of a sufficiently large finset. -/
theorem pick_from [Fintype ι] (S : Finset α) (h : Fintype.card ι ≤ S.card) :
    ∃ e : ι ↪ α, ∀ i, e i ∈ S := by
  have hh : Nonempty (ι ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  obtain ⟨e⟩ := hh
  exact ⟨e.trans (Function.Embedding.subtype _), fun i => (e i).property⟩

/-- A bounded supply of individually dense rows contains an injectively indexed
subfamily with a linear common column pool. -/
theorem common_pool [Fintype ι] [DecidableEq α] (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] {c : ℕ} (hc : 0 < c) (hA : A.Nonempty) (hB : B.Nonempty)
    (hn : 2*c * Fintype.card ι ≤ A.card)
    (h : ∀ a ∈ A, B.card ≤ c*(B.filter (R a)).card) :
    ∃ (e : ι ↪ α) (B' : Finset β), (∀ i, e i ∈ A) ∧ B' ⊆ B ∧
      B.card ≤ (2*c*2^A.card)*B'.card ∧ ∀ i b, b ∈ B' → R (e i) b := by
  classical
  let pat := fun b => A.filter (R · b)
  let H := B.filter fun b => A.card ≤ 2*c*(pat b).card
  have hH : B.card ≤ 2*c*H.card := heavy_count B (fun b => (pat b).card)
    (card_pos.mpr hA) (fun _ _ => card_filter_le ..) (column_mean A B R c h)
  let fiber := fun P : Finset α => H.filter fun b => pat b = P
  obtain ⟨P, hP, hmax⟩ := A.powerset.exists_max_image (fun P => (fiber P).card)
    (powerset_nonempty _)
  have hsize : H.card ≤ A.powerset.card * (fiber P).card := by
    rw [mul_comm]; exact card_le_mul_card_image_of_maps_to
      (f := pat) (fun _ _ => mem_powerset.mpr (filter_subset ..)) _ hmax
  have hsize' : B.card ≤ 2*c*2^A.card*(fiber P).card := by
    rw [mul_assoc, ← card_powerset]; exact hH.trans (Nat.mul_le_mul_left _ hsize)
  have hf : (fiber P).Nonempty := by
    apply card_pos.mp; by_contra! hh; rw [Nat.eq_zero_of_le_zero hh, mul_zero] at hsize'
    exact (not_le_of_gt (card_pos.mpr hB)) hsize'
  obtain ⟨b, hb⟩ := hf
  have hbP : pat b = P := (mem_filter.mp hb).2
  have hd : A.card ≤ 2*c*P.card := hbP ▸ (mem_filter.mp ((mem_filter.mp hb).1 : b ∈ H)).2
  obtain ⟨e, he⟩ := pick_from (ι := ι) P (Nat.le_of_mul_le_mul_left (hn.trans hd) (by omega))
  refine ⟨e, fiber P, fun i => mem_powerset.mp hP (he i), ?_, hsize', ?_⟩
  · exact (filter_subset ..).trans (filter_subset ..)
  · intro i b' hb'
    have hp' := (mem_filter.mp hb').2
    have hm : e i ∈ pat b' := hp' ▸ he i
    exact (mem_filter.mp hm).2

end NonFano.ThickUI.Aux
