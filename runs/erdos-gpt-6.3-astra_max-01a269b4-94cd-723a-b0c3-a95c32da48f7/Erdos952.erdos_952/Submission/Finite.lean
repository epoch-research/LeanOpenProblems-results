import Submission.Base

/-! Uniform measures on finite samples and fibres. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {α β γ : Type*} {S T : Finset α}

theorem ex_le_avg (h : S.Nonempty) (f : α → ℝ) : ∃ x ∈ S, f x ≤ 𝔼 t ∈ S, f t := by
  obtain ⟨x,hx,hm⟩ := exists_min_image S f h
  exact ⟨x,hx,le_expect h hm⟩

theorem ex_avg_le (h : S.Nonempty) (f : α → ℝ) : ∃ x ∈ S, (𝔼 t ∈ S, f t) ≤ f x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image S f h
  exact ⟨x,hx,expect_le h hm⟩

theorem avg_ind (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (𝔼 t ∈ S, if p t then (1:ℝ) else 0) = ((S.filter p).card:ℝ) / S.card := by
  rw [expect_eq_sum_div_card, ← sum_filter]; simp

theorem avg_le_sum {f : α → ℝ} {c : ℝ} (hs : S.Nonempty) :
    (𝔼 x ∈ S, f x) ≤ c ↔ ∑ x ∈ S, f x ≤ (S.card:ℝ) * c := by
  rw [expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast card_pos.mpr hs : 0 < (S.card:ℝ)), mul_comm]

theorem le_avg_sum {f : α → ℝ} {c : ℝ} (hs : S.Nonempty) :
    c ≤ (𝔼 x ∈ S, f x) ↔ (S.card:ℝ) * c ≤ ∑ x ∈ S, f x := by
  rw [expect_eq_sum_div_card, le_div_iff₀ (by exact_mod_cast card_pos.mpr hs : 0 < (S.card:ℝ)), mul_comm]

theorem avg_square (S : Finset α) (f : α → ℝ) :
    (𝔼 x ∈ S, f x)^2 ≤ 𝔼 x ∈ S, f x ^ 2 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have ht := expect_nonneg (s:=S) (f:=fun x ↦ f x ^ 2 - (2 * (𝔼 t ∈ S, f t)) * f x + (𝔼 t ∈ S, f t)^2)
    (fun x _ ↦ by nlinarith [sq_nonneg (f x - (𝔼 t ∈ S, f t))])
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, expect_const h] at ht
  linarith

variable [DecidableEq β]

/-- The empirical distribution of Y on S. -/
def law (S : Finset α) (Y : α → β) (x : β) : ℝ :=
  ((S.filter fun t ↦ Y t = x).card:ℝ) / S.card

variable {Y : α → β} {t : α}

theorem law_avg (S : Finset α) (Y : α → β) (x : β) :
    law S Y x = 𝔼 t ∈ S, if Y t = x then (1:ℝ) else 0 := (avg_ind _ _).symm

theorem law_nn (S : Finset α) (Y : α → β) (x : β) : 0 ≤ law S Y x := by
  unfold law; positivity

theorem law_le (S : Finset α) (Y : α → β) (x : β) : law S Y x ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le S (fun t ↦ Y t = x)) (Nat.cast_nonneg _)

theorem law_pos (ht : t ∈ S) (Y : α → β) : 0 < law S Y (Y t) := by
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨t, mem_filter.mpr ⟨ht,rfl⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨t,ht⟩))

theorem law_sum (S : Finset α) (Y : α → β) [Fintype β] (f : β → ℝ) :
    ∑ x, law S Y x * f x = 𝔼 t ∈ S, f (Y t) := by
  simp_rw [law_avg, expect_mul]
  rw [← expect_sum_comm]
  simp

theorem law_subset (S : Finset α) (Y : α → β) (U : Finset β) :
    ∑ x ∈ U, law S Y x = ((S.filter fun t ↦ Y t ∈ U).card:ℝ) / S.card := by
  simp only [law, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]

theorem law_total (hs : S.Nonempty) (Y : α → β) [Fintype β] : ∑ x, law S Y x = 1 := by
  simpa [expect_const hs] using law_sum S Y (fun _ ↦ 1)

theorem law_coll (S : Finset α) (Y : α → β) [Fintype β] :
    ∑ x, law S Y x ^ 2 = 𝔼 t ∈ S, 𝔼 u ∈ S, if Y t = Y u then (1:ℝ) else 0 := by
  simp_rw [sq]
  rw [law_sum]
  exact expect_congr rfl fun t _ ↦ by rw [law_avg]; simp_rw [@eq_comm _ (Y t)]

/-- The cell of t in the partition induced by an observation. -/
def cell (S : Finset α) (Y : α → β) (t : α) := S.filter fun u ↦ Y u = Y t

theorem cell_mem (ht : t ∈ S) (Y : α → β) : t ∈ cell S Y t := mem_filter.mpr ⟨ht,rfl⟩
theorem cell_ne (ht : t ∈ S) (Y : α → β) : (cell S Y t).Nonempty := ⟨t, cell_mem ht Y⟩
theorem cell_sub (S : Finset α) (Y : α → β) (t : α) : cell S Y t ⊆ S := filter_subset ..

theorem cell_same {u : α} (hu : u ∈ cell S Y t) : cell S Y u = cell S Y t := by
  unfold cell; simp_rw [(mem_filter.mp hu).2]

theorem avg_cell (S : Finset α) (Y : α → β) (f : α → ℝ) :
    (𝔼 t ∈ S, 𝔼 u ∈ cell S Y t, f u) = 𝔼 u ∈ S, f u := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
  congr 1
  rw [← sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem Y hi) _,
    ← sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem Y hi) f]
  refine sum_congr rfl fun y _ ↦ ?_
  have eq : ∀ x ∈ S.filter (fun x ↦ Y x = y), cell S Y x = S.filter (fun u ↦ Y u = y) := by
    intro x hx; simp_rw [cell, (mem_filter.mp hx).2]
  refine (sum_congr rfl (fun x hx ↦ congrArg (fun T : Finset α ↦ T.expect f) (eq x hx))).trans ?_
  rw [sum_const, nsmul_eq_mul, card_mul_expect]

theorem avg_cell' (S : Finset α) (Y : α → β) (f : α → α → ℝ)
    (hf : ∀ t ∈ S, ∀ u ∈ cell S Y t, f u u = f t u) :
    (𝔼 t ∈ S, 𝔼 u ∈ cell S Y t, f t u) = 𝔼 u ∈ S, f u u := by
  rw [← avg_cell S Y (fun u ↦ f u u)]
  exact expect_congr rfl fun t ht ↦ (expect_congr rfl fun u hu ↦ (hf t ht u hu).symm)

theorem cell_pair_comm (S : Finset α) (Y : α → β) (f : α → α → ℝ) :
    (𝔼 t ∈ S, 𝔼 u ∈ cell S Y t, f t u) = 𝔼 t ∈ S, 𝔼 u ∈ cell S Y t, f u t := by
  rw [← avg_cell S Y (fun t ↦ 𝔼 u ∈ cell S Y t, f t u),
    ← avg_cell S Y (fun t ↦ 𝔼 u ∈ cell S Y t, f u t)]
  refine expect_congr rfl fun t ht ↦ ?_
  trans 𝔼 a ∈ cell S Y t, 𝔼 b ∈ cell S Y t, f a b
  · exact expect_congr rfl (fun a ha ↦ by rw [cell_same ha])
  rw [expect_comm]
  exact expect_congr rfl (fun a ha ↦ by rw [cell_same ha])

theorem small_cells (S : Finset α) (Y : α → β) (A : ℝ) (hA : 0 ≤ A) :
    ((S.filter fun t ↦ ((cell S Y t).card:ℝ) < A).card:ℝ) ≤ (S.image Y).card * A := by
  rw [← sum_boole, ← sum_fiberwise_of_maps_to (fun i hi ↦ mem_image_of_mem Y hi) _]
  refine (sum_le_sum (g:= fun _ ↦ A) fun y hy ↦ ?_).trans (by simp)
  have eq (t) (ht : t ∈ S.filter fun i ↦ Y i = y) : cell S Y t = S.filter (fun i ↦ Y i = y) := by
    simp_rw [cell, (mem_filter.mp ht).2]
  by_cases h : ((S.filter (fun i ↦ Y i = y)).card:ℝ) < A
  · refine le_trans (sum_le_sum (g:=fun _ ↦ (1:ℝ)) fun t ht ↦ by split <;> simp) ?_
    simpa using h.le
  · rw [sum_eq_zero (fun t ht ↦ if_neg (by rw [eq t ht]; exact h))]; exact hA

/-- Time indices and their dyadic blocks. -/
def times (l : ℕ) := range (2^l)
def blk (u t : ℕ) := Ico (t / 2^u * 2^u) (t / 2^u * 2^u + 2^u)

theorem times_ne (l : ℕ) : (times l).Nonempty := ⟨0, mem_range.mpr (by positivity)⟩
@[simp] theorem times_card (l : ℕ) : (times l).card = 2^l := card_range _
@[simp] theorem times_mem {t l : ℕ} : t ∈ times l ↔ t < 2^l := mem_range

end Moat
